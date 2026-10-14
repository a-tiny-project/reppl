import RePPL.Examples.CollapsedFilter.Steps
import RePPL.Ag.Templates.Prefixes
import RePPL.Ag.Continuous.Law.Weighting

set_option autoImplicit false

/-! # The collapsed filter's population

`prefixSMC` composes the items' bootstrap steps (`stepAnswer`) over the filter
chain into a weighted population (`filterPopulation`). Each move resamples and
then extends by an item's step, and both are proved moves, so resampling is in
the proved contract. The first population draws the unseated assignment at
weight one.

Any weighted population for the filter chain is properly weighted at its count
for the collapsed allocation: the urn weighed by the used keys' masses
(`filter_properlyWeighted`, through `filter_law`). Its expected mean weight is
that allocation's mass (`filter_evidence`).
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag RePPL.Ag.Templates
open Problib Problib.QuasiBorel

section Population

variable {context : Ctx} {n : Nat} {α : Type} {source : Measure.Space α}
  {firstOrder : Semantics.FirstOrderContext context} {encoding : Continuous.Encoding source firstOrder}
  {draw : Code (.list .nat :: context) .prob (.product .nat .unit)}
  {priorVariance likelihoodVariance : Val context .positive} {observations : Fin n → Val context .real}
  (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
  (observationsP : ∀ item, Pure (observations item))

/-- The unseated assignment, interpreted. -/
noncomputable def unseatedMeaning :
    Semantics.Interpretation firstOrder (.tensor [n] .nat) (.ret (.tabulate (.nat 0)) : Code context .prob (Assignment n)) :=
  Semantics.Interpretation.ret _ (pure := rfl) (valueMeasurable _ _ _ rfl)

/-- The chain `prefixSMC` runs over every item is the filter chain. -/
theorem chain_filterUpTo :
    chain unseated (filterStep draw priorVariance likelihoodVariance observations) (List.finRange n) =
      filterUpTo draw priorVariance likelihoodVariance observations n := by
  rw [filterUpTo, List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n)]
  rfl

include priorP likelihoodP observationsP in
/-- The collapsed filter: sequential Monte Carlo over the filter chain, from
the unseated assignment, by each item's bootstrap step. -/
noncomputable def filterPopulation (count : Nat) [NeZero count]
    (drawMeaning : Semantics.Interpretation (Semantics.FirstOrderContext.cons (.list .nat) firstOrder)
      (.product .nat .unit) draw) (positive : 0 < n) :
    Encoded.ChurchWeightedPopulationAnswer source firstOrder (.tensor [n] .nat) count
      (filterUpTo draw priorVariance likelihoodVariance observations n) encoding :=
  Answer.retarget chain_filterUpTo
    (prefixSMC (step := filterStep draw priorVariance likelihoodVariance observations)
      (liftWeighted (selfSampler ⟨unseatedMeaning⟩))
      (fun item => stepAnswer priorP likelihoodP observationsP drawMeaning item)
      (nonempty := by rw [List.length_finRange]; exact positive))

/-- The collapsed allocation the filter targets, at an encoded parameter, on
the generated carrier. -/
noncomputable abbrev collapsedAt {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)}
    (chooserI : Interpretable chooser) (parameter : α) : SFinite.Law (atomic (.tensor [n] .nat : Semantics.FirstOrder (Assignment n))) :=
  SFinite.map (toAtomic _) (Laws.embed .sfin _ (interpret
    (MemoBlock.collapsed (urnUpTo chooser n) (keyMass priorVariance likelihoodVariance observations))
    ⟨urnUpTo_interpretable chooserI n, MemoBlock.collapsedBlock_interpretable (keyMass_interpretable
      (Interpretable.of_pure priorP) (Interpretable.of_pure likelihoodP) (fun item => Interpretable.of_pure (observationsP item)))⟩
    (ofAtomicEnvironmentHom firstOrder (encoding.encode parameter))))

variable {count : Nat} [NeZero count] {delivery : Interface (Measure.Kernel source
  (Continuous.populationType count (.tensor [n] .nat : Semantics.FirstOrder (Assignment n))).space)}
  (answer : Answer (churchLawSubject context .sfin (Assignment n))
    ((weightedPopulationRequest source (.tensor [n] .nat) count delivery).pullback
      (Continuous.familyView source firstOrder (.tensor [n] .nat) encoding.encode encoding.measurable))
    (filterUpTo draw priorVariance likelihoodVariance observations n))
  {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)} (chooserI : Interpretable chooser)
  (lifted : chooser = .lift draw) (parameter : α)
  (sampler : Probability.Law (SFinite.Population (atomic (.tensor [n] .nat : Semantics.FirstOrder (Assignment n))) count))
  (reads : (sampler.val.val.map (SFinite.populationRead fun value => value)
      (SFinite.populationRead_measurable count (SFinite.standardRead (Semantics.FirstOrder.standardBorel _)))).map
        (Inference.reindex (Continuous.laneIndex count).forward)
        (Inference.reindex_measurable _ (Continuous.laneIndex count).forward) =
    (show Measure.Kernel source (Continuous.populationType count (.tensor [n] .nat)).space from
      answer.witness) parameter)

include priorP likelihoodP observationsP chooserI lifted reads in
/-- A weighted population for the filter chain, `filterPopulation` among
them, is properly weighted at its count for the collapsed allocation. -/
theorem filter_properlyWeighted (drawI : Interpretable draw) :
    SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (collapsedAt priorP likelihoodP observationsP (encoding := encoding) chooserI parameter) sampler := by
  have priorI := Interpretable.of_pure priorP
  have likelihoodI := Interpretable.of_pure likelihoodP
  have observationsI := fun item => Interpretable.of_pure (observationsP item)
  have filterI := filterUpTo_interpretable drawI priorI likelihoodI observationsI n
  have proper := Continuous.Law.weightedPopulation_properlyWeightedLaw answer parameter sampler reads
  rw [answer.target_of (lawDenotation _ filterI)] at proper
  change SFinite.ProperlyWeightedLaw count _ (SFinite.map (toAtomic _) (Laws.embed .sfin _
    (interpret (filterUpTo draw priorVariance likelihoodVariance observations n) filterI
      (ofAtomicEnvironmentHom firstOrder (encoding.encode parameter))))) _ at proper
  rwa [filter_law drawI priorI likelihoodI observationsI chooserI lifted] at proper

include priorP likelihoodP observationsP chooserI lifted reads in
/-- The population's expected mean weight is the collapsed allocation's mass:
the filter's evidence. -/
theorem filter_evidence (drawI : Interpretable draw) :
    Measure.lintegral sampler.val.val (fun population =>
      Real.ENNReal.mul (Real.ENNReal.finite (SFinite.lanes count (Nat.pos_of_neZero count)).share)
        (Real.ENNReal.additiveLaws.listSum ((List.finRange count).map fun lane =>
          Real.ENNReal.finite (population lane).2))) =
      SFinite.mass _ (collapsedAt priorP likelihoodP observationsP (encoding := encoding) chooserI parameter) :=
  SFinite.properlyWeightedLaw_mass
    (filter_properlyWeighted priorP likelihoodP observationsP answer chooserI lifted parameter sampler reads drawI)

end Population

end RePPL.Examples.CollapsedFilter
