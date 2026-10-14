import RePPL.Ag.Templates.SMC
import Problib.QuasiBorel.SFinite.Weighting.Reading
import Trust.Claim

/-!
# Counted proper weighting at the law meaning

A weighted sampler or population answer for a program with a kernel
interpretation is an answer at the canonical law subject. Its
pulled request holds at the law meaning's first-order reading, which is
`lawMeasure` of the law. On a first-order carrier, standard Borel by
construction, problib's comparison lifts that reading to the counted contract
`ProperlyWeightedLaw` for any quasi-Borel sampler that reads as the delivered
witness: count one through the pair law
(`weightedSampler_properlyWeightedLaw`), count `n` through the lanes of shape
`[n]` read as `Fin n` (`weightedPopulation_properlyWeightedLaw`).

The request relations themselves stay at the kernel. Restating them at the law
meaning moves every producing template, which belongs to the statistical
answers and populations units of the kernel retirement plan.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.Law

open Problib Problib.QuasiBorel

variable {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}
  {e : Ch.Semantics.FirstOrderContext Γ} {o : Ch.Semantics.FirstOrder τ}
  {p : Ch.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Env Ch.Semantics.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}

/-- The law a first-order law meaning reads as at an encoded parameter, on the
generated quasi-Borel carrier. -/
noncomputable abbrev atParameter
    (μ : LawFamily (Ch.HigherOrder.environment Γ) (Ch.HigherOrder.space τ)) (parameter : α) :
    SFinite.Law (Ch.HigherOrder.atomic o) :=
  SFinite.map (Ch.HigherOrder.toAtomic o) (μ (Ch.HigherOrder.ofAtomicEnvironmentHom e (encode parameter)))

/-- A quasi-Borel pair law that reads as a weighted sampler's delivered draw
is properly weighted, at count one, for the law meaning. -/
@[trust_claim] theorem weightedSampler_properlyWeightedLaw
    {delivery : Interface (Measure.Kernel source
      (Measure.Space.product o.space Inference.weightSpace))}
    (answer : Answer (churchLawSubject Γ g τ)
      ((Weighted.weightedSamplerRequest delivery).pullback
        (Continuous.familyView source e o encode measurable)) p)
    (parameter : α) (pairs : Probability.Law (SFinite.Lane (Ch.HigherOrder.atomic o)))
    (reads : pairs.val.val.map (SFinite.laneRead fun value => value)
        (SFinite.laneRead_measurable (SFinite.standardRead o.standardBorel)) =
      (show Measure.Kernel source (Measure.Space.product o.space Inference.weightSpace) from
        answer.witness) parameter) :
    SFinite.ProperlyWeightedLaw 1 Nat.one_pos
      (atParameter (e := e) (o := o) (encode := encode)
        answer.target parameter)
      (Probability.map (SFinite.singletonPopulation _) pairs) := by
  apply (SFinite.properlyWeightedLaw_one_iff_properlyWeighted o.standardBorel).mpr
  have satisfied := (show Continuous.WeightedSampleLaw _ _ from
    answer.satisfaction) parameter
  simp only [Continuous.familyView] at satisfied
  rw [Measure.Kernel.precomp_apply, Ch.HigherOrder.firstOrderKernel_apply] at satisfied
  rw [reads]
  exact satisfied

/-- A quasi-Borel population law that reads as a weighted population's
delivered draw, lane `i` of `Fin count` at index `(i, ())`, is
properly weighted at its count for the law meaning. -/
@[trust_claim] theorem weightedPopulation_properlyWeightedLaw {count : Nat} [NeZero count]
    {delivery : Interface (Measure.Kernel source
      (Continuous.populationType count o).space)}
    (answer : Answer (churchLawSubject Γ g τ)
      ((Templates.weightedPopulationRequest source o count delivery).pullback
        (Continuous.familyView source e o encode measurable)) p)
    (parameter : α)
    (sampler : Probability.Law (SFinite.Population (Ch.HigherOrder.atomic o) count))
    (reads : (sampler.val.val.map (SFinite.populationRead fun value => value)
        (SFinite.populationRead_measurable count (SFinite.standardRead o.standardBorel))).map
          (Inference.reindex (laneIndex count).forward)
          (Inference.reindex_measurable o.space (laneIndex count).forward) =
      (show Measure.Kernel source (Continuous.populationType count o).space from
        answer.witness) parameter) :
    SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (atParameter (e := e) (o := o) (encode := encode)
        answer.target parameter)
      sampler := by
  apply (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mpr
  apply (Inference.empirical_invariant_reindex (other := Continuous.churchLanes count)
    (laneIndex count)).mp
  have satisfied := (show Continuous.PopulationLaw (Continuous.churchLanes count) _ _ from
    answer.satisfaction) parameter
  simp only [Continuous.familyView] at satisfied
  rw [Measure.Kernel.precomp_apply, Ch.HigherOrder.firstOrderKernel_apply] at satisfied
  rw [reads]
  exact satisfied

end RePPL.Ag.Continuous.Law
