import RePPL.Examples.CollapsedFilter.Filter
import RePPL.Ag.Templates.SMC
import RePPL.Ch.HigherOrder.Evidence
import RePPL.Distributions.Categorical.Call
import Problib.QuasiBorel.SFinite.Weighting.Reading

set_option autoImplicit false

/-! # The filter's steps as weighted samplers

`prefixSMC` takes a properly weighted sampler for the step at every input.
Item `k`'s sampler (`stepSampler`) seats it by the urn's draw and pairs the
new assignment with its predictive weight. The urn is the proposal and the
predictive at the drawn seat is the weight, so this is the bootstrap step of
the collapsed filter, not Fearnhead's locally optimal one.

`stepSampler_law` is the step at the law: the sampler's weighted law is
`filterStep`'s. `properlyWeighted_of_law` reads any such equation on the
first-order carriers, where the request lives, and `stepAnswer` packs it at
every encoding. Its delivery interpretation is assembled from constructors,
with every value's measurability from `valueMeasurable`. Appendix D's urn draw
has one (`seatDrawMeaning`).
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag RePPL.Ag.Templates
open Problib Problib.QuasiBorel

/-! ### Reading a weighted law as proper weighting -/

section Bridge

variable {context : Ctx} {ty : Ty}

/-- A probability program of weighted pairs whose weighted law is a program's
law reads, on the first-order carriers, as a properly weighted sampler of it. -/
theorem properlyWeighted_of_law (result : Semantics.FirstOrder ty) {target : Code context .sfin ty}
    {sampler : Code context .prob (.product ty .nnreal)} (targetI : Interpretable target)
    (samplerI : Interpretable sampler) (input : (environment context).Carrier)
    (law : SFinite.bind (Laws.embed .prob _ (interpret sampler samplerI input)) (SFinite.weightedLane _) =
      Laws.embed .sfin _ (interpret target targetI input)) :
    Inference.ProperlyWeighted (lawMeasure .sfin result (interpret target targetI input))
      (lawMeasure .prob (.product result .nnreal) (interpret sampler samplerI input)) := by
  refine ⟨(Probability.StandardBorel.toGiry (Semantics.FirstOrder.standardBorel _) _).property, ?_⟩
  rw [lawMeasure_eq, lawMeasure_eq, ← law]
  exact (SFinite.weightedPairs_read _ (toAtomic_measurable result)).symm

end Bridge

/-! ### Item `k`'s weighted step -/

section Steps

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))
  (priorVariance likelihoodVariance : Val context .positive) (observations : Fin n → Val context .real)

/-- A draw paired with its weight reads as the draw and the weight's value
there. The weight stays opaque, so the pair unfolds without it. -/
theorem interpret_weighed {current : Ctx} {ty : Ty} {weight : Val (ty :: current) .nnreal} (weightI : Interpretable weight)
    {pairI : Interpretable (Phrase.pair (.var .head) weight)} (input : (environment (ty :: current)).Carrier) :
    interpret (Phrase.pair (.var .head) weight) pairI input = (input.1, interpret weight weightI input) :=
  rfl

/-- Item `k`'s weighted sampler: seat it by the urn's draw, and pair the new
assignment with its predictive weight. -/
def stepSampler (item : Fin n) : Code (Assignment n :: context) .prob (.product (Assignment n) .nnreal) :=
  Continuous.weightedProgram (drawStep draw item)
    ((predictive priorVariance likelihoodVariance observations item).rename skipPrevious)

variable {draw priorVariance likelihoodVariance observations} (drawI : Interpretable draw)
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include drawI priorI likelihoodI observationsI in
theorem stepSampler_interpretable (item : Fin n) :
    Interpretable (stepSampler draw priorVariance likelihoodVariance observations item) :=
  ⟨drawStep_interpretable drawI item, True.intro,
    (predictive_interpretable priorI likelihoodI observationsI item).rename _⟩

include drawI priorI likelihoodI observationsI in
/-- The step sampler's weighted law is the step's law. -/
theorem stepSampler_law (item : Fin n) (input : (environment (Assignment n :: context)).Carrier) :
    SFinite.bind (Laws.embed .prob _ (interpret (stepSampler draw priorVariance likelihoodVariance observations item)
        (stepSampler_interpretable drawI priorI likelihoodI observationsI item) input)) (SFinite.weightedLane _) =
      Laws.embed .sfin _ (interpret (filterStep draw priorVariance likelihoodVariance observations item)
        (filterStep_interpretable drawI priorI likelihoodI observationsI item) input) := by
  have samplerI := stepSampler_interpretable drawI priorI likelihoodI observationsI item
  have stepI := filterStep_interpretable drawI priorI likelihoodI observationsI item
  have scoredI : Interpretable ((predictive priorVariance likelihoodVariance observations item).rename
    skipPrevious) := (predictive_interpretable priorI likelihoodI observationsI item).rename _
  rw [show Laws.embed .prob _ (interpret _ samplerI input) = _ from
      interpret_bind_embed (left := .prob) (right := .prob) _ _ samplerI input,
    show Laws.embed .sfin _ (interpret _ stepI input) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ stepI input, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun moved => ?_
  change SFinite.bind (Laws.embed .prob _ (interpret (Phrase.ret (.pair (.var .head)
      ((predictive priorVariance likelihoodVariance observations item).rename skipPrevious))) samplerI.2
      (moved, input))) (SFinite.weightedLane _) =
    Laws.embed .sfin _ (interpret (scoreBlock _) (scoreBlock_interpretable scoredI) (moved, input))
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind, scoreBlock_apply scoredI]
  exact (congrArg (SFinite.weightedLane _) (interpret_weighed (pairI := samplerI.2) scoredI (moved, input))).trans
    (weightedLane_apply _ _)

end Steps

/-! ### Delivery -/

section Answer

variable {context : Ctx} {n : Nat} {α : Type} {source : Measure.Space α}
  {firstOrder : Semantics.FirstOrderContext context} {encoding : Continuous.Encoding source firstOrder}

/-- The keys read off the assignment at the head evaluate. -/
theorem keysOf_pure : ∀ items : List (Fin n),
    Pure (keysOf (.var .head : Val (Assignment n :: context) (Assignment n)) items)
  | [] => rfl
  | _ :: items => by
    simp only [Ch.Pure, keysOf, List.foldr_cons, Phrase.admitted, Bool.and_eq_true]
    exact ⟨rfl, keysOf_pure items⟩

/-- The seating the items before `item` spell reads measurably. -/
theorem seatingSubst_measurable (item : Fin n) :
    Semantics.MeasurableSubstitution (Semantics.FirstOrderContext.cons (.list .nat) firstOrder)
      (Semantics.FirstOrderContext.cons (.tensor [n] .nat) firstOrder) (seatingSubst item) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact keysOf_pure _
    | tail boundVar => exact (firstOrder.lookup boundVar).total
  measurable := fun _ => valueMeasurable _ _ _ _

theorem seated_pure (item : Fin n) : Pure (seated (context := context) item) := rfl

/-- The drawn lane's label evaluates. -/
theorem seatLabel_pure (horizon : Nat) :
    Pure (.pair (.tensorIndex (PitmanYor.laneLabels horizon) (.var .head)) .unit :
      Val (.index [horizon + 1] :: .list .nat :: context) (.product .nat .unit)) := rfl

/-- Item `k`'s seat, interpreted from the urn draw's interpretation. -/
noncomputable def drawStepMeaning {draw : Code (.list .nat :: context) .prob (.product .nat .unit)}
    (drawMeaning : Semantics.Interpretation (Semantics.FirstOrderContext.cons (.list .nat) firstOrder)
      (.product .nat .unit) draw) (item : Fin n) :
    Semantics.Interpretation (Semantics.FirstOrderContext.cons (.tensor [n] .nat) firstOrder) (.tensor [n] .nat)
      (drawStep draw item) :=
  (drawMeaning.subst (Semantics.FirstOrderContext.cons (.tensor [n] .nat) firstOrder) (seatingSubst item)
    (seatingSubst_measurable (firstOrder := firstOrder) item)).bind
    (Semantics.Interpretation.ret (seated item) (pure := seated_pure item)
      (valueMeasurable _ _ _ (seated_pure item)))

/-- Appendix D's urn draw, interpreted: the categorical call on the seat
weights, then the drawn lane's label. -/
noncomputable def seatDrawMeaning (horizon : Nat) :
    Semantics.Interpretation (Semantics.FirstOrderContext.cons (.list .nat) firstOrder)
      (.product .nat .unit) (seatDraw (context := context) horizon) :=
  (Distributions.Categorical.callInterpretation (horizon + 1)
    ⟨(Phrase.admitted_rename _ _).trans (PitmanYor.seatWeights_pure horizon), valueMeasurable _ _ _ _⟩).bind
    (Semantics.Interpretation.ret _ (pure := seatLabel_pure horizon) (valueMeasurable _ _ _ (seatLabel_pure horizon)))

variable {draw : Code (.list .nat :: context) .prob (.product .nat .unit)}
  {priorVariance likelihoodVariance : Val context .positive} {observations : Fin n → Val context .real}
  (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
  (observationsP : ∀ item, Pure (observations item))

include priorP likelihoodP observationsP in
/-- The predictive weight at the new assignment evaluates. -/
theorem predictive_pure (item : Fin n) :
    Pure ((predictive priorVariance likelihoodVariance observations item).rename skipPrevious) := by
  rw [Ch.Pure, Phrase.admitted_rename]
  simpa [Ch.Pure, predictive, predictiveAt, MemoBlock.itemKey, Phrase.admitted, Ty.total] using
    And.intro (step_pure likelihoodP observationsP item)
      (stateAfter_pure likelihoodP observationsP ((List.finRange n).take item.val) (priorState_pure priorP))

include priorP likelihoodP observationsP in
/-- Item `k`'s step as a properly weighted sampler at every encoding: the urn's
draw is the proposal, and the predictive weight at the drawn seat is the
weight. -/
noncomputable def stepAnswer
    (drawMeaning : Semantics.Interpretation (Semantics.FirstOrderContext.cons (.list .nat) firstOrder)
      (.product .nat .unit) draw) (item : Fin n) :
    Encoded.ChurchWeightedStepAnswer source firstOrder (.tensor [n] .nat) (.tensor [n] .nat)
      (filterStep draw priorVariance likelihoodVariance observations item) encoding where
  exhibit := stepSampler draw priorVariance likelihoodVariance observations item
  ledger := .nil
  holds := by
    have drawI := (FirstOrderInterpretation.ofInterpretation drawMeaning).interpretable
    have priorI := Interpretable.of_pure priorP
    have likelihoodI := Interpretable.of_pure likelihoodP
    have observationsI := fun item => Interpretable.of_pure (observationsP item)
    let density : Continuous.ChurchValue (Semantics.FirstOrderContext.cons (.tensor [n] .nat)
        (Semantics.FirstOrderContext.cons (.tensor [n] .nat) firstOrder)) .nnreal :=
      ⟨(predictive priorVariance likelihoodVariance observations item).rename skipPrevious,
        ⟨predictive_pure priorP likelihoodP observationsP item, valueMeasurable _ _ _ _⟩⟩
    let weighted := Continuous.weightedInterpretation (drawStepMeaning (firstOrder := firstOrder) drawMeaning item)
      density
    let step : FirstOrderInterpretation (Semantics.FirstOrderContext.cons (.tensor [n] .nat) firstOrder)
        (.tensor [n] .nat) (filterStep draw priorVariance likelihoodVariance observations item) :=
      ⟨filterStep_interpretable drawI priorI likelihoodI observationsI item⟩
    refine Continuous.law_view_of step
      ⟨weighted.meaning.kernel.precomp (Continuous.Encoding.extend (.tensor [n] .nat) (inner := encoding)).encode
        (Continuous.Encoding.extend (.tensor [n] .nat) (inner := encoding)).measurable,
        fun parameter => ?_, ⟨weighted, rfl⟩⟩
    obtain ⟨parameter, state⟩ := parameter
    rw [Measure.Kernel.precomp_apply, Measure.Kernel.precomp_apply]
    change Inference.ProperlyWeighted (step.kernel (state, encoding.encode parameter))
      (weighted.meaning.kernel (state, encoding.encode parameter))
    rw [← FirstOrderInterpretation.kernel_ofInterpretation weighted, FirstOrderInterpretation.kernel_apply,
      FirstOrderInterpretation.kernel_apply]
    exact properlyWeighted_of_law _ _ _ _ (stepSampler_law drawI priorI likelihoodI observationsI item _)

end Answer

end RePPL.Examples.CollapsedFilter
