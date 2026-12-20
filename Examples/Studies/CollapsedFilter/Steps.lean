module
import RePPL.Inference.Derive.ADEV

public import Examples.Studies.CollapsedFilter.Filter
public import RePPL.Inference.SMC
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Distributions.Categorical.Call
public import Probability.QuasiBorel.SFinite.Weighting.Reading

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! # The filter's steps as weighted samplers

`runSMC` takes one properly weighted step open in a runtime coordinate.
The fixed `stepSampler` seats that coordinate by the urn's draw and pairs the
new assignment with its predictive weight. The urn is the proposal and the
predictive at the drawn seat is the weight, so this is the bootstrap step of
the collapsed filter, not Fearnhead's locally optimal one.

`stepSampler_law` is the step at the law: the sampler's weighted law is
`filterStep`'s. `properlyWeighted_of_law` reads any such equation on the
first-order carriers, where the request lives, and `stepAnswer` packs it at
every encoding. Its delivery interpretation is assembled from constructors,
with every value's measurability from `valueMeasurable`. The example's urn draw
has one (`seatDrawMeaning`).
-/

namespace Examples.Studies.CollapsedFilter.Steps

open RePPL

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Distributions.Normal.Statistic (State update)

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Tactic RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Law RePPL.Inference.SMC RePPL.Inference.SMC.Templates
open Probability Probability.QuasiBorel
open Probability.Measure (Set)

/-! ### Reading a weighted law as proper weighting -/

section Bridge

variable {context : Ctx} {ty : Ty}

/-- A probability program of weighted pairs whose weighted law is a program's
law reads, on the first-order carriers, as a properly weighted sampler of it. -/
theorem properlyWeighted_of_law (result : Syntax.FirstOrder ty) {target : Code context .sfin ty}
    {sampler : Code context .prob (.product ty (.real .nonneg))} (targetS : Safe target Set.univ)
    (samplerS : Safe sampler Set.univ) (input : (environment context).Carrier)
    (law : SFinite.bind (Laws.embed .prob _ (meaning sampler samplerS input))
        (Probability.QuasiBorel.SFinite.weightedLane (space ty)) =
      Laws.embed .sfin _ (meaning target targetS input)) :
    Inference.ProperlyWeighted (lawMeasure .sfin result (meaning target targetS input))
      (lawMeasure .prob (.product result (.real .nonneg)) (meaning sampler samplerS input)) := by
  refine ⟨(Probability.StandardBorel.toGiry (Syntax.FirstOrder.standardBorel _) _).property, ?_⟩
  rw [lawMeasure_eq, lawMeasure_eq, ← law]
  exact (SFinite.weightedPairs_read (meaning sampler samplerS input)
    (toAtomic_measurable result)).symm

end Bridge

/-! ### Item `k`'s weighted step -/

section Steps

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))
  (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- A draw paired with its weight reads as the draw and the weight's value
there. The weight stays opaque, so the pair unfolds without it. -/
theorem meaning_weighed {current : Ctx} {ty : Ty} {weight : Val (ty :: current) (.real .nonneg)}
    (weightS : Safe weight Set.univ) {pairS : Safe (Phrase.pair (.var .head) weight) Set.univ}
    (input : (environment (ty :: current)).Carrier) :
    meaning (Phrase.pair (.var .head) weight) pairS input =
      (input.1, meaning weight weightS input) := by
  rw [pair_apply _ _ pairS (Safe.var _) weightS, var_apply, lookup_head]

/-- Item `k`'s weighted sampler: seat it by the urn's draw, and pair the new
assignment with its predictive weight. -/
def stepSampler (item : Val (Assignment n :: context) (.index [n])) :
    Code (Assignment n :: context) .prob (.product (Assignment n) (.real .nonneg)) :=
  ch% do
    let assignment ← Urn.drawStep draw item
    pure (assignment, (Filter.predictive priorVariance likelihoodVariance observations item).rename Filter.skipPrevious)

variable {draw priorVariance likelihoodVariance observations} (drawS : Safe draw Set.univ)
  (priorS : Safe priorVariance Set.univ) (likelihoodS : Safe likelihoodVariance Set.univ)
  (observationsS : Safe observations Set.univ)

include drawS priorS likelihoodS observationsS in
theorem stepSampler_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) :
    Safe (stepSampler draw priorVariance likelihoodVariance observations item) Set.univ :=
  Safe.bind (Urn.drawStep_safe drawS itemS)
    (Safe.ret (Safe.pair (Safe.var _)
      (Safe.rename _ _ (Filter.predictive_safe priorS likelihoodS observationsS itemS))))

attribute [local irreducible] Filter.predictive Conjugate.stateAfter earlierItems seatAt itemCoordinates

include drawS priorS likelihoodS observationsS in
/-- The step sampler's weighted law is the step's law. -/
theorem stepSampler_law {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) (input : (environment (Assignment n :: context)).Carrier) :
    SFinite.bind
        (Laws.embed .prob _
          (meaning (stepSampler draw priorVariance likelihoodVariance observations item)
            (stepSampler_safe drawS priorS likelihoodS observationsS itemS) input))
        (Probability.QuasiBorel.SFinite.weightedLane _) =
      Laws.embed .sfin _
        (meaning (Filter.filterStep draw priorVariance likelihoodVariance observations item)
          (Filter.filterStep_safe drawS priorS likelihoodS observationsS itemS) input) := by
  have samplerS := stepSampler_safe drawS priorS likelihoodS observationsS itemS
  have stepS := Filter.filterStep_safe drawS priorS likelihoodS observationsS itemS
  have scoredS : Safe
      ((Filter.predictive priorVariance likelihoodVariance observations item).rename
        Filter.skipPrevious)
      Set.univ := Safe.rename _ _ (Filter.predictive_safe priorS likelihoodS observationsS itemS)
  have pairS : Safe
      (Phrase.pair (.var .head)
        ((Filter.predictive priorVariance likelihoodVariance observations item).rename
          Filter.skipPrevious))
      Set.univ := Safe.pair (Safe.var _) scoredS
  rw [show Laws.embed .prob _ (meaning _ samplerS input) = _
      from bind_embed_everywhere (left := .prob) (right := .prob) _ _ samplerS
        (Urn.drawStep_safe drawS itemS) (Safe.ret pairS) input,
    show Laws.embed .sfin _ (meaning _ stepS input) = _
      from bind_embed_everywhere (left := .sfin) (right := .sfin) _ _ stepS
        (Safe.lift (Urn.drawStep_safe drawS itemS)) (Filter.scoreBlock_safe scoredS) input,
    SFinite.bind_assoc, MemoBlock.lift_everywhere _ _ (Urn.drawStep_safe drawS itemS)]
  refine SFinite.bind_congr rfl fun moved => ?_
  change SFinite.bind (Laws.embed .prob _ (meaning (Phrase.ret (.pair (.var .head)
      ((Filter.predictive priorVariance likelihoodVariance observations item).rename Filter.skipPrevious)))
      (Safe.ret pairS) (moved, input))) (Probability.QuasiBorel.SFinite.weightedLane _) =
    Laws.embed .sfin _ (meaning (Filter.scoreBlock _) (Filter.scoreBlock_safe scoredS) (moved, input))
  rw [ret_everywhere, Laws.embed_unit, SFinite.pure_bind, Filter.scoreBlock_apply scoredS]
  refine (congrArg (Probability.QuasiBorel.SFinite.weightedLane _)
      (meaning_weighed (pairS := pairS) scoredS (moved, input))).trans
    ?_
  let weight := meaning
    ((Filter.predictive priorVariance likelihoodVariance observations item).rename
      Filter.skipPrevious)
    scoredS (moved, input)
  exact (SFinite.pure_bind moved
      (Hom.comp (Probability.QuasiBorel.SFinite.weightedLane _)
        (Space.pair (Hom.identity _) (Hom.constant _ _ weight)))).symm.trans
    (Examples.Studies.CollapsedFilter.Support.bind_weightedLane (SFinite.pure _ moved) weight)

end Steps

/-! ### Delivery -/

section Answer

variable {context : Ctx} {n : Nat} {α : Type} {source : Measure.Space α}
  {firstOrder : Carrier.Space.FirstOrderContext context}
  {encoding : Inference.Exact.Encoded.Encoding source firstOrder}

include firstOrder in
/-- The seating the items before `item` spell evaluates. -/
theorem seatingSubst_pure {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item) :
    ∀ {ty : Ty} (boundVar : Var (.list .nat :: context) ty),
      Pure (Urn.seatingSubst (context := context) item boundVar)
  | _, .head => keysOf_pure rfl (earlierItems_call_pure itemP)
  | _, .tail boundVar => (firstOrder.lookup boundVar).total

theorem seated_pure {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item) :
    Pure (Urn.seated item) :=
  seatAt_call_pure rfl ((Phrase.admitted_rename _ _).trans itemP) rfl

/-- The drawn lane's label evaluates. -/
theorem seatLabel_pure (horizon : Nat) :
    Pure (.pair (.tensorIndex (PitmanYor.laneLabels (n := horizon)) (.var .head)) .unit : Val
      (.index [horizon + 1] :: .list .nat :: context) (.product .nat .unit)) :=
  rfl

/-- Item `k`'s seat, interpreted from the urn draw's interpretation. -/
theorem drawStepMeaning {draw : Code (.list .nat :: context) .prob (.product .nat .unit)}
    (drawMeaning : FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons (.list .nat) firstOrder) (.product .nat .unit) draw)
    {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item) :
    FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat) firstOrder)
      (.tensor [n] .nat) (Urn.drawStep draw item) :=
  (drawMeaning.subst (Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat) firstOrder)
      (Urn.seatingSubst item) (fun boundVar =>
        Safe.of_pure (seatingSubst_pure (firstOrder := firstOrder) itemP boundVar) _)).bind
    (FirstOrderInterpretation.ret (seated_pure itemP))

/-- The collapsed-filter example's urn draw, interpreted: the categorical call on the seat
weights, then the drawn lane's label. -/
theorem seatDrawMeaning (horizon : Nat) :
    FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons (.list .nat) firstOrder)
      (.product .nat .unit) (Urn.seatDraw (context := context) horizon) :=
  (Distributions.Categorical.Call.callInterpretation (horizon + 1)
      ⟨(Phrase.admitted_rename _ _).trans (PitmanYor.seatWeights_pure horizon),
        valueMeasurable _ _ _ _⟩).bind
    (FirstOrderInterpretation.ret (seatLabel_pure horizon))

variable {draw : Code (.list .nat :: context) .prob (.product .nat .unit)}
  {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations)

include priorP likelihoodP observationsP in
/-- The predictive weight at the new assignment evaluates. -/
theorem predictive_pure {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item) :
    Pure ((Filter.predictive priorVariance likelihoodVariance observations item).rename
      Filter.skipPrevious) := by
  have itemWeakP : Pure (item.weaken .nat) := (Phrase.admitted_rename _ _).trans itemP
  have selectedP : Pure ((((earlierItems (n := n) (m := n)).call
      (.base Syntax.Binding.Substitution.empty)).app (itemCoordinates n)).app (item.weaken .nat)) :=
    earlierItems_call_pure (n := n) (item := item.weaken .nat) itemWeakP
  have stateP :=
    Conjugate.stateAfter_pure likelihoodP observationsP selectedP (Conjugate.priorState_pure priorP)
  have stepP := Conjugate.step_pure likelihoodP observationsP
  simp [Syntax.Core.Pure, Filter.predictive, Phrase.admitted, Phrase.admitted_rename, Ty.total,
    State, stateP, stepP, itemWeakP, itemP]

attribute [local irreducible] Filter.predictive Conjugate.stateAfter earlierItems seatAt itemCoordinates

include priorP likelihoodP observationsP in
/-- Item `k`'s step as a properly weighted sampler at every encoding: the urn's
draw is the proposal, and the predictive weight at the drawn seat is the
weight.

Constructs a `WeightedStepAnswer` for `Filter.filterStep`. At each
parameter and incoming assignment, its delivered code returns a new assignment
and a nonnegative weight. The weighted expectation of every nonnegative
measurable observable equals its integral against that filter step's
unnormalized measure. An assignment is a length-`n` array of natural-number
cluster labels. `item` selects the observation whose label is updated.

`firstOrder` supplies first-order carriers for the context, and `encoding`
measurably maps parameters from `source` into that context. `drawMeaning`
certifies that the probability proposal, which reads the earlier cluster
labels, is safe in every first-order environment. The selected index, both
positive variance expressions, and the observation tensor must be pure, as
required by `itemP`, `priorP`, `likelihoodP`, and `observationsP`. The returned
proof connects the code to the step's measure at every encoded parameter and
incoming assignment. -/
noncomputable def stepAnswer
    (drawMeaning : FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons (.list .nat) firstOrder) (.product .nat .unit) draw)
    {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item) :
    Encoded.WeightedStepAnswer source firstOrder (.tensor [n] .nat)
      (Filter.filterStep draw priorVariance likelihoodVariance observations item) encoding where
  exhibit := stepSampler draw priorVariance likelihoodVariance observations item
  holds := by
    refine (RePPL.Inference.Weighted.Law.toLaw
      (e := Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat) firstOrder)
      (o := .tensor [n] .nat)
      (encode := (Inference.Exact.Encoded.Encoding.extend (.tensor [n] .nat)
        (inner := encoding)).encode)
      (measurable := (Inference.Exact.Encoded.Encoding.extend (.tensor [n] .nat)
        (inner := encoding)).measurable) ⟨_, ?_⟩).holds
    have drawS := drawMeaning.safe
    have priorS := Safe.of_pure priorP Set.univ
    have likelihoodS := Safe.of_pure likelihoodP Set.univ
    have observationsS := Safe.of_pure observationsP Set.univ
    have itemS := Safe.of_pure itemP Set.univ
    let density : Inference.Exact.Plan.ChurchValue
        (Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat)
          (Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat) firstOrder))
        (.real .nonneg) :=
      ⟨(Filter.predictive priorVariance likelihoodVariance observations item).rename
          Filter.skipPrevious,
        ⟨predictive_pure priorP likelihoodP observationsP itemP, valueMeasurable _ _ _ _⟩⟩
    let weighted := Inference.Exact.Tools.weightedProgramFirstOrder
      (drawStepMeaning (firstOrder := firstOrder) drawMeaning itemP) density
      (Safe.rename _ _ (Filter.predictive_safe priorS likelihoodS observationsS itemS))
    let step : FirstOrderInterpretation
        (Carrier.Space.FirstOrderContext.cons (.tensor [n] .nat) firstOrder) (.tensor [n] .nat)
        (Filter.filterStep draw priorVariance likelihoodVariance observations item) :=
      ⟨Filter.filterStep_safe drawS priorS likelihoodS observationsS itemS⟩
    refine Inference.Exact.Plan.law_view_of step
      ⟨(weighted.kernel).precomp
          (Inference.Exact.Encoded.Encoding.extend (.tensor [n] .nat) (inner := encoding)).encode
          (Inference.Exact.Encoded.Encoding.extend (.tensor [n] .nat) (inner := encoding)).measurable,
        fun parameter => ?_, ⟨weighted, rfl⟩⟩
    obtain ⟨parameter, state⟩ := parameter
    rw [Measure.Kernel.precomp_apply, Measure.Kernel.precomp_apply]
    change Inference.ProperlyWeighted (step.kernel (state, encoding.encode parameter))
      (weighted.kernel (state, encoding.encode parameter))
    rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
    exact properlyWeighted_of_law _ _ _ _
      (stepSampler_law drawS priorS likelihoodS observationsS itemS _)

end Answer

end Examples.Studies.CollapsedFilter.Steps
