import RePPL.Ch.Semantics.Retry
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Renaming
import Problib.Measure.Integral.Lebesgue.Algebra
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! One rejection attempt, synthesized from a bound on a real weight.

A model `normalize (condition proposal (toNNReal weight))` has no sampler, but
when `weight ≤ bound` at every draw and the bound is positive, one attempt is
Church code: draw from the proposal, draw a Uniform `u`, and accept the draw
when `u < weight / bound`. The accepted branch of that attempt is the model's
unnormalized law scaled by `1 / bound`, which is exactly what conditioning on
success divides out.

The clamp matters. A negative weight gives a negative threshold, which no
Uniform draw falls below, so the attempt rejects there exactly as the clamped
likelihood assigns zero mass.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- Accept the proposal draw at `.tail .head` when the Uniform draw at `.head`
falls below the weight over the bound. The weight is read at the proposal draw
and the bound at the caller's environment, both beneath the binders the
attempt introduces. -/
@[trust_claim] def Code.boundedAccept {context : Ctx} {ty : Ty} (weight : (context, ty) ⊢ ℝ)
    (bound : context ⊢ ℝ) : (context, ty, 𝕀) ⊢ Option ty :=
  .ite (.realLt (.intervalToReal (.var .head))
      (.realDiv (weight.rename (Renaming.weaken .unitInterval))
        (bound.rename fun boundVar => .tail (.tail boundVar))))
    (.inr (.var (.tail .head))) (.inl .unit)

/-- One rejection attempt against a bounded weight: a proposal draw, a Uniform
draw, and the accept test. It returns the draw on acceptance and `inl ()`
otherwise, which is the shape `retry` and `loop` repeat. -/
@[trust_claim] def Code.boundedAttempt {context : Ctx} {ty : Ty} (proposal : context ⊢ Prob ty)
    (weight : (context, ty) ⊢ ℝ) (bound : context ⊢ ℝ) :
    context ⊢ Prob (Option ty) :=
  .bind proposal (.bind Uniform (.ret (Code.boundedAccept weight bound)))

@[trust_claim] theorem Code.boundedAccept_pure {context : Ctx} {ty : Ty}
    {weight : (context, ty) ⊢ ℝ} {bound : context ⊢ ℝ} (total : ty.total = true)
    (weightPure : Pure weight) (boundPure : Pure bound) :
    Pure (Code.boundedAccept weight bound) := by
  have weightRenamed := (weight.admitted_rename (Renaming.weaken .unitInterval)).trans weightPure
  have boundRenamed := (bound.admitted_rename
    (fun boundVar => .tail (.tail boundVar) :
      Renaming context (.unitInterval :: ty :: context))).trans boundPure
  change Phrase.admitted _ = true
  simp_all [Code.boundedAccept, Phrase.admitted, Ty.total]

@[trust_claim] theorem Code.boundedAttempt_admitted {context : Ctx} {ty : Ty}
    {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}
    {bound : context ⊢ ℝ} (total : ty.total = true)
    (proposalAdmitted : proposal.admitted = true)
    (weightPure : Pure weight) (boundPure : Pure bound) :
    (Code.boundedAttempt proposal weight bound).admitted = true := by
  have accept := Code.boundedAccept_pure total weightPure boundPure
  simp_all [Code.boundedAttempt, Phrase.admitted, Uniform]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction

/-- The accept test is measurable in the draws and the environment. -/
@[trust_claim] theorem boundedAccept_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    {bound : context ⊢ ℝ} {boundPure : Pure bound}
    (boundMeasurable : ValueMeasurable environment .real bound boundPure) :
    ValueMeasurable
      (FirstOrderContext.cons .unitInterval (FirstOrderContext.cons result environment))
      (.sum .unit result) (Code.boundedAccept weight bound)
      (Code.boundedAccept_pure result.total weightPure boundPure) := by
  let inner := FirstOrderContext.cons .unitInterval (FirstOrderContext.cons result environment)
  intro set
  exact ValueMeasurable.ite
    (ValueMeasurable.realLt
      (ValueMeasurable.intervalToReal (ValueMeasurable.var inner .head))
      (ValueMeasurable.realDiv
        (weightMeasurable.rename inner (Renaming.weaken .unitInterval))
        (boundMeasurable.rename inner fun boundVar => .tail (.tail boundVar))))
    (ValueMeasurable.inr .unit (ValueMeasurable.var inner (.tail .head)))
    (ValueMeasurable.inl result (ValueMeasurable.unit inner))

open Classical in
/-- The accept test at a Uniform draw, a proposal draw, and an environment. -/
@[trust_claim] theorem boundedAccept_eval {context : Ctx} {ty : Ty}
    {weight : (context, ty) ⊢ ℝ} (weightPure : Pure weight)
    {bound : context ⊢ ℝ} (boundPure : Pure bound)
    (pure : Pure (Code.boundedAccept weight bound)) (draw : (ty% 𝕀).denote base)
    (sampled : ty.denote base) (input : Env base context) :
    (Code.boundedAccept weight bound).eval base pure (draw, (sampled, input)) =
      if Dedekind.lt draw.val
          (Dedekind.div (weight.eval base weightPure (sampled, input))
            (bound.eval base boundPure input))
      then Sum.inr sampled else Sum.inl () := by
  have weightRenamed := congrFun (Phrase.eval_rename base weight (Renaming.weaken .unitInterval)
    ((weight.admitted_rename (Renaming.weaken .unitInterval)).trans weightPure))
    (draw, (sampled, input))
  have boundRenamed := congrFun (Phrase.eval_rename base bound
    (fun boundVar => .tail (.tail boundVar) : Renaming context (.unitInterval :: ty :: context))
    ((bound.admitted_rename _).trans boundPure)) (draw, (sampled, input))
  simp only [JDen.comap] at weightRenamed boundRenamed
  have weakened : Renaming.eval base (Renaming.weaken (context := ty :: context) .unitInterval)
      ((draw, (sampled, input)) : Env base (.unitInterval :: ty :: context)) =
        ((sampled, input) : Env base (ty :: context)) := by
    apply Env.ext
    intro selected boundVar
    simp [Renaming.eval, Renaming.weaken, Var.get]
  rw [weakened] at weightRenamed
  have shifted : Renaming.eval base
      (fun boundVar => .tail (.tail boundVar) : Renaming context (.unitInterval :: ty :: context))
      (draw, (sampled, input)) = input := by
    apply Env.ext
    intro selected boundVar
    simp [Renaming.eval, Var.get]
  rw [shifted] at boundRenamed
  unfold Code.boundedAccept
  simp only [Phrase.eval]
  rw [weightRenamed, boundRenamed]
  split
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) draw.val = true at test
    simp only [boolIndicator, decide_eq_true_eq] at test
    exact (ite_eq_left test).symm
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) draw.val = false at test
    simp only [boolIndicator, decide_eq_false_iff_not] at test
    exact (ite_eq_right test).symm

/-- Clamping a real divided by a positive one is clamping the numerator, then
scaling by the reciprocal. A negative numerator clamps to zero on both sides. -/
@[trust_claim] theorem ofReal_div {numerator denominator : Carrier}
    (positive : Dedekind.lt Dedekind.zero denominator) :
    ENNReal.ofReal (Dedekind.div numerator denominator) =
      ENNReal.mul (ENNReal.ofReal (Dedekind.inverse denominator)) (ENNReal.ofReal numerator) := by
  have inverseNonnegative := Dedekind.inverse_nonnegative positive.left
  by_cases nonnegative : Dedekind.le Dedekind.zero numerator
  · rw [ENNReal.ofReal_of_nonnegative (Dedekind.div_nonnegative nonnegative positive.left),
      ENNReal.ofReal_of_nonnegative inverseNonnegative, ENNReal.ofReal_of_nonnegative nonnegative]
    apply congrArg ENNReal.finite
    apply Subtype.ext
    exact Dedekind.mul_comm _ _
  · have nonzero : denominator ≠ Dedekind.zero := fun zero =>
      positive.right (zero ▸ Dedekind.le_refl _)
    have quotient : ¬Dedekind.le Dedekind.zero (Dedekind.div numerator denominator) :=
      fun quotientNonnegative => nonnegative
        (Dedekind.div_mul_cancel numerator nonzero ▸
          Dedekind.mul_nonnegative quotientNonnegative positive.left)
    rw [ENNReal.ofReal_of_not_nonnegative quotient, ENNReal.ofReal_of_not_nonnegative nonnegative,
      ENNReal.mul_zero]

/-- A constant factor in a density comes out as a scalar. -/
@[trust_claim] theorem withDensity_mul_const {α : Type} {space : Space α} (measure : Measure space)
    (factor : ENNReal) {density : α → ENNReal} (measurable : ENNRealMeasurable space density) :
    measure.withDensity (fun value => ENNReal.mul factor (density value)) =
      Measure.smul factor (measure.withDensity density) := by
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.withDensity_apply _ _ setMeasurable,
    Measure.smul_apply_measurable _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    lintegral_smul _ _ measurable]

namespace Interpretation

/-- Any interpretation of a `normalize` is the normalization of its
source's, with the readiness that node demanded. The graph is functional, so the
source's interpretation may be any one. -/
@[trust_claim] theorem normalize_inversion {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty}
    (model : Interpretation environment result (.normalize source))
    (sourceInterpretation : Interpretation environment result source) :
    ∃ ready : sourceInterpretation.meaning.NormalizeReady,
      model.meaning.kernel = (sourceInterpretation.normalize ready).meaning.kernel := by
  obtain ⟨sourceMeaning, sourceDerivation, ready, kernel⟩ := model.derivation
  have same : sourceMeaning.kernel = sourceInterpretation.meaning.kernel :=
    unique ⟨sourceMeaning, sourceDerivation⟩ sourceInterpretation
  have transported : sourceInterpretation.meaning.NormalizeReady :=
    fun input => same ▸ ready input
  refine ⟨transported, kernel.trans ?_⟩
  apply Kernel.ext
  intro input
  exact Meaning.normalize_congr_at _ _ ready transported input input
    (congrArg (fun kernel => kernel input) same)

/-- Interpret one bounded attempt from its proposal and the measurability of
its weight and bound. -/
@[trust_claim] noncomputable def boundedAttempt {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    {bound : context ⊢ ℝ} {boundPure : Pure bound}
    (boundMeasurable : ValueMeasurable environment .real bound boundPure) :
    Interpretation environment (.sum .unit result) (Code.boundedAttempt proposal weight bound) :=
  proposalInterpretation.bind ((uniform _).bind
    (ret _ (boundedAccept_measurable (result := result) weightMeasurable boundMeasurable)))

/-- The accepted branch of one bounded attempt is the proposal weighted by the
chance of acceptance, the weight over the bound. The weight need not be
nonnegative: where it is negative the threshold is too, and nothing accepts. -/
@[trust_claim] theorem boundedAttempt_accepted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    {bound : context ⊢ ℝ} {boundPure : Pure bound}
    (boundMeasurable : ValueMeasurable environment .real bound boundPure)
    (input : Env base context)
    (positive : Dedekind.lt Dedekind.zero (bound.eval base boundPure input))
    (dominates : ∀ sampled, Dedekind.le (weight.eval base weightPure (sampled, input))
      (bound.eval base boundPure input)) :
    retryAccepted result (boundedAttempt proposalInterpretation weightMeasurable boundMeasurable)
        input =
      (proposalInterpretation.meaning.kernel input).withDensity (fun sampled =>
        ENNReal.ofReal (Dedekind.div (weight.eval base weightPure (sampled, input))
          (bound.eval base boundPure input))) := by
  classical
  apply Measure.ext
  intro set setMeasurable
  have imageMeasurable :=
    (MeasurableEmbedding.inr (Space.discrete Unit) result.space).image_measurable set setMeasurable
  rw [retryAccepted, Kernel.comap_apply, Measure.comap_apply _ _ setMeasurable]
  change (Meaning.bind _ _).kernel input _ = _
  rw [Meaning.bind_apply]
  refine (Measure.bind_apply _ _ imageMeasurable).trans ?_
  rw [Measure.withDensity_apply _ _ setMeasurable, ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  change ((uniform _).bind (ret _ (boundedAccept_measurable (result := result)
    weightMeasurable boundMeasurable))).meaning.kernel (sampled, input) _ = _
  rw [bind_ret_apply]
  refine (Measure.map_apply _ _ _ imageMeasurable).trans ?_
  change uniform01 _ = _
  let threshold := Dedekind.div (weight.eval base weightPure (sampled, input))
    (bound.eval base boundPure input)
  by_cases member : set sampled
  · have region : Set.preimage (fun draw => (Code.boundedAccept weight bound).eval base
          (Code.boundedAccept_pure result.total weightPure boundPure)
          (draw, (sampled, input)))
        (Set.image (MeasurableEmbedding.inr (Space.discrete Unit) result.space).function set) =
          fun draw : UnitInterval => Dedekind.lt draw.val threshold := by
      apply Set.ext
      intro draw
      show Set.image Sum.inr set ((Code.boundedAccept weight bound).eval base
        (Code.boundedAccept_pure result.total weightPure boundPure) (draw, (sampled, input))) ↔ _
      rw [boundedAccept_eval weightPure boundPure]
      by_cases below : Dedekind.lt draw.val threshold
      · rw [ite_eq_left below]
        exact ⟨fun _ => below, fun _ => ⟨sampled, member, rfl⟩⟩
      · rw [ite_eq_right below]
        exact ⟨fun ⟨_, _, impossible⟩ => (nomatch impossible), fun less => (below less).elim⟩
    have nonzero : bound.eval base boundPure input ≠ Dedekind.zero := fun zero =>
      positive.right (zero ▸ Dedekind.le_refl _)
    have atMostOne : Dedekind.le threshold Dedekind.one := by
      have scaled := Dedekind.mul_le_mul_nonnegative_right (dominates sampled)
        (Dedekind.inverse_nonnegative positive.left)
      rwa [Dedekind.mul_inverse_cancel nonzero] at scaled
    refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
    rw [uniform01_real_initial threshold atMostOne]
    simp [ennrealIndicator, ennrealPiecewise, member, threshold]
  · have region : Set.preimage (fun draw => (Code.boundedAccept weight bound).eval base
          (Code.boundedAccept_pure result.total weightPure boundPure)
          (draw, (sampled, input)))
        (Set.image (MeasurableEmbedding.inr (Space.discrete Unit) result.space).function set) =
          Set.empty := by
      apply Set.ext
      intro draw
      show Set.image Sum.inr set ((Code.boundedAccept weight bound).eval base
        (Code.boundedAccept_pure result.total weightPure boundPure) (draw, (sampled, input))) ↔ _
      rw [boundedAccept_eval weightPure boundPure]
      by_cases below : Dedekind.lt draw.val threshold
      · rw [ite_eq_left below]
        exact ⟨fun ⟨other, otherMember, equal⟩ =>
          member (Sum.inr.inj equal ▸ otherMember), fun impossible => impossible.elim⟩
      · rw [ite_eq_right below]
        exact ⟨fun ⟨_, _, impossible⟩ => (nomatch impossible), fun impossible => impossible.elim⟩
    refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
    refine (Measure.empty_apply uniform01).trans ?_
    simp [ennrealIndicator, ennrealPiecewise, member]

/-- The accepted branch of one bounded attempt is the conditioned model scaled
by the reciprocal of the bound. Normalizing divides that scalar out, so success
has the model's law. -/
@[trust_claim] theorem boundedAttempt_accepted_condition {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    {bound : context ⊢ ℝ} {boundPure : Pure bound}
    (boundMeasurable : ValueMeasurable environment .real bound boundPure)
    (input : Env base context)
    (positive : Dedekind.lt Dedekind.zero (bound.eval base boundPure input))
    (dominates : ∀ sampled, Dedekind.le (weight.eval base weightPure (sampled, input))
      (bound.eval base boundPure input)) :
    retryAccepted result (boundedAttempt proposalInterpretation weightMeasurable boundMeasurable)
        input =
      Measure.smul (ENNReal.ofReal (Dedekind.inverse (bound.eval base boundPure input)))
        ((proposalInterpretation.condition (.toNNReal weight)
          (ValueMeasurable.toNNReal weightMeasurable)).meaning.kernel input) := by
  rw [boundedAttempt_accepted proposalInterpretation weightMeasurable boundMeasurable input
    positive dominates, condition_apply]
  have densityMeasurable : ENNRealMeasurable result.space
      (fun sampled => ENNReal.ofReal (weight.eval base weightPure (sampled, input))) :=
    fun threshold => (weightMeasurable.comp (Space.pair_measurable
      (MeasurableMap.identity result.space)
      (MeasurableMap.constant result.space environment.space input))) (ofReal_measurable threshold)
  refine Eq.trans ?_ (withDensity_mul_const _ _ densityMeasurable)
  apply congrArg
  funext sampled
  exact ofReal_div positive

/-- An attempt rejects with the mass acceptance leaves: one less the model's
evidence over the bound. -/
@[trust_claim] theorem boundedAttempt_rejection {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    {bound : context ⊢ ℝ} {boundPure : Pure bound}
    (boundMeasurable : ValueMeasurable environment .real bound boundPure)
    (input : Env base context)
    (positive : Dedekind.lt Dedekind.zero (bound.eval base boundPure input))
    (dominates : ∀ sampled, Dedekind.le (weight.eval base weightPure (sampled, input))
      (bound.eval base boundPure input)) :
    retryWeight result (boundedAttempt proposalInterpretation weightMeasurable boundMeasurable)
        input =
      ENNReal.sub ENNReal.one
        (ENNReal.mul (ENNReal.ofReal (Dedekind.inverse (bound.eval base boundPure input)))
          ((proposalInterpretation.condition (.toNNReal weight)
            (ValueMeasurable.toNNReal weightMeasurable)).meaning.kernel input Set.univ)) := by
  have conservation := retry_conservative result
    (boundedAttempt proposalInterpretation weightMeasurable boundMeasurable) input
  rw [boundedAttempt_accepted_condition proposalInterpretation weightMeasurable boundMeasurable
    input positive dominates, Measure.smul_apply_measurable _ _ (Space.univ _)] at conservation
  have finite : ENNReal.Finite (ENNReal.mul
      (ENNReal.ofReal (Dedekind.inverse (bound.eval base boundPure input)))
      ((proposalInterpretation.condition (.toNNReal weight)
        (ValueMeasurable.toNNReal weightMeasurable)).meaning.kernel input Set.univ)) := by
    revert conservation
    generalize ENNReal.mul _ _ = accepted
    intro conservation
    cases accepted with
    | top =>
      generalize retryWeight _ _ _ = rejected at conservation
      cases rejected <;> cases conservation
    | finite _ => exact True.intro
  rw [← conservation, ENNReal.add_sub_cancel_right finite]

end Interpretation

end Semantics

end RePPL.Ch
