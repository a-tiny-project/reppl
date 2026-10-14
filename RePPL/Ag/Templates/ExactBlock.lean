import RePPL.Ag.Weighted.Finite
import RePPL.Ag.Weighted.Compose
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Continuous.Presentation
import RePPL.Ag.Continuous.Encoding
import RePPL.Ag.Reflection.DiscreteCertificate.Table
import RePPL.Ch.Surface
import Trust.Claim

/-! Exact finite blocks in an open context, as properly weighted samplers.

A hybrid algorithm fills a Monte Carlo hole with exact inference. The hole is
open: a PClean row's discrete choices depend on the entities drawn before it,
so the exact block's mass is a function of those earlier choices. This
template delivers, for a block in context `Γ`, Church code in `Γ` that draws
from the normalized block and returns its mass as the weight.

The template has two premises, each a request about the block itself:

- `block.mass`: a `ChurchIntegralAnswer` of the constant-one integrand. Its
  exhibit is a pure Church value in `Γ`, the block's mass as a function of
  the context.
- `block.sampler`: an answer to `normalizedRequest`. Its exhibit is
  probability code in `Γ` that equals the normalized block wherever the block
  is normalizable, and is some probability measure elsewhere.

The body pairs the sampler's draw with the mass value. Its contract is
Problib's `normalized_properlyWeighted`, applied at every parameter. The body
never reads the block's source, so any producer of the two premises serves:
exact enumeration, a knowledge-compiled circuit, or a conjugate formula.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Ch Ch.Semantics Continuous Problib.Measure Problib.Real Problib.Inference
open RePPL.Ag.Weighted

variable {α : Type} {parameters : Space α} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {measurable : MeasurableMap parameters environment.space encode}
  {encoding : Encoding parameters environment}

/-- A sampler for a normalized target, open in a candidate normalizer. At a
point whose normalizer is the target's total mass, the sampler is the
normalized target wherever that exists. Elsewhere it is unconstrained. Church's
own `normalize` needs a finite nonzero mass at every input, so a block whose
mass vanishes at some context values has no `normalize` source to ask a
sampling request about. -/
@[implicit_reducible] def normalizedRequest {β : Type} {output : Space β}
    (delivery : Interface (Kernel (Space.product parameters FirstOrder.nnreal.space) output)) :
    Request (Kernel (Space.product parameters FirstOrder.nnreal.space) output) :=
  request delivery fun target sampler => ∀ point : α × NNReal,
    target point Set.univ = ENNReal.finite point.2 →
      ∀ defined : Measure.IsNormalizable (target point),
        sampler point = Measure.normalize (target point) defined

/-- The class form of `NormalizedSampler p`: exact draws from the program's
measure normalized by a mass that the sampler reads after the program's own
parameters. -/
abbrev Encoded.ChurchNormalizedAnswer {ty : Ty} (parameters : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (grade : Grade)
    (program : Code context grade ty)
    (encoding : Encoding parameters environment := by infer_encoding) :=
  Answer (churchLawSubject (.nnreal :: context) grade ty)
    ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
      (FirstOrderContext.cons .nnreal environment) result .prob
        (Encoding.extend .nnreal (inner := encoding)))).pullback
      (familyView (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) result
        (Encoding.extend .nnreal (inner := encoding)).encode
        (Encoding.extend .nnreal (inner := encoding)).measurable))
    (program.weaken .nnreal)

/-- The template body: bind the mass once, draw from the sampler at that mass,
and return the draw with it. -/
def blockCode {ty : Ty} (mass : context ⊢ ℝ≥0) (sampler : (context, ℝ≥0) ⊢ Prob ty) :
    context ⊢ Prob (ty × ℝ≥0) :=
  .bind (.ret mass) (.bind sampler (.ret (.pair (.var .head) (.var (.tail .head)))))

private theorem blockReturn_measurable {ty : Ty} (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons result (FirstOrderContext.cons .nnreal environment))
      (.product result .nnreal) (.pair (.var .head) (.var (.tail .head)))
      (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩) :=
  ValueMeasurable.pair
    (ValueMeasurable.var (FirstOrderContext.cons result (FirstOrderContext.cons .nnreal environment))
      .head)
    (ValueMeasurable.var (FirstOrderContext.cons result (FirstOrderContext.cons .nnreal environment))
      (.tail .head))

/-- The body's interpretation, built from the mass value and the sampler's. -/
noncomputable def blockInterpretation {ty : Ty} {result : FirstOrder ty}
    (mass : ChurchValue environment .nnreal) {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerMeaning : Interpretation (FirstOrderContext.cons .nnreal environment) result sampler) :
    Interpretation environment (.product result .nnreal) (blockCode mass.value sampler) :=
  (Interpretation.ret mass.value mass.evidence.measurable).bind
    (samplerMeaning.bind (Interpretation.ret _ (blockReturn_measurable (environment := environment) result)))

/-- The body is admitted whenever the sampler is. -/
theorem blockCode_runnable {ty : Ty} (result : FirstOrder ty) (mass : ChurchValue environment .nnreal)
    {sampler : (context, ℝ≥0) ⊢ Prob ty} (samplerRuns : Runnable sampler) :
    Runnable (blockCode mass.value sampler) :=
  Runnable.bind _ _ (Runnable.ret _ mass.evidence.pure) (Runnable.bind _ _ samplerRuns
    (Runnable.ret _ (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩)))

/-- At each context the body is Problib's block draw: the sampler's law at the
mass, with the mass attached. -/
theorem blockInterpretation_apply {ty : Ty} {result : FirstOrder ty}
    (mass : ChurchValue environment .nnreal) {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerMeaning : Interpretation (FirstOrderContext.cons .nnreal environment) result sampler)
    (input : Env base context) :
    ⟦blockInterpretation mass samplerMeaning⟧ input =
      (⟦samplerMeaning⟧ (mass.eval input, input)).map (fun value => (value, mass.eval input))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space weightSpace (mass.eval input))) := by
  change ((Meaning.ret mass.value mass.evidence.measurable).bind
    (samplerMeaning.bind (Interpretation.ret _ (blockReturn_measurable (environment := environment) result))).meaning).kernel
      input = _
  rw [Meaning.ret_bind_apply, Interpretation.bind_ret_apply]
  exact map_congr_fun _ _ _ _ rfl fun _ => rfl

/-- The open exact-block template. Its premises are the block's mass, as a
Church value in the block's context, and a sampler for the normalized block,
open in that mass. The body binds the mass once, so the delivered weight and
the sampler read one computation. The contract is `normalized_properlyWeighted`
at every parameter. No weight is written by hand. -/
def exactBlock {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty)
    (interpreted : Nonempty (Interpretation environment result block))
    (mass : Encoded.ChurchIntegralAnswer parameters environment result grade block
      (fun _ => ENNReal.one) encoding)
    (sampler : Answer (churchLawSubject (.nnreal :: context) grade ty)
      ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) result .prob
          (Encoding.extend .nnreal (inner := encoding)))).pullback
        (familyView (Space.product parameters FirstOrder.nnreal.space)
          (FirstOrderContext.cons .nnreal environment) result
          (Encoding.extend .nnreal (inner := encoding)).encode
          (Encoding.extend .nnreal (inner := encoding)).measurable))
      (block.weaken .nnreal)) :
    Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product result .nnreal) .prob encoding)).pullback
        (familyView parameters environment result
          encoding.encode encoding.measurable)) block where
  exhibit := blockCode mass.exhibit.value sampler.exhibit
  ledger := mass.ledger.append sampler.ledger
  holds := by
    let blockMeaning := chosen interpreted
    let weakenedMeaning :=
      blockMeaning.rename (FirstOrderContext.cons .nnreal environment) (Renaming.weaken .nnreal)
    obtain ⟨samplerKernel, satisfies, samplerMeaning, samplerLaw⟩ :=
      law_holds sampler weakenedMeaning
    subst samplerLaw
    refine law_holds_of blockMeaning
      ⟨(blockInterpretation mass.exhibit samplerMeaning).meaning.kernel.precomp encoding.encode
        encoding.measurable, ?_, blockInterpretation mass.exhibit samplerMeaning, rfl⟩
    intro parameter
    let input := encoding.encode parameter
    let normalizer := mass.exhibit.eval input
    have weakened : ⟦weakenedMeaning⟧ (normalizer, input) = ⟦blockMeaning⟧ input := by
      change ⟦blockMeaning⟧ (Renaming.eval base (Renaming.weaken .nnreal) (normalizer, input)) = _
      rw [Renaming.eval_weaken]
    have total : ⟦blockMeaning⟧ input Set.univ = ENNReal.finite normalizer := by
      have integral := mass.satisfaction parameter
      rw [law_target_apply mass blockMeaning parameter, lintegral_const, ENNReal.one_mul]
        at integral
      exact integral.trans (mass.realization parameter).symm
    have conditional : ∀ nonzero : normalizer ≠ NNReal.zero,
        ⟦samplerMeaning⟧ (normalizer, input) = Measure.normalize (⟦blockMeaning⟧ input)
          (Measure.IsNormalizable.of_finite_mass total nonzero) := by
      intro nonzero
      have law := satisfies (parameter, normalizer)
        ((congrArg (fun measure => measure Set.univ) weakened).trans total)
        (weakened ▸ Measure.IsNormalizable.of_finite_mass total nonzero)
      refine law.trans ?_
      exact Measure.normalize_congr weakened _ _
    change ProperlyWeighted (⟦blockMeaning⟧ input) (⟦blockInterpretation mass.exhibit samplerMeaning⟧ input)
    rw [blockInterpretation_apply]
    exact normalized_properlyWeighted (samplerMeaning.probability (normalizer, input)) normalizer total
      conditional

/-! ### Enumerated premises for a discrete fragment

A Pluck fragment (`Reflection/DiscreteCertificate/Fragment.lean`) draws flips,
scores by weights, and branches on Booleans, with thresholds and weights that
may read its outer context. Its integral is a finite sum over its flips. The
compiler below writes that sum as a Church value in the outer context: the
fragment's own Booleans become literals, and its outer variables stay
variables. Both premises of `exactBlock` follow: the mass is the sum of the
constant one, and the sampler draws `true` with the ratio of the `true` mass
to the whole mass. -/

open RePPL.Ag.Reflection.Discrete Problib.Measure.Real

/-- Values that close a fragment's inner binders over its outer context. The
fragment binds its drawn Booleans, and a unit after each score or branch. -/
inductive Closing : Ctx → Ctx → Type where
  | root (outer : Ctx) : Closing outer outer
  | bool {inner outer : Ctx} (value : Bool) : Closing inner outer → Closing (.bool :: inner) outer
  | unit {inner outer : Ctx} : Closing inner outer → Closing (.unit :: inner) outer

namespace Closing

/-- The inner environment a closing reads at an outer environment. -/
def env : {inner outer : Ctx} → Closing inner outer → Env base outer → Env base inner
  | _, _, .root _, input => input
  | _, _, .bool value rest, input => (value, rest.env input)
  | _, _, .unit rest, input => ((), rest.env input)

/-- An inner variable as an outer value: a closed literal or an outer variable. -/
def lookup : {inner outer : Ctx} → {ty : Ty} → Closing inner outer → Var inner ty → (outer ⊢ ty)
  | _, _, _, .root _, bound => .var bound
  | _, _, _, .bool value _, .head => .bool value
  | _, _, _, .bool _ rest, .tail bound => rest.lookup bound
  | _, _, _, .unit _, .head => .unit
  | _, _, _, .unit rest, .tail bound => rest.lookup bound

theorem lookup_pure : {inner outer : Ctx} → {ty : Ty} → (closing : Closing inner outer) →
    (bound : Var inner ty) → ty.total = true → Pure (closing.lookup bound)
  | _, _, _, .root _, _, total => total
  | _, _, _, .bool _ _, .head, _ => rfl
  | _, _, _, .bool _ rest, .tail bound, total => rest.lookup_pure bound total
  | _, _, _, .unit _, .head, _ => rfl
  | _, _, _, .unit rest, .tail bound, total => rest.lookup_pure bound total

theorem lookup_eval : {inner outer : Ctx} → {ty : Ty} → (closing : Closing inner outer) →
    (bound : Var inner ty) → (total : ty.total = true) → (input : Env base outer) →
    (closing.lookup bound).eval base (closing.lookup_pure bound total) input =
      bound.get base (closing.env input)
  | _, _, _, .root _, _, _, _ => rfl
  | _, _, _, .bool _ _, .head, _, _ => rfl
  | _, _, _, .bool _ rest, .tail bound, total, input => rest.lookup_eval bound total input
  | _, _, _, .unit _, .head, _, _ => rfl
  | _, _, _, .unit rest, .tail bound, total, input => rest.lookup_eval bound total input

end Closing

/-- A conditional value evaluates its selected arm. -/
private theorem eval_ite {outer : Ctx} {ty : Ty} (condition : outer ⊢ 𝔹)
    (left right : outer ⊢ ty) (pure : Pure (Val.ite condition left right))
    (input : Env base outer) :
    (Val.ite condition left right).eval base pure input =
      cond (condition.eval base (Pure.left pure) input)
        (left.eval base (Pure.left (Pure.right pure)) input)
        (right.eval base (Pure.right (Pure.right pure)) input) := by
  simp only [Phrase.eval]
  cases condition.eval base (Pure.left pure) input <;> rfl

/-- A fragment Boolean as an outer value. -/
def emitBoolean {inner outer : Ctx} {value : inner ⊢ 𝔹} :
    Boolean value → Closing inner outer → (outer ⊢ 𝔹)
  | .var bound, closing => closing.lookup bound
  | .literal given, _ => .bool given
  | .ite condition left right, closing =>
      .ite (emitBoolean condition closing) (emitBoolean left closing) (emitBoolean right closing)

theorem emitBoolean_pure {inner outer : Ctx} {value : inner ⊢ 𝔹}
    (expression : Boolean value) (closing : Closing inner outer) :
    Pure (emitBoolean expression closing) := by
  induction expression with
  | var bound => exact closing.lookup_pure bound rfl
  | literal given => rfl
  | ite condition left right conditionPure leftPure rightPure =>
      exact Bool.and_eq_true_iff.mpr ⟨conditionPure,
        Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩⟩

theorem emitBoolean_eval {inner outer : Ctx} {value : inner ⊢ 𝔹}
    (expression : Boolean value) (closing : Closing inner outer)
    (pure : Pure (emitBoolean expression closing)) (input : Env base outer) :
    (emitBoolean expression closing).eval base pure input =
      expression.eval (Valuation.of (closing.env input)) := by
  induction expression with
  | var bound => exact closing.lookup_eval bound rfl input
  | literal given => rfl
  | ite condition left right conditionEq leftEq rightEq =>
      refine (eval_ite (emitBoolean condition closing) (emitBoolean left closing)
        (emitBoolean right closing) pure input).trans ?_
      rw [conditionEq, leftEq, rightEq]
      rfl

/-- A flip threshold as an outer value. -/
def emitThreshold {inner outer : Ctx} {threshold : (inner, 𝕀) ⊢ 𝕀} :
    Threshold threshold → Closing inner outer → (outer ⊢ 𝕀)
  | .literal given, _ => .interval given
  | .parameter bound, closing => closing.lookup bound

theorem emitThreshold_pure {inner outer : Ctx} {threshold : (inner, 𝕀) ⊢ 𝕀}
    (expression : Threshold threshold) (closing : Closing inner outer) :
    Pure (emitThreshold expression closing) := by
  cases expression with
  | literal given => rfl
  | parameter bound => exact closing.lookup_pure bound rfl

theorem emitThreshold_eval {inner outer : Ctx} {threshold : (inner, 𝕀) ⊢ 𝕀}
    (expression : Threshold threshold) (closing : Closing inner outer)
    (pure : Pure (emitThreshold expression closing)) (input : Env base outer) :
    (emitThreshold expression closing).eval base pure input =
      expression.value (closing.env input) := by
  cases expression with
  | literal given => rfl
  | parameter bound => exact closing.lookup_eval bound rfl input

/-- A score weight as an outer value. -/
def emitWeight {inner outer : Ctx} {weight : inner ⊢ ℝ≥0} :
    Weight weight → Closing inner outer → (outer ⊢ ℝ≥0)
  | .literal given, _ => .nnrat given
  | .parameter bound, closing => closing.lookup bound
  | .ite condition high low, closing =>
      .ite (emitBoolean condition closing) (emitWeight high closing) (emitWeight low closing)

theorem emitWeight_pure {inner outer : Ctx} {weight : inner ⊢ ℝ≥0}
    (expression : Weight weight) (closing : Closing inner outer) :
    Pure (emitWeight expression closing) := by
  induction expression with
  | literal given => rfl
  | parameter bound => exact closing.lookup_pure bound rfl
  | ite condition high low highPure lowPure =>
      exact Bool.and_eq_true_iff.mpr ⟨emitBoolean_pure condition closing,
        Bool.and_eq_true_iff.mpr ⟨highPure, lowPure⟩⟩

theorem emitWeight_eval {inner outer : Ctx} {weight : inner ⊢ ℝ≥0}
    (expression : Weight weight) (closing : Closing inner outer)
    (pure : Pure (emitWeight expression closing)) (input : Env base outer) :
    (emitWeight expression closing).eval base pure input =
      expression.value (closing.env input) := by
  induction expression with
  | literal given => rfl
  | parameter bound => exact closing.lookup_eval bound rfl input
  | ite condition high low highEq lowEq =>
      refine (eval_ite (emitBoolean condition closing) (emitWeight high closing)
        (emitWeight low closing) pure input).trans ?_
      rw [emitBoolean_eval, highEq, lowEq]
      rfl

/-- The mass a flip at this threshold gives `true`. -/
def trueMass {outer : Ctx} (threshold : outer ⊢ 𝕀) : outer ⊢ ℝ≥0 :=
  ch% toNNReal threshold

/-- The mass a flip at this threshold gives `false`. -/
def falseMass {outer : Ctx} (threshold : outer ⊢ 𝕀) : outer ⊢ ℝ≥0 :=
  ch% toNNReal (1 - threshold)

theorem trueMass_eval {outer : Ctx} (threshold : outer ⊢ 𝕀) (thresholdPure : Pure threshold)
    (pure : Pure (trueMass threshold)) (input : Env base outer) :
    ENNReal.finite ((trueMass threshold).eval base pure input) =
      thresholdLaw (threshold.eval base thresholdPure input) (Set.singleton true) :=
  (uniform01_threshold_true _).symm

theorem falseMass_eval {outer : Ctx} (threshold : outer ⊢ 𝕀) (thresholdPure : Pure threshold)
    (pure : Pure (falseMass threshold)) (input : Env base outer) :
    ENNReal.finite ((falseMass threshold).eval base pure input) =
      thresholdLaw (threshold.eval base thresholdPure input) (Set.singleton false) := by
  let point : UnitInterval := threshold.eval base thresholdPure input
  change ENNReal.ofReal (Problib.Real.Construction.Dedekind.sub
    (Problib.Real.Construction.Dedekind.selection.ofRat 1) point.val) = thresholdLaw point _
  rw [Problib.Real.Construction.Dedekind.ofRat_one]
  apply ENNReal.add_right_cancel_of_finite
    (factor := thresholdLaw point (Set.singleton true))
    ((uniform01_threshold_true point).symm ▸ ENNReal.ofReal_finite point.val)
  rw [thresholdLaw_normalized]
  change ENNReal.add _ (uniform01.map (unitThreshold point) (unitThreshold_measurable point)
    (Set.singleton true)) = _
  rw [uniform01_threshold_true,
    ← ENNReal.ofReal_add (Problib.Real.Construction.Dedekind.sub_nonnegative point.property.2)
      point.property.1,
    Problib.Real.Construction.Dedekind.sub_add_cancel, ENNReal.ofReal_one]

/-- The fragment's integral of a payoff, as an outer value. Each flip is a
two-term sum, each score a product, and each branch a conditional. -/
def integralCode {inner outer : Ctx} {grade : Grade} {source : Code inner grade (ty% 𝔹)} :
    Fragment source → Closing inner outer → (Bool → (outer ⊢ ℝ≥0)) → (outer ⊢ ℝ≥0)
  | .ret value, closing, payoff =>
      .ite (emitBoolean value closing) (payoff true) (payoff false)
  | .flip threshold, closing, payoff =>
      .nnrealAdd (.nnrealMul (falseMass (emitThreshold threshold closing)) (payoff false))
        (.nnrealMul (trueMass (emitThreshold threshold closing)) (payoff true))
  | .bind first body, closing, payoff =>
      integralCode first closing fun value => integralCode body (closing.bool value) payoff
  | .score weight body, closing, payoff =>
      .nnrealMul (emitWeight weight closing) (integralCode body closing.unit payoff)
  | .branch condition left right, closing, payoff =>
      .ite (emitBoolean condition closing) (integralCode left closing.unit payoff)
        (integralCode right closing.unit payoff)
  | .lift body, closing, payoff => integralCode body closing payoff

theorem integralCode_pure {inner outer : Ctx} {grade : Grade} {source : Code inner grade (ty% 𝔹)}
    (fragment : Fragment source) (closing : Closing inner outer) (payoff : Bool → (outer ⊢ ℝ≥0))
    (payoffPure : ∀ value, Pure (payoff value)) : Pure (integralCode fragment closing payoff) := by
  induction fragment generalizing outer with
  | ret value =>
      exact Bool.and_eq_true_iff.mpr ⟨emitBoolean_pure value closing,
        Bool.and_eq_true_iff.mpr ⟨payoffPure true, payoffPure false⟩⟩
  | flip threshold =>
      have point := emitThreshold_pure threshold closing
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, point⟩, payoffPure false⟩,
          Bool.and_eq_true_iff.mpr ⟨point, payoffPure true⟩⟩
  | bind first body firstPure bodyPure =>
      exact firstPure closing _ fun value => bodyPure (closing.bool value) payoff payoffPure
  | score weight body bodyPure =>
      exact Bool.and_eq_true_iff.mpr ⟨emitWeight_pure weight closing,
        bodyPure closing.unit payoff payoffPure⟩
  | branch condition left right leftPure rightPure =>
      exact Bool.and_eq_true_iff.mpr ⟨emitBoolean_pure condition closing,
        Bool.and_eq_true_iff.mpr ⟨leftPure closing.unit payoff payoffPure,
          rightPure closing.unit payoff payoffPure⟩⟩
  | lift body bodyPure => exact bodyPure closing payoff payoffPure

/-- The emitted value computes the fragment's integral at every outer
environment. -/
theorem integralCode_eval {inner outer : Ctx} {grade : Grade}
    {source : Code inner grade (ty% 𝔹)} (fragment : Fragment source)
    (closing : Closing inner outer) (payoff : Bool → (outer ⊢ ℝ≥0))
    (payoffPure : ∀ value, Pure (payoff value)) (pure : Pure (integralCode fragment closing payoff))
    (input : Env base outer) :
    ENNReal.finite ((integralCode fragment closing payoff).eval base pure input) =
      fragment.integral (closing.env input)
        (fun value => ENNReal.finite ((payoff value).eval base (payoffPure value) input)) := by
  induction fragment generalizing outer with
  | ret value =>
      simp only [integralCode] at pure ⊢
      rw [eval_ite, emitBoolean_eval]
      simp only [Fragment.integral]
      cases value.eval (Valuation.of (closing.env input)) <;> rfl
  | flip threshold =>
      simp only [Fragment.integral]
      rw [← emitThreshold_eval threshold closing (emitThreshold_pure threshold closing) input,
        ← falseMass_eval _ (emitThreshold_pure threshold closing)
          (Pure.left (Pure.left (integralCode_pure (.flip threshold) closing payoff payoffPure))),
        ← trueMass_eval _ (emitThreshold_pure threshold closing)
          (Pure.left (Pure.right (integralCode_pure (.flip threshold) closing payoff payoffPure))),
        ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
      rfl
  | bind first body firstEq bodyEq =>
      simp only [integralCode] at pure ⊢
      simp only [Fragment.integral]
      rw [firstEq closing _ (fun value => integralCode_pure body (closing.bool value) payoff
        payoffPure)]
      congr 1
      funext value
      exact bodyEq (closing.bool value) payoff payoffPure _ input
  | score weight body bodyEq =>
      have bodyLaw := bodyEq closing.unit payoff payoffPure
        (integralCode_pure body closing.unit payoff payoffPure) input
      simp only [Fragment.integral]
      change _ = ENNReal.mul _ (body.integral (closing.unit.env input) _)
      rw [← emitWeight_eval weight closing (emitWeight_pure weight closing) input, ← bodyLaw,
        ENNReal.finite_mul_finite]
      rfl
  | branch condition left right leftEq rightEq =>
      simp only [integralCode] at pure ⊢
      rw [eval_ite, emitBoolean_eval]
      simp only [Fragment.integral]
      cases condition.eval (Valuation.of (closing.env input))
      · exact rightEq closing.unit payoff payoffPure _ input
      · exact leftEq closing.unit payoff payoffPure _ input
  | lift body bodyEq => exact bodyEq closing payoff payoffPure pure input


private theorem literal_one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
  congrArg ENNReal.finite Problib.Real.NNReal.ofRat_one

private theorem literal_zero : ENNReal.finite (base.nnrealLiteral 0) = ENNReal.zero :=
  congrArg ENNReal.finite Problib.Real.NNReal.ofRat_zero

/-- The block's mass: the fragment's integral of the constant one. -/
def massValue {grade : Grade} {block : Code context grade (ty% 𝔹)} (fragment : Fragment block) :
    context ⊢ ℝ≥0 :=
  integralCode fragment (.root context) fun _ => .nnrat 1

/-- The block's mass on `true`: the fragment's integral of the indicator. -/
def trueValue {grade : Grade} {block : Code context grade (ty% 𝔹)} (fragment : Fragment block) :
    context ⊢ ℝ≥0 :=
  integralCode fragment (.root context) fun value => .nnrat (cond value 1 0)

theorem massValue_eval {grade : Grade} {block : Code context grade (ty% 𝔹)}
    (fragment : Fragment block) (interpretation : Interpretation environment .bool block)
    (pure : Pure (massValue fragment)) (input : Env base context) :
    ENNReal.finite ((massValue fragment).eval base pure input) = ⟦interpretation⟧ input Set.univ := by
  refine (integralCode_eval fragment (.root context) (fun _ => .nnrat 1) (fun _ => rfl) pure
    input).trans ?_
  change fragment.integral input (fun _ => ENNReal.finite (base.nnrealLiteral 1)) = _
  rw [literal_one, ← fragment.lintegral_eq interpretation.derivation]
  exact (lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)

theorem trueValue_eval {grade : Grade} {block : Code context grade (ty% 𝔹)}
    (fragment : Fragment block) (interpretation : Interpretation environment .bool block)
    (pure : Pure (trueValue fragment)) (input : Env base context) :
    ENNReal.finite ((trueValue fragment).eval base pure input) =
      ⟦interpretation⟧ input (Set.singleton true) := by
  refine (integralCode_eval fragment (.root context) (fun value => .nnrat (cond value 1 0))
    (fun _ => rfl) pure input).trans ?_
  change fragment.integral input
    (fun value => ENNReal.finite (base.nnrealLiteral (cond value 1 0))) = _
  rw [← fragment.lintegral_eq interpretation.derivation]
  change @lintegral Bool (Space.discrete Bool) _ _ = _
  rw [lintegral_bool]
  change ENNReal.add (ENNReal.mul _ (ENNReal.finite (base.nnrealLiteral 0)))
    (ENNReal.mul _ (ENNReal.finite (base.nnrealLiteral 1))) = _
  rw [literal_zero, literal_one, ENNReal.mul_zero, ENNReal.mul_one, ENNReal.zero_add]

/-- A pure value whose embedding is a measurable kernel reading is measurable. -/
private theorem measurable_of_kernel {grade : Grade} {block : Code context grade (ty% 𝔹)}
    (value : context ⊢ ℝ≥0) (pure : Pure value)
    (interpretation : Interpretation environment .bool block) (set : Set Bool)
    (law : ∀ input, ENNReal.finite (value.eval base pure input) = ⟦interpretation⟧ input set) :
    ValueMeasurable environment .nnreal value pure := by
  apply weight_measurable_of_finite
  rw [show (fun input => ENNReal.finite (value.eval base pure input)) =
      fun input => ⟦interpretation⟧ input set from funext law]
  exact interpretation.meaning.kernel.measurable True.intro

/-- The mass as delivered Church value, with its evidence. -/
def massChurch {grade : Grade} {block : Code context grade (ty% 𝔹)} (fragment : Fragment block)
    (interpreted : Nonempty (Interpretation environment .bool block)) :
    ChurchValue environment .nnreal where
  value := massValue fragment
  evidence :=
    have pure := integralCode_pure fragment _ _ fun _ => rfl
    ⟨pure, interpreted.elim fun interpretation =>
      measurable_of_kernel _ pure interpretation Set.univ
        (massValue_eval fragment interpretation pure)⟩

/-- The mass on `true` as delivered Church value, with its evidence. -/
def trueChurch {grade : Grade} {block : Code context grade (ty% 𝔹)} (fragment : Fragment block)
    (interpreted : Nonempty (Interpretation environment .bool block)) :
    ChurchValue environment .nnreal where
  value := trueValue fragment
  evidence :=
    have pure := integralCode_pure fragment _ _ fun _ => rfl
    ⟨pure, interpreted.elim fun interpretation =>
      measurable_of_kernel _ pure interpretation (Set.singleton true)
        (trueValue_eval fragment interpretation pure)⟩

/-- The `block.mass` premise for a fragment: its mass as a Church finite sum
in the block's context. The fragment defaults to the block's recognition, which
closes by computation on concrete code, so the goal alone determines it. -/
def fragmentMass {grade : Grade} {block : Code context grade (ty% 𝔹)}
    (fragment : Fragment block := by exact (RePPL.Ag.Reflection.Discrete.Fragment.recognize _).get rfl)
    (interpreted : Nonempty (Interpretation environment .bool block) := by
      exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable _ _ _⟩) :
    Encoded.ChurchIntegralAnswer parameters environment .bool grade block
      (fun _ => ENNReal.one) encoding where
  exhibit := massChurch fragment interpreted
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    obtain ⟨law, denotes, viewed⟩ := lawFamilyDenotation parameters environment .bool
      encoding.encode encoding.measurable interpretation
    refine ⟨law,
      fun parameter => lintegral (⟦interpretation⟧ (encoding.encode parameter))
        (fun _ => ENNReal.one),
      denotes, fun parameter => by rw [viewed]; rfl, fun parameter => ?_⟩
    refine (massValue_eval fragment interpretation _ (encoding.encode parameter)).trans ?_
    exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm

/-- Draw `true` when a Uniform draw falls below the ratio of the `true` mass
to the whole mass. The ratio is zero at zero mass, so the draw is `false`
there, where the template's weight is zero. -/
def drawCode (weight mass : context ⊢ ℝ≥0) : context ⊢ Prob 𝔹 := ch% do
  let draw ← uniform
  return draw < weight / mass

private theorem drawReturn_pure (weight mass : ChurchValue environment .nnreal) :
    Pure (context := .unitInterval :: context) (.realLt (.intervalToReal (.var .head))
      (.realDiv (.nnrealToReal (weight.value.rename (Renaming.weaken .unitInterval)))
        (.nnrealToReal (mass.value.rename (Renaming.weaken .unitInterval))))) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
    ⟨(weight.value.admitted_rename _).trans weight.evidence.pure,
      (mass.value.admitted_rename _).trans mass.evidence.pure⟩⟩

private theorem drawReturn_measurable (weight mass : ChurchValue environment .nnreal) :
    ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .bool
      (.realLt (.intervalToReal (.var .head))
        (.realDiv (.nnrealToReal (weight.value.rename (Renaming.weaken .unitInterval)))
          (.nnrealToReal (mass.value.rename (Renaming.weaken .unitInterval)))))
      (drawReturn_pure weight mass) :=
  ValueMeasurable.realLt
    (ValueMeasurable.intervalToReal
      (ValueMeasurable.var (FirstOrderContext.cons .unitInterval environment) .head))
    (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.rename weight.evidence.measurable
        (FirstOrderContext.cons .unitInterval environment) (Renaming.weaken .unitInterval)))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.rename mass.evidence.measurable
        (FirstOrderContext.cons .unitInterval environment) (Renaming.weaken .unitInterval))))

noncomputable def drawInterpretation (weight mass : ChurchValue environment .nnreal) :
    Interpretation environment .bool (drawCode weight.value mass.value) :=
  (Interpretation.uniform environment).bind (Interpretation.ret _ (drawReturn_measurable weight mass))

theorem drawCode_runnable (weight mass : ChurchValue environment .nnreal) :
    Runnable (drawCode weight.value mass.value) :=
  Runnable.bind _ _ (Runnable.uniform context) (Runnable.ret _ (drawReturn_pure weight mass))

/-- A value moved beneath one binder reads the environment below it. -/
private theorem weaken_eval {ty : Ty} (value : ChurchValue environment .nnreal)
    (pure : Pure (value.value.rename (Renaming.weaken ty))) (sampled : ty.denote base)
    (input : Env base context) :
    (value.value.rename (Renaming.weaken ty)).eval base pure (sampled, input) = value.eval input := by
  rw [Phrase.eval_rename]
  change value.value.eval base _ (Renaming.eval base (Renaming.weaken ty) (sampled, input)) = _
  rw [Renaming.eval_weaken]
  rfl

/-- The draw selects `true` with the ratio of the two masses, at every
context where that ratio is at most one. -/
theorem drawInterpretation_true (weight mass : ChurchValue environment .nnreal)
    (input : Env base context)
    (atMostOne : Problib.Real.NNReal.le
      (Problib.Real.NNReal.div (weight.eval input) (mass.eval input)) Problib.Real.NNReal.one) :
    ⟦drawInterpretation weight mass⟧ input (Set.singleton true) =
      ENNReal.finite (Problib.Real.NNReal.div (weight.eval input) (mass.eval input)) := by
  let ratio := Problib.Real.NNReal.div (weight.eval input) (mass.eval input)
  change ((Interpretation.uniform environment).bind
    (Interpretation.ret _ (drawReturn_measurable weight mass))).meaning.kernel input _ = _
  rw [Interpretation.bind_ret_apply]
  refine (Measure.map_apply _ _ _ (Space.discrete_measurable _)).trans ?_
  have same : Set.preimage (fun sampled : UnitInterval =>
      Phrase.eval base _ (drawReturn_pure weight mass) (sampled, input)) (Set.singleton true) =
        fun sampled : UnitInterval =>
          Problib.Real.Construction.Dedekind.lt sampled.val (Problib.Real.NNReal.toReal ratio) := by
    apply Set.ext
    intro sampled
    change base.realLt sampled.val (base.realDiv
      (base.nnrealToReal ((weight.value.rename (Renaming.weaken .unitInterval)).eval base
        ((weight.value.admitted_rename _).trans weight.evidence.pure) (sampled, input)))
      (base.nnrealToReal ((mass.value.rename (Renaming.weaken .unitInterval)).eval base
        ((mass.value.admitted_rename _).trans mass.evidence.pure) (sampled, input)))) = true ↔ _
    rw [weaken_eval, weaken_eval]
    simp [base, boolIndicator]
    rfl
  refine (congrArg (fun set => uniform01 set) same).trans ?_
  exact (uniform01_real_initial _ atMostOne).trans (ENNReal.ofReal_toReal_finite ratio)

private theorem inverse_mul (weight mass : Problib.Real.NNReal) :
    Problib.Real.NNReal.mul (Problib.Real.NNReal.div Problib.Real.NNReal.one mass) weight =
      Problib.Real.NNReal.div weight mass := by
  apply Problib.Real.NNReal.ext
  rw [Problib.Real.NNReal.toReal_mul, Problib.Real.NNReal.toReal_div,
    Problib.Real.NNReal.toReal_div, Problib.Real.NNReal.toReal_one,
    Problib.Real.Construction.Dedekind.div_eq_mul_inverse,
    Problib.Real.Construction.Dedekind.div_eq_mul_inverse,
    Problib.Real.Construction.Dedekind.one_mul,
    Problib.Real.Construction.Dedekind.mul_comm]

/-- The `block.sampler` premise for a fragment: a Uniform threshold at the
ratio of the `true` mass to the normalizer the template binds. The `true` mass
is computed in the block's context, and the normalizer is the head variable.
The fragment defaults to the block's recognition. -/
def fragmentSampler {grade : Grade} {block : Code context grade (ty% 𝔹)}
    (fragment : Fragment block := by exact (RePPL.Ag.Reflection.Discrete.Fragment.recognize _).get rfl)
    (interpreted : Nonempty (Interpretation environment .bool block) := by
      exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable _ _ _⟩) :
    Answer (churchLawSubject (.nnreal :: context) grade (ty% 𝔹))
      ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) .bool .prob
          (Encoding.extend .nnreal (inner := encoding)))).pullback
        (familyView (Space.product parameters FirstOrder.nnreal.space)
          (FirstOrderContext.cons .nnreal environment) .bool
          (Encoding.extend .nnreal (inner := encoding)).encode
          (Encoding.extend .nnreal (inner := encoding)).measurable))
      (block.weaken .nnreal) where
  exhibit := drawCode ((trueChurch fragment interpreted).value.rename (Renaming.weaken .nnreal))
    (.var .head)
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    let outer := FirstOrderContext.cons .nnreal environment
    let onTrueValue := trueChurch fragment ⟨interpretation⟩
    let weight : ChurchValue outer .nnreal :=
      ⟨onTrueValue.value.rename (Renaming.weaken .nnreal),
        ⟨(onTrueValue.value.admitted_rename _).trans onTrueValue.evidence.pure,
          ValueMeasurable.rename onTrueValue.evidence.measurable outer (Renaming.weaken .nnreal)⟩⟩
    let normalizer : ChurchValue outer .nnreal := ⟨.var .head, ⟨rfl, ValueMeasurable.var outer .head⟩⟩
    let weakened := interpretation.rename outer (Renaming.weaken .nnreal)
    refine law_holds_of weakened ⟨⟦drawInterpretation weight normalizer⟧.precomp
        (Encoding.extend .nnreal (inner := encoding)).encode
        (Encoding.extend .nnreal (inner := encoding)).measurable,
      fun point totalLaw defined => ?_, drawInterpretation weight normalizer, rfl⟩
    obtain ⟨parameter, mass⟩ := point
    let input := encoding.encode parameter
    have reads : ⟦weakened⟧ (mass, input) = ⟦interpretation⟧ input := by
      change ⟦interpretation⟧ (Renaming.eval base (Renaming.weaken .nnreal) (mass, input)) = _
      rw [Renaming.eval_weaken]
    have total : ⟦interpretation⟧ input Set.univ = ENNReal.finite mass := reads ▸ totalLaw
    have weightEval : weight.eval (mass, input) = onTrueValue.eval input :=
      weaken_eval (ty := .nnreal) onTrueValue _ mass input
    have onTrue : ⟦interpretation⟧ input (Set.singleton true) =
        ENNReal.finite (weight.eval (mass, input)) :=
      weightEval ▸ (trueValue_eval fragment interpretation _ input).symm
    have nonzero : mass ≠ NNReal.zero := fun zero =>
      (reads ▸ defined).nonzero (total.trans (congrArg ENNReal.finite zero))
    have below : ENNReal.le (ENNReal.finite (weight.eval (mass, input))) (ENNReal.finite mass) := by
      rw [← onTrue, ← total]
      exact (⟦interpretation⟧ input).mono (Set.subset_univ (Set.singleton true))
    have atMostOne : NNReal.le (NNReal.div (weight.eval (mass, input)) mass) NNReal.one := by
      apply NNReal.le_of_mul_le_mul_right ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero)
      rw [NNReal.div_mul_cancel _ nonzero, NNReal.one_mul]
      exact below
    change ⟦drawInterpretation weight normalizer⟧ (mass, input) =
      Measure.normalize (⟦weakened⟧ (mass, input)) defined
    rw [Measure.normalize_congr reads defined (reads ▸ defined)]
    symm
    apply Measure.IsProbability.bool_ext (Measure.normalize_isProbability _ _)
      ((drawInterpretation weight normalizer).probability (mass, input))
    have normalized := Measure.normalize_eq_of_total_eq (⟦interpretation⟧ input) (reads ▸ defined)
      total
    calc Measure.normalize (⟦interpretation⟧ input) (reads ▸ defined) (Set.singleton true)
        = Measure.smul (ENNReal.finite (NNReal.div NNReal.one mass)) (⟦interpretation⟧ input)
            (Set.singleton true) := by
          rw [normalized]
      _ = ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mass))
            (ENNReal.finite (weight.eval (mass, input))) :=
          (Measure.smul_apply_measurable _ _ (Space.discrete_measurable _)).trans
            (congrArg (ENNReal.mul _) onTrue)
      _ = ENNReal.finite (NNReal.div (weight.eval (mass, input)) mass) := by
          rw [ENNReal.finite_mul_finite, inverse_mul]
      _ = ⟦drawInterpretation weight normalizer⟧ (mass, input) (Set.singleton true) :=
          (drawInterpretation_true weight normalizer (mass, input) atMostOne).symm

/-- The code `fragmentBlock` delivers, as a computable function of the
fragment: bind the mass once, then draw against it. -/
def fragmentCode {grade : Grade} {block : Code context grade (ty% 𝔹)} (fragment : Fragment block) :
    context ⊢ Prob (𝔹 × ℝ≥0) :=
  blockCode (massValue fragment)
    (drawCode ((trueValue fragment).rename (Renaming.weaken .nnreal)) (.var .head))

/-- The exact-block template applied to a recognized fragment. Recognition
and the fragment's interpretation are its two obligations, and both close by
computation on concrete code. -/
def fragmentBlock {grade : Grade} (block : Code context grade (ty% 𝔹))
    (recognized : (Fragment.recognize block).isSome = true := by rfl)
    (interpreted : Nonempty (Interpretation environment .bool block) := by
      exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable _ _ _⟩) :
    Answer (churchLawSubject context grade (ty% 𝔹))
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product .bool .nnreal) .prob encoding)).pullback
        (familyView parameters environment .bool
          encoding.encode encoding.measurable)) block :=
  let fragment := (Fragment.recognize block).get recognized
  exactBlock block interpreted (fragmentMass fragment interpreted)
    (fragmentSampler (parameters := parameters) (encoding := encoding)
      fragment interpreted)

/-! ### Composition under an outer weighted bind

`weightedBind_properlyWeighted` (`ProperlyWeighted/Compose.lean`) proves the law
of the composed program from its children's laws. The answer below lifts it to
the request level, so an exact block answered in the continuation's context
composes with any properly weighted answer for the first step. -/

/-- Properly weighted answers for a first step and for its continuation, in the
continuation's context, answer the bind. The exhibit is `weightedBind` of the
two exhibits, and the contract is `weightedBind_properlyWeighted`. -/
def weightedBindAnswer {firstGrade nextGrade : Grade} {current result : Ty}
    {currentType : FirstOrder current} {resultType : FirstOrder result}
    {first : Code context firstGrade current} {continuation : Code (current :: context) nextGrade result}
    (firstAnswer : Answer (churchLawSubject context firstGrade current)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product currentType .nnreal) .prob encoding)).pullback
        (familyView parameters environment currentType
          encoding.encode encoding.measurable)) first)
    (nextAnswer : Answer (churchLawSubject (current :: context) nextGrade result)
      ((weightedSamplerRequest
        (Encoded.churchFamily (Space.product parameters currentType.space) (FirstOrderContext.cons currentType environment)
          (.product resultType .nnreal) .prob (Encoding.extend currentType (inner := encoding)))).pullback
        (familyView (Space.product parameters currentType.space) (FirstOrderContext.cons currentType environment) resultType
          (Encoding.extend currentType (inner := encoding)).encode (Encoding.extend currentType (inner := encoding)).measurable)) continuation) :
    Answer (churchLawSubject context (Grade.join firstGrade nextGrade) result)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product resultType .nnreal) .prob encoding)).pullback
        (familyView parameters environment resultType
          encoding.encode encoding.measurable)) (Code.bind first continuation) where
  exhibit := weightedBind firstAnswer.exhibit nextAnswer.exhibit
  ledger := firstAnswer.ledger.append nextAnswer.ledger
  holds := by
    obtain ⟨sourceMeaning, firstWeighted, firstSatisfies, firstMeaning, firstLaw⟩ :=
      law_view firstAnswer
    obtain ⟨continuationMeaning, nextWeighted, nextSatisfies, nextMeaning, nextLaw⟩ :=
      law_view nextAnswer
    subst firstLaw nextLaw
    refine law_view_of (sourceMeaning.bind continuationMeaning)
      ⟨⟦weightedBindInterpretation environment currentType resultType firstMeaning
        nextMeaning⟧.precomp encoding.encode encoding.measurable,
        fun parameter => ?_,
        weightedBindInterpretation environment currentType resultType firstMeaning nextMeaning,
        rfl⟩
    exact (HigherOrder.FirstOrderInterpretation.kernel_bind sourceMeaning continuationMeaning
      (encoding.encode parameter)).symm ▸
      weightedBind_properlyWeighted_at environment currentType resultType firstMeaning nextMeaning
        (encoding.encode parameter) (sourceMeaning.kernel (encoding.encode parameter))
        (continuationMeaning.kernel.precomp (fun value => (value, encoding.encode parameter))
          (Space.pair_measurable (MeasurableMap.identity currentType.space)
            (MeasurableMap.constant currentType.space environment.space
              (encoding.encode parameter))))
        (firstSatisfies parameter) (fun value => nextSatisfies (parameter, value))

/-- `weightedBindAnswer` for a first step that is a probability program, stated
so that `cut_with weightedBind` matches a named model. A goal states its
program's grade as the program declares it, so a conclusion at
`Grade.join firstGrade nextGrade` does not match before the program is read.
After a probability program, the bind's grade is the continuation's, and the
goal names it. The holes are `initial`, for the first step, and `next`, for the
continuation at every value of the first step. The goal does not state the
first step's carrier evidence, so its default computes it. -/
@[macro_inline, trust_claim] def weightedBind {nextGrade : Grade} {current result : Ty}
    {resultType : FirstOrder result}
    {first : Code context .prob current} {continuation : Code (current :: context) nextGrade result}
    (currentType : FirstOrder current := by first_order)
    (initial : Answer (churchLawSubject context .prob current)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product currentType .nnreal) .prob encoding)).pullback
        (familyView parameters environment currentType
          encoding.encode encoding.measurable)) first)
    (next : Answer (churchLawSubject (current :: context) nextGrade result)
      ((weightedSamplerRequest
        (Encoded.churchFamily (Space.product parameters currentType.space) (FirstOrderContext.cons currentType environment)
          (.product resultType .nnreal) .prob (Encoding.extend currentType (inner := encoding)))).pullback
        (familyView (Space.product parameters currentType.space) (FirstOrderContext.cons currentType environment) resultType
          (Encoding.extend currentType (inner := encoding)).encode (Encoding.extend currentType (inner := encoding)).measurable)) continuation) :
    Answer (churchLawSubject context nextGrade result)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product resultType .nnreal) .prob encoding)).pullback
        (familyView parameters environment resultType
          encoding.encode encoding.measurable)) (Code.bind first continuation) :=
  weightedBindAnswer initial next

/-- A properly weighted answer for a step, followed by a pure map of its value
in the step's context, answers the mapped bind. The exhibit is `weightedMap`,
the contract `weightedMap_properlyWeighted`, and the map's measurability closes
by computation when the map is buildable. A chain of blocks returns only its
last draw; this is how it returns a record of every draw. -/
noncomputable def weightedMapAnswer {grade : Grade} {current result : Ty}
    {currentType : FirstOrder current} {resultType : FirstOrder result}
    {source : Code context grade current}
    (firstAnswer : Answer (churchLawSubject context grade current)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product currentType .nnreal) .prob encoding)).pullback
        (familyView parameters environment currentType
          encoding.encode encoding.measurable)) source)
    (mapping : (context, current) ⊢ result)
    (buildable : Buildable mapping := by rfl) :
    Answer (churchLawSubject context (Grade.join grade .prob) result)
      ((weightedSamplerRequest
        (Encoded.churchFamily parameters environment
          (.product resultType .nnreal) .prob encoding)).pullback
        (familyView parameters environment resultType
          encoding.encode encoding.measurable)) (Code.bind source (Code.ret mapping)) where
  exhibit := weightedMap firstAnswer.exhibit mapping
  ledger := firstAnswer.ledger
  holds := by
    let delivered : ChurchValue (FirstOrderContext.cons currentType environment) resultType :=
      ⟨mapping, (ValueEvidence.build? _ resultType mapping).reconstruct
        (buildablePremise mapping buildable _ resultType)⟩
    obtain ⟨sourceMeaning, firstWeighted, firstSatisfies, firstMeaning, firstLaw⟩ :=
      law_view firstAnswer
    subst firstLaw
    let mapped : HigherOrder.FirstOrderInterpretation environment resultType
        (Code.bind source (Code.ret mapping)) :=
      sourceMeaning.bind ⟨show HigherOrder.Interpretable mapping from
        HigherOrder.Interpretable.of_pure delivered.evidence.pure⟩
    refine law_view_of mapped
      ⟨⟦weightedMapInterpretation environment currentType resultType firstMeaning
        delivered⟧.precomp encoding.encode encoding.measurable,
        fun parameter => ?_,
        weightedMapInterpretation environment currentType resultType firstMeaning delivered, rfl⟩
    exact (HigherOrder.FirstOrderInterpretation.kernel_bind_ret currentType delivered.evidence.pure
      mapped (encoding.encode parameter)
      (mappingAt_measurable environment currentType resultType delivered
        (encoding.encode parameter))).symm ▸
      weightedMap_properlyWeighted_at environment currentType resultType firstMeaning delivered
        (encoding.encode parameter) (sourceMeaning.kernel (encoding.encode parameter))
        (firstSatisfies parameter)

end RePPL.Ag.Templates
