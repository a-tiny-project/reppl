module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.ADEV.Rules.Integrability
public import RePPL.Inference.ADEV.Built.At
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Distributions.Categorical.Call
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The score-function rule for draws.

A draw whose law moves with the parameter, and that no reparameterization
reaches, still has an unbiased derivative through its score. The generated
program draws once from the law at the curve's origin, holds the draw fixed in
its dual, and returns the coefficient jet `(1, s(x))`, where `s` is the
derivative at zero of the likelihood ratio of the moving law against the fixed
one. The ordinary bind multiplies that jet into the continuation's.

`Sound.drawScore` is the general rule. Its premise reads the source's
objective through the ratio: near zero the source's expectation of the loss is
the fixed law's expectation of the loss times the ratio, the ratio is one at
zero, its derivative at zero is the score the generated code computes, and the
difference quotients of the weighted loss are dominated. The sample derivative
of the weighted loss is then `dL + s·L` by the product rule, and Probability's
interchange theorem makes its mean the derivative of the objective.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Score

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Inference.Derivative.Continuous (Estimates)

variable {side : Side} {context : Ctx}

namespace Generated

/-- A score draw's return: the frozen draw with the coefficient jet of value one
and tangent the draw's score. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Code.Generated.drawScoreReturn {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {frozen : (Dual.Core.dualCtx context, ty) ⊢ Dual.Core.dualTy ty}
    (frozenPure : Pure frozen)
    {score : (Dual.Core.dualCtx context, ty) ⊢ ℝ}
    (scorePure : Pure score) :
    FirstOrderInterpretation
      (FirstOrderContext.cons result (Dual.Core.dual_firstOrderContext environment))
      (Code.entry_firstOrder result) (.ret (.pair frozen (.pair (.rat .all ⟨1, rfl⟩) score))) :=
  FirstOrderInterpretation.ret (ValueMeasurable.both frozenPure (ValueMeasurable.both rfl scorePure))

/-- A score draw samples the fixed law, holds the draw as its dual, and returns
the coefficient jet of value one and tangent the draw's score. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Code.Generated.drawScore {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {sampler : Dual.Core.dualCtx context ⊢ Prob ty}
    (draw : FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment) result sampler)
    (frozen : (Dual.Core.dualCtx context, ty) ⊢ Dual.Core.dualTy ty)
    (frozenPure : Pure frozen)
    (score : (Dual.Core.dualCtx context, ty) ⊢ ℝ)
    (scorePure : Pure score) : Code.Generated environment result where
  program :=
    ch% do
      let drawn ← sampler
      pure (frozen, ((1 : ℝ), score))
  interpretation := FirstOrderInterpretation.bind draw
    (Code.Generated.drawScoreReturn (environment := environment) (result := result) frozenPure
      scorePure)

end Generated

namespace Sound

/-- A score draw is sound wherever its likelihood ratio carries the source's
objective and the weighted loss's difference quotients are dominated. Along a
related curve, the source's expectation of the loss near zero is the fixed
law's expectation of the loss times the ratio; the ratio is one at zero and has
the generated score as its derivative there. The frozen draw is related to the
constant curve, so the loss relation gives each draw's loss jet, and the
product rule gives the weighted loss's sample derivative `dL + s·L`. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.drawScore {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (source : FirstOrderInterpretation environment result code)
    {sampler : Dual.Core.dualCtx context ⊢ Prob ty}
    (draw : FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment) result sampler)
    (frozen : (Dual.Core.dualCtx context, ty) ⊢ Dual.Core.dualTy ty)
    (frozenPure : Pure frozen)
    (score : (Dual.Core.dualCtx context, ty) ⊢ ℝ)
    (scorePure : Pure score)
    (loss : Loss context result side)
    (constant : ∀ (dualInput : Env base (Dual.Core.dualCtx context)) (point : ty.denote base),
      Dual.Relation.Related side ty (fun _ => point)
        (frozen.eval base frozenPure (point, dualInput)))
    (analytic : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      ∃ (ratio : selection.Carrier → ty.denote base → selection.Carrier)
        (family : IntegralFamily (draw.kernel dualInput)),
        (∀ step point,
            family.integrand step point = mul (loss.value (curve step) point) (ratio step point)) ∧
          NearZeroOn side (fun step =>
            HasRealIntegral ((source).kernel (curve step)) (loss.value (curve step))
              (family.value step)) ∧
          (∀ point, ratio zero point = base.rat 1) ∧
          (∀ point,
            HasDerivativeOn side (fun step => ratio step point) zero
              (score.eval base scorePure (point, dualInput)).val) ∧
          HasDominatedDifferenceQuotients family zero side) :
    Sound source (Code.Generated.drawScore draw frozen frozenPure score scorePure)
      loss := by
  intro curve dualInput related inside
  obtain ⟨ratio, family, integrand, reweight, ratioZero, ratioSlope, dominated⟩ :=
    analytic curve dualInput related inside
  have lossRelated : ∀ point,
      loss.value (curve zero) point =
          (loss.dual dualInput (frozen.eval base frozenPure (point, dualInput))).1 ∧
        HasDerivativeOn side (fun step => loss.value (curve step) point) zero
          (loss.dual dualInput
            (frozen.eval base frozenPure (point, dualInput))).2 := fun point =>
              loss.related curve dualInput related inside (fun _ => point) _
                (constant dualInput point)
  have outcomeMeasurable : MeasurableMap result.space
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder))
      (fun point =>
        (frozen.eval base frozenPure (point, dualInput),
          (⟨base.rat 1, base.in_all _⟩,
            score.eval base scorePure (point, dualInput)))) := by
    intro set measurable
    have composed := MeasurableMap.comp
      (Evidence.valueMeasurable
        (FirstOrderContext.cons result (Dual.Core.dual_firstOrderContext environment))
        (Code.entry_firstOrder result) (.pair frozen (.pair (.rat .all ⟨1, rfl⟩) score))
        (ValueMeasurable.both frozenPure (ValueMeasurable.both rfl scorePure)))
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space (Dual.Core.dual_firstOrderContext environment).space
          dualInput))
      measurable
    simp only [phrase_eval] at composed
    exact composed
  have differentiable : HasPointwiseDerivative family zero
      (fun point =>
        loss.tangentReadout dualInput
          (frozen.eval base frozenPure (point, dualInput),
            (⟨base.rat 1, base.in_all _⟩, score.eval base scorePure (point, dualInput))))
      side := by
    intro point
    have product := hasDerivativeOn_mul (lossRelated point).2 (ratioSlope point)
    have lossAtZero : loss.value (curve zero) point =
        (loss.dual dualInput (frozen.eval base frozenPure (point, dualInput))).1 :=
      (lossRelated point).1
    rw [ratioZero point, lossAtZero] at product
    have same : (fun step => family.integrand step point) =
        fun step => mul (loss.value (curve step) point) (ratio step point) := funext fun step =>
      integrand step point
    rw [same]
    exact product
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated dominated differentiable
    (MeasurableMap.comp (loss.tangentReadout_measurable dualInput) outcomeMeasurable)
  refine ⟨family.value, slope, reweight, jet.derivative, ?_⟩
  dsimp only [Code.Generated.drawScore]
  erw [bind_return_apply result (.pair frozen (.pair (.rat .all ⟨1, rfl⟩) score))
    (ValueMeasurable.both frozenPure (ValueMeasurable.both rfl scorePure)), Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput)]
  simp only [phrase_eval]
  refine ⟨estimates.primalMean.congr fun point => ?_, estimates.tangentMean⟩
  show family.integrand zero point =
    mul (loss.dual dualInput (frozen.eval base frozenPure (point, dualInput))).1
      (base.rat 1)
  rw [integrand, ratioZero point]
  exact congrArg (fun value => mul value (base.rat 1)) (lossRelated point).1

end Sound

/-! ### The categorical score

`Categorical.code count weights` is the one draw whose law moves with the parameter.
The generated program draws a lane from the weights at the curve's origin,
read back from the primals of their duals, and scores the drawn lane `i` with
`dw_i / w_i - dZ / Z`, the derivative at zero of the log of its share
`w_i / Z`. The ratio of the moving law against the fixed one is the ratio of
shares on a lane positive at the origin. A lane that is zero at the origin is
zero near it, so the fixed law never draws it and the moving law never reaches
it, and its ratio is the line through one with the generated score as slope.
The lanes are finite, so the weighted loss's difference quotients are bounded
lane by lane, and the bound needs no premise beyond each lane's derivative.
-/

section Categorical

variable {count : Nat} [NeZero count] {environment : FirstOrderContext context}

/-- The dual weights beneath one lane binder. -/
abbrev laneDuals (weights : context ⊢ ℝ≥0^[count]) :
    Val (.index [count] :: Dual.Core.dualCtx context) (Dual.Core.dualTy (ty% ℝ≥0^[count])) :=
  (Dual.Core.dualValue weights).weaken _

/-- The weights the generated draw samples: the primals of the dual weights,
read back as nonnegative reals. -/
def scoreWeights (weights : context ⊢ ℝ≥0^[count]) : Dual.Core.dualCtx context ⊢ ℝ≥0^[count] :=
  ch% tabulate fun lane => ((laneDuals weights)[lane]).1

/-- A dual's relative tangent: its tangent over its primal where the primal
classifies as nonzero. A zero primal reads an explicit zero, where the score
rule makes no claim: a lane of zero weight carries no draw mass when the total
is positive (condition (6) at the draw), and the rule asks a positive total. -/
def relativeTangent {current : Ctx} {domain : Domain} (jet : current ⊢ Dual.Core.JetAt domain) :
    current ⊢ ℝ :=
  ch% match toNonzero? (Dual.Core.widenValue (Domain.le_all domain) (ch% jet.1)) with
    | inl zero => (0 : ℝ)
    | inr primal => (jet.weaken (.real .nonzero)).2 / primal

/-- The relative tangent is the quotient, the explicit zero at a zero primal
included. -/
theorem relativeTangent_eval {current : Ctx} {domain : Domain}
    (jet : current ⊢ Dual.Core.JetAt domain) (jetPure : Pure jet)
    (pure : Pure (relativeTangent jet)) (input : Env base current) :
    ((relativeTangent jet).eval base pure input).val =
      div (jet.eval base jetPure input).2.val (jet.eval base jetPure input).1.val := by
  have equation := Val.eval_sumCases base
    (.classify .nonzero (Dual.Core.widenValue (Domain.le_all domain) (.projectFirst jet)))
    (.rat .all ⟨0, rfl⟩) (.div rfl (.projectSecond (jet.weaken (.real .nonzero))) (.var .head)) pure
    input
  refine (congrArg Subtype.val equation).trans ?_
  simp only [phrase_eval, UnaryOp.eval, Dual.Core.widenValue_eval_val]
  show (Sum.elim _ _ (base.classify .nonzero (jet.eval base jetPure input).1.val) : base.Refined
      .all).val = _
  by_cases vanishes : (jet.eval base jetPure input).1.val = zero
  · rw [show base.classify .nonzero (jet.eval base jetPure input).1.val = .inl ()
        from classify_of_not_holds (holds := (· ≠ zero)) (fun nonzero => nonzero vanishes),
      vanishes, div_zero]
    exact ofRat_zero
  · rw [show base.classify .nonzero (jet.eval base jetPure input).1.val = .inr ⟨_, vanishes⟩
        from classify_of_holds (holds := (· ≠ zero)) vanishes]
    show div ((jet.weaken (.real .nonzero)).eval base _ (_, input)).2.val _ = _
    rw [weaken_eval jet jetPure]
    rfl

/-- The score of the drawn lane: its relative tangent less the total's. -/
def laneScore (weights : context ⊢ ℝ≥0^[count]) :
    Val (.index [count] :: Dual.Core.dualCtx context) (.real .all) :=
  ch% lane ⊢ relativeTangent ((laneDuals weights)[lane]) -
    relativeTangent ((Dual.Core.dualValue (ch% sum weights)).weaken _)

/-- The dual context with a drawn lane bound. -/
abbrev laneContext (environment : FirstOrderContext context) :
    FirstOrderContext (.index [count] :: Dual.Core.dualCtx context) :=
  FirstOrderContext.cons (.index [count]) (Dual.Core.dual_firstOrderContext environment)

omit [NeZero count] in
/-- The dual weights beneath a lane binder are pure. -/
theorem laneDuals_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure (laneDuals weights) :=
  ((Dual.Core.dualValue weights).admitted_rename _).trans (Dual.Core.dualValue_pure pure)

omit [NeZero count] in
/-- The sampled weights are pure. -/
theorem scoreWeights_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure (scoreWeights weights) :=
  Code.projectFirst_pure rfl rfl (ValueMeasurable.both (laneDuals_pure pure) rfl)

omit [NeZero count] in
/-- The drawn lane's dual weight is pure. -/
theorem laneDual_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure (Phrase.tensorIndex (laneDuals weights) (Phrase.var Var.head)) :=
  ValueMeasurable.both (laneDuals_pure pure) rfl

omit [NeZero count] in
/-- The total of pure weights is pure. -/
theorem total_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure (Phrase.reduce .sum (.real .nonneg rfl) weights) :=
  pure

omit [NeZero count] in
/-- The dual total beneath a lane binder is pure. -/
theorem laneTotal_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure ((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).weaken
      (.index [count])) :=
  ((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).admitted_rename _).trans
    (Dual.Core.dualValue_pure (total_pure pure))

/-- A relative tangent of a pure dual is pure. -/
theorem relativeTangent_pure {current : Ctx} {domain : Domain}
    {jet : current ⊢ Dual.Core.JetAt domain} (jetPure : Pure jet) : Pure (relativeTangent jet) := by
  change Phrase.admitted _ = true
  unfold relativeTangent Phrase.weaken
  simp [Dual.Core.widenValue_admitted, Phrase.admitted, Phrase.admitted_rename, Ty.total,
    show jet.admitted = true from jetPure]

omit [NeZero count] in
/-- The lane score is pure. -/
theorem laneScore_pure {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights) :
    Pure (laneScore weights) :=
  ValueMeasurable.both (relativeTangent_pure (laneDual_pure pure))
    (relativeTangent_pure (laneTotal_pure pure))

/-- The generated categorical draw: the categorical law of the sampled weights. -/
@[trust_claim] theorem scoreDraw (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights) :
    FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment) (.index [count])
      (RePPL.Distributions.Categorical.Code.code count (scoreWeights weights)) :=
  RePPL.Distributions.Categorical.Call.callInterpretation count
    ⟨scoreWeights_pure pure, Evidence.valueMeasurable _ _ _ _⟩

/-- The score draw at a categorical: the lane drawn at the origin's weights,
held as its own dual, with coefficient jet `(1, dw_i / w_i - dZ / Z)`. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Code.Generated.categoricalScore
    (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights) :
    Code.Generated environment (.index [count]) :=
  Code.Generated.drawScore (scoreDraw (environment := environment) weights pure)
    (ch% lane ⊢ lane) (Code.var_pure rfl _)
    (laneScore weights) (laneScore_pure pure)

/-! #### Reading the generated program -/

omit [NeZero count] in
/-- The sampled weights are the dual weights' primals, read back as
nonnegative reals. -/
theorem scoreWeights_eval {weights : context ⊢ ℝ≥0^[count]}
    (pure : Pure weights)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (scoreWeights weights).eval base
        (scoreWeights_pure pure) dualInput =
      fun lane =>
        NNReal.ofReal
          ((Dual.Core.dualValue weights).eval base (Dual.Core.dualValue_pure pure) dualInput lane).1.val := by
  funext lane
  simp only [scoreWeights, phrase_eval, Var.get]
  show ((laneDuals weights).eval base
      (laneDuals_pure pure) (lane, dualInput) lane).1 =
    _
  rw [weaken_eval (Dual.Core.dualValue weights) (Dual.Core.dualValue_pure pure)]
  exact (NNReal.ofReal_toReal _).symm

omit [NeZero count] in
/-- The drawn lane's score reads its dual weight and the dual total. -/
theorem laneScore_eval {weights : context ⊢ ℝ≥0^[count]}
    (pure : Pure weights)
    (dualInput : Env base (Dual.Core.dualCtx context)) (lane : Shape.Index [count]) :
    ((laneScore weights).eval base
        (laneScore_pure pure)
        (lane, dualInput)).val =
      sub
        (div ((Dual.Core.dualValue weights).eval base (Dual.Core.dualValue_pure pure) dualInput lane).2.val
          ((Dual.Core.dualValue weights).eval base (Dual.Core.dualValue_pure pure) dualInput lane).1.val)
        (div
          ((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).eval base
            (Dual.Core.dualValue_pure (total_pure pure)) dualInput).2.val
          ((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).eval base
            (Dual.Core.dualValue_pure (total_pure pure)) dualInput).1.val) := by
  simp only [laneScore, phrase_eval]
  show sub
      (((relativeTangent (current := .index [count] :: Dual.Core.dualCtx context)
          (.tensorIndex (laneDuals weights) (.var .head))).eval
        base
        (relativeTangent_pure (laneDual_pure pure))
        (lane, dualInput)).val)
      (((relativeTangent (current := .index [count] :: Dual.Core.dualCtx context)
          ((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).weaken
            (.index [count]))).eval
        base
        (relativeTangent_pure
          (laneTotal_pure pure))
        (lane, dualInput)).val) = _
  rw [relativeTangent_eval _ (laneDual_pure pure),
    relativeTangent_eval _
      (laneTotal_pure pure)]
  simp only [phrase_eval, Var.get]
  show sub
      (div
        ((laneDuals weights).eval base
          (laneDuals_pure pure) (lane, dualInput)
          lane).2.val
        ((laneDuals weights).eval base
          (laneDuals_pure pure) (lane, dualInput)
          lane).1.val)
      (div
        (((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).weaken
            (.index [count])).eval
          base (laneTotal_pure pure)
          (lane, dualInput)).2.val
        (((Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).weaken
            (.index [count])).eval
          base (laneTotal_pure pure)
          (lane, dualInput)).1.val) = _
  rw [weaken_eval (Dual.Core.dualValue weights) (Dual.Core.dualValue_pure pure),
    weaken_eval (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights))
      (Dual.Core.dualValue_pure (total_pure pure))]

/-! #### The likelihood ratio of a lane -/

/-- The ratio of a lane's moving share against its share at the origin, for a
lane positive at the origin, and the line through one with the lane's score as
slope for a lane that is zero there. -/
noncomputable def laneRatio (weight : Shape.Index [count] → selection.Carrier → selection.Carrier)
    (total : selection.Carrier → selection.Carrier)
    (score : Shape.Index [count] → selection.Carrier) (step : selection.Carrier)
    (lane : Shape.Index [count]) : selection.Carrier := by
  classical
  exact if lt zero (weight lane zero) then
      mul (inverse (div (weight lane zero) (total zero))) (div (weight lane step) (total step))
    else add one (mul (score lane) step)

/-- The relative tangent of a share is the lane's relative tangent less the
total's. -/
theorem share_slope {weight total weightSlope totalSlope : selection.Carrier}
    (weightNonzero : weight ≠ zero) (totalNonzero : total ≠ zero) :
    mul (inverse (div weight total))
        (div (sub (mul weightSlope total) (mul weight totalSlope)) (mul total total)) =
      sub (div weightSlope weight) (div totalSlope total) := by
  have shareNonzero : div weight total ≠ zero := fun vanished =>
    (mul_eq_zero_iff.mp vanished).elim weightNonzero (fun inverseZero => totalNonzero (by
      have := mul_inverse_cancel totalNonzero
      rw [inverseZero, mul_zero] at this
      exact absurd this.symm one_ne_zero))
  rw [Dual.Relation.Related.quotient_slope weight weightSlope totalSlope totalNonzero]
  have scaled : mul (div weight total) (sub (div weightSlope weight) (div totalSlope total)) =
      div (sub weightSlope (mul (div weight total) totalSlope)) total := by
    rw [mul_sub, sub_div, mul_div_assoc (div weight total) totalSlope total]
    congr 1
    rw [div_eq_mul_inverse weight, div_eq_mul_inverse weightSlope weight,
      div_eq_mul_inverse weightSlope total, mul_comm weightSlope (inverse weight), ← mul_assoc,
      mul_assoc weight (inverse total) (inverse weight), mul_comm (inverse total) (inverse weight),
      ← mul_assoc weight (inverse weight), mul_inverse_cancel weightNonzero, one_mul, mul_comm]
  rw [← scaled, ← mul_assoc, inverse_mul_cancel shareNonzero, one_mul]

omit [NeZero count] in
/-- A lane's ratio is one at the origin. -/
theorem laneRatio_zero {weight : Shape.Index [count] → selection.Carrier → selection.Carrier}
    {total : selection.Carrier → selection.Carrier}
    {score : Shape.Index [count] → selection.Carrier} (totalPositive : lt zero (total zero))
    (lane : Shape.Index [count]) : laneRatio weight total score zero lane = base.rat 1 := by
  have unit : base.rat 1 = one := ofRat_one
  rw [unit]
  unfold laneRatio
  split
  · rename_i positive
    exact inverse_mul_cancel
      (Dual.Relation.Related.positive_ne_zero (div_positive positive totalPositive))
  · rw [mul_zero, add_zero]

omit [NeZero count] in
/-- A lane's ratio has the lane's score as its derivative at zero. -/
theorem laneRatio_slope {weight : Shape.Index [count] → selection.Carrier → selection.Carrier}
    {total : selection.Carrier → selection.Carrier}
    {score : Shape.Index [count] → selection.Carrier} {lane : Shape.Index [count]}
    {weightSlope totalSlope : selection.Carrier}
    (weightDifferentiable : HasDerivativeOn side (weight lane) zero weightSlope)
    (totalDifferentiable : HasDerivativeOn side total zero totalSlope)
    (totalPositive : lt zero (total zero))
    (scored : score lane = sub (div weightSlope (weight lane zero)) (div totalSlope (total zero))) :
    HasDerivativeOn side (fun step => laneRatio weight total score step lane) zero
      (score lane) := by
  classical
  by_cases positive : lt zero (weight lane zero)
  · have same : (fun step => laneRatio weight total score step lane) = fun step =>
        mul (inverse (div (weight lane zero) (total zero)))
          (div (weight lane step) (total step)) :=
      funext fun step => by unfold laneRatio; exact ite_eq_left positive
    rw [same, scored, ← share_slope (Dual.Relation.Related.positive_ne_zero positive)
      (Dual.Relation.Related.positive_ne_zero totalPositive)]
    exact hasDerivativeOn_smul _ (hasDerivativeOn_div weightDifferentiable totalDifferentiable
      (Dual.Relation.Related.positive_ne_zero totalPositive))
  · have same : (fun step => laneRatio weight total score step lane) = fun step =>
        add one (mul (score lane) step) :=
      funext fun step => by unfold laneRatio; exact ite_eq_right positive
    rw [same]
    have line := hasDerivativeOn_add (hasDerivativeOn_const (side := side) one zero)
      (hasDerivativeOn_smul (score lane) (hasDerivativeOn_identity (side := side) zero))
    rwa [zero_add, mul_one] at line

/-! #### Domination over finitely many lanes -/

/-- A secant within one of its limit is bounded by the limit's size plus one. -/
theorem secant_bounded {secantValue limit : selection.Carrier}
    (close : lt (abs (sub secantValue limit)) one) :
    le (abs secantValue) (add (abs limit) one) := by
  have split := abs_add_le (sub secantValue limit) limit
  rw [sub_add_cancel] at split
  refine le_trans split ?_
  rw [add_comm (abs limit) one]
  exact add_le_add (le_of_lt close) (le_refl _)

/-- Over finitely many lanes, a derivative at each lane dominates the difference
quotients: each lane's secant stays within one of its derivative on its own
ball, and the least of the finitely many balls serves every lane. -/
theorem lanes_dominated {space : Space (Shape.Index [count])} {law : Measure space}
    (family : IntegralFamily law) (slope : Shape.Index [count] → selection.Carrier)
    (differentiable : ∀ lane,
      HasDerivativeOn side (fun step => family.integrand step lane) zero (slope lane))
    {dominatorValue : selection.Carrier}
    (dominatorIntegral : HasRealIntegral law (fun lane => add (abs (slope lane)) one)
      dominatorValue) : HasDominatedDifferenceQuotients family zero side := by
  obtain ⟨radius, radiusPositive, holds⟩ := Dual.near_all_balls (fun lane displacement =>
      displacement ≠ zero → le (abs (secant (fun step => family.integrand step lane) zero
        (side.along displacement))) (add (abs (slope lane)) one))
    (indexLanes count).list fun lane _ => by
      obtain ⟨laneRadius, lanePositive, close⟩ := differentiable lane one one_positive
      exact ⟨laneRadius, lanePositive, fun displacement small nonzero =>
        secant_bounded (close displacement nonzero small)⟩
  exact ⟨radius, fun lane => add (abs (slope lane)) one, dominatorValue, radiusPositive,
    dominatorIntegral, fun lane => add_nonnegative (abs_nonnegative _) (le_of_lt one_positive),
    fun displacement nonzero small lane =>
      holds displacement small lane ((indexLanes count).enumeration.2 lane) nonzero⟩

/-! #### The rule -/

/-- Where the score rule applies at a categorical, along one curve: the weights
are admissible at the curve's origin, their total is positive there, and every
lane is either positive at the origin or zero near it. -/
def CategoricalSupport (side : Side) (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    (curve : selection.Carrier → Env base context) : Prop :=
  Dual.Admissibility.Admissible side weights pure (curve zero) ∧
    lt zero (NNReal.toReal (laneTotal count (weights.eval base pure (curve zero)))) ∧
    ∀ lane,
      lt zero (NNReal.toReal (weights.eval base pure (curve zero) lane)) ∨
        NearZeroOn side fun step => weights.eval base pure (curve step) lane = NNReal.zero

/-- The score draw is sound at a categorical wherever the weights are
admissible at the curve's origin, their total is positive there, and every lane
is either positive at the origin or zero near it. The fixed law is the
categorical law of the origin's weights, read back from the duals. Near zero
the total stays positive, so the source draws from the shares and never takes
the zero-total fallback, and a lane zero at the origin stays zero, so both laws
miss it. The source's expectation is then the fixed law's expectation of the
loss times each lane's ratio of shares. Each lane's loss jet comes from the
loss relation at the constant lane, and finitely many lanes bound the weighted
loss's difference quotients. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.categoricalScore
    (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights)
    (loss : Loss context (FirstOrder.index [count]) side)
    (support : AlongRelated (side := side) context loss.domain fun curve _ =>
      CategoricalSupport side weights pure curve) :
    Sound (RePPL.Distributions.Categorical.Call.callInterpretation count ⟨pure, Evidence.valueMeasurable _ _ _ _⟩)
      (Code.Generated.categoricalScore (environment := environment) weights pure)
      loss := by
  refine Sound.drawScore _ _ _ _ _ _ loss
    (fun _ lane => ⟨Dual.Relation.LocallyConstant.const lane,
        by simp only [phrase_eval, Var.get]⟩) ?_
  intro curve dualInput related inside
  obtain ⟨admits, totalPositive, rowsAtZero⟩ := support curve dualInput related inside
  let weightsAt := fun step => weights.eval base pure (curve step)
  let weight := fun lane step => NNReal.toReal (weightsAt step lane)
  let total := fun step => NNReal.toReal (laneTotal count (weightsAt step))
  let weightJet := (Dual.Core.dualValue weights).eval base (Dual.Core.dualValue_pure pure) dualInput
  let totalJet := (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).eval base
    (Dual.Core.dualValue_pure (total_pure pure)) dualInput
  let score := fun lane =>
    ((laneScore weights).eval base
      (laneScore_pure pure)
      (lane, dualInput)).val
  have weightsRelated : Dual.Relation.Related side (ty% ℝ≥0^[count]) weightsAt weightJet :=
    Dual.dualValue_related weights pure related admits
  have totalRelated : Dual.Relation.Related side (ty% ℝ≥0)
      (fun step =>
        (Phrase.reduce .sum (.real .nonneg rfl) weights).eval base pure (curve step))
      totalJet :=
    Dual.dualValue_related (Phrase.reduce .sum (.real .nonneg rfl) weights) pure
      related ⟨admits, True.intro⟩
  have totalCurve : (fun step =>
        NNReal.toReal ((Phrase.reduce .sum (.real .nonneg rfl) weights).eval base
          pure (curve step))) = total :=
    funext fun step => congrArg NNReal.toReal (by
      simp only [phrase_eval]
      exact RePPL.Distributions.Categorical.Law.reduce_laneTotal count (weightsAt step))
  have totalDifferentiable : HasDerivativeOn side total zero totalJet.2.val := by
    rw [← totalCurve]
    exact totalRelated.2
  have totalAtZero : total zero = totalJet.1.val := by
    rw [← totalCurve]
    exact totalRelated.1
  have scored : ∀ lane,
      score lane =
        sub (div (weightJet lane).2.val (weight lane zero)) (div totalJet.2.val (total zero)) := by
    intro lane
    refine (laneScore_eval pure dualInput
        lane).trans
      ?_
    rw [totalAtZero]
    exact congrArg
      (fun reading => sub (div (weightJet lane).2.val reading) (div totalJet.2.val totalJet.1.val))
      (weightsRelated lane).1.symm
  have totalNonzero : ∀ step,
      lt zero (total step) →
        laneTotal count (weightsAt step) ≠ NNReal.zero := fun step positive vanished => by
    have empty : total step = zero := by
      show NNReal.toReal (laneTotal count (weightsAt step)) = zero
      rw [vanished, NNReal.toReal_zero]
    rw [empty] at positive
    exact lt_irrefl zero positive
  have frozenWeights : (scoreWeights weights).eval base
        (scoreWeights_pure pure) dualInput =
      weightsAt zero := by
    rw [scoreWeights_eval pure dualInput]
    funext lane
    rw [← (weightsRelated lane).1]
    exact NNReal.ofReal_toReal _
  have samplerLaw : (scoreDraw (environment := environment) weights pure).kernel dualInput =
      Probability.Analysis.categorical (indexLanes count).list (weightsAt zero) := by
    rw [RePPL.Distributions.Categorical.Law.code_reading (count := count)
        (scoreWeights_pure pure)
        (scoreDraw (environment := environment) weights pure) dualInput,
      frozenWeights]
    exact laneDraw_positive count _ (totalNonzero zero totalPositive)
  let ratio := laneRatio weight total score
  let share := fun lane =>
    NNReal.toReal (NNReal.div (weightsAt zero lane) (laneTotal count (weightsAt zero)))
  let family : IntegralFamily
      ((scoreDraw (environment := environment) weights pure).kernel dualInput) :=
    { integrand := fun step lane => mul (loss.value (curve step) lane) (ratio step lane)
      value := fun step =>
        additiveLaws.listSum ((indexLanes count).list.map fun lane =>
          mul (share lane) (mul (loss.value (curve step) lane) (ratio step lane)))
      certified := fun step => by
        rw [samplerLaw]
        exact Probability.Analysis.hasRealIntegral_categorical _ _ _ }
  have ratioSlope : ∀ lane,
      HasDerivativeOn side (fun step => ratio step lane) zero (score lane) := fun lane =>
        laneRatio_slope (weightsRelated lane).2 totalDifferentiable totalPositive (scored lane)
  have lossRelated : ∀ lane : Shape.Index [count],
      loss.value (curve zero) lane = (loss.dual dualInput lane).1 ∧
        HasDerivativeOn side (fun step => loss.value (curve step) lane) zero
          (loss.dual dualInput lane).2 := fun lane =>
            loss.related curve dualInput related inside (fun _ => lane) lane
              ⟨Dual.Relation.LocallyConstant.const lane, rfl⟩
  have rows : NearZeroOn side fun step =>
    ∀ lane ∈ (indexLanes count).list,
        lt zero (weight lane zero) ∨ weightsAt step lane = NNReal.zero := by
    obtain ⟨radius, radiusPositive, holds⟩ := Dual.near_all_balls (fun lane displacement =>
        lt zero (weight lane zero) ∨ weightsAt (side.along displacement) lane = NNReal.zero)
      (indexLanes count).list fun lane _ => by
        rcases rowsAtZero lane with positive | vanishing
        · exact ⟨one, one_positive, fun _ _ => .inl positive⟩
        · obtain ⟨laneRadius, lanePositive, laneHolds⟩ := vanishing
          exact ⟨laneRadius, lanePositive, fun displacement small =>
            .inr (laneHolds displacement small)⟩
    exact ⟨radius, radiusPositive, fun displacement small => holds displacement small⟩
  refine ⟨ratio, family, fun _ _ => rfl, ?_, fun _ => laneRatio_zero totalPositive _, ratioSlope,
    ?_⟩
  · refine (rows.and (Dual.positive_near totalDifferentiable totalPositive)).mono
      fun step ⟨rowsAt, totalAt⟩ => ?_
    rw [RePPL.Distributions.Categorical.Law.code_reading (count := count) pure
        (RePPL.Distributions.Categorical.Call.callInterpretation count ⟨pure, Evidence.valueMeasurable _ _ _ _⟩) (curve step),
      laneDraw_positive count _ (totalNonzero step totalAt)]
    have sourceIntegral := Probability.Analysis.hasRealIntegral_categorical (indexLanes count).list
      (weightsAt step) (loss.value (curve step))
    suffices same : family.value step = additiveLaws.listSum ((indexLanes count).list.map
        fun lane => mul (NNReal.toReal (NNReal.div (weightsAt step lane)
          (laneTotal count (weightsAt step)))) (loss.value (curve step) lane)) by
      rw [same]
      exact sourceIntegral
    refine congrArg additiveLaws.listSum (List.map_congr_left fun lane member => ?_)
    rcases rowsAtZero lane with positive | vanishing
    · have ratioAt : ratio step lane =
          mul (inverse (div (weight lane zero) (total zero)))
            (div (weight lane step) (total step)) := by
        show laneRatio weight total score step lane = _
        unfold laneRatio
        exact ite_eq_left positive
      have shareNonzero : div (weight lane zero) (total zero) ≠ zero :=
        Dual.Relation.Related.positive_ne_zero (div_positive positive totalPositive)
      show mul (div (weight lane zero) (total zero))
          (mul (loss.value (curve step) lane) (ratio step lane)) =
        mul (div (weight lane step) (total step)) (loss.value (curve step) lane)
      rw [ratioAt, mul_comm (loss.value (curve step) lane), ← mul_assoc, ← mul_assoc,
        mul_inverse_cancel shareNonzero, one_mul]
    · have atZero : weightsAt zero lane = NNReal.zero := vanishing.at_zero
      have atStep : weightsAt step lane = NNReal.zero :=
        (rowsAt lane member).resolve_left fun positive => by
          have empty : weight lane zero = zero := by
            show NNReal.toReal (weightsAt zero lane) = zero
            rw [atZero, NNReal.toReal_zero]
          rw [empty] at positive
          exact lt_irrefl zero positive
      show mul (div (NNReal.toReal (weightsAt zero lane)) (total zero))
          (mul (loss.value (curve step) lane) (ratio step lane)) =
        mul (div (NNReal.toReal (weightsAt step lane)) (total step)) (loss.value (curve step) lane)
      rw [atZero, atStep, NNReal.toReal_zero]
      show mul (div zero (total zero)) _ = mul (div zero (total step)) _
      rw [zero_div, zero_div, zero_mul, zero_mul]
  · exact lanes_dominated family _
      (fun lane => hasDerivativeOn_mul (lossRelated lane).2 (ratioSlope lane))
      (dominatorValue := additiveLaws.listSum ((indexLanes count).list.map fun lane =>
        mul (share lane)
          (add
            (abs (add (mul (loss.dual dualInput lane).2 (ratio zero lane))
              (mul (loss.value (curve zero) lane) (score lane))))
            one)))
      (by
        rw [samplerLaw]
        exact Probability.Analysis.hasRealIntegral_categorical _ _ _)

/-- Lanes each positive at the curve's origin have a positive total there. -/
theorem laneTotal_positive {weights : Shape.Index [count] → NNReal}
    (positive : ∀ lane, lt zero (NNReal.toReal (weights lane))) :
    lt zero (NNReal.toReal (laneTotal count weights)) := by
  unfold laneTotal
  cases listed : (indexLanes count).list with
  | nil => exact absurd listed (indexLanes count).nonempty
  | cons lane _ => exact NNReal.add_positive_left (positive lane)

/-- Weights admissible at the curve's origin and positive at every lane there
meet the support condition: the total of positive lanes is positive. -/
@[trust_claim] theorem CategoricalSupport.of_positive {weights : context ⊢ ℝ≥0^[count]}
    {pure : Pure weights} {curve : selection.Carrier → Env base context}
    (admits : Dual.Admissibility.Admissible side weights pure (curve zero))
    (positive : ∀ lane, lt zero (NNReal.toReal (weights.eval base pure (curve zero) lane))) :
    CategoricalSupport side weights pure curve :=
  ⟨admits, laneTotal_positive positive, fun lane => .inl (positive lane)⟩

/-! #### Finitely many lanes

The lane draw is categorical at a positive total and uniform at zero, so its law
is finitely many point masses at every input. So is every interpretation of the
call, and the generated score draw, which returns the drawn lane with its
coefficient jet. -/

/-- A categorical law is finitely many point masses: each listed category
carries its finite share. -/
theorem pointMasses_categorical {ι : Type} (categories : List ι) (weights : ι → NNReal) :
    Integrability.PointMasses (Probability.Analysis.categorical categories weights) :=
  Integrability.PointMasses.listSum _ fun _ member => by
    obtain ⟨category, _, rfl⟩ := List.mem_map.mp member
    exact .smul _ (.dirac category)

/-- The lane draw is finitely many point masses: categorical at a positive
total and uniform at zero. -/
theorem pointMasses_laneDraw (weights : Shape.Index [count] → NNReal) :
    Integrability.PointMasses (laneDraw count weights) := by
  classical
  by_cases vanished : laneTotal count weights = NNReal.zero
  · rw [laneDraw_zero count weights vanished]
    exact pointMasses_categorical _ _
  · rw [laneDraw_positive count weights vanished]
    exact pointMasses_categorical _ _

/-- Every interpretation of the call is finitely many point masses at every
environment: its law is the lane draw at the weights. -/
theorem pointMasses_call {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights)
    (interpretation : FirstOrderInterpretation environment (.index [count])
      (RePPL.Distributions.Categorical.Code.code count weights))
    (input : Env base context) : Integrability.PointMasses (interpretation.kernel input) := by
  rw [RePPL.Distributions.Categorical.Law.code_reading pure interpretation input]
  exact pointMasses_laneDraw _

/-- The generated score draw is finitely many point masses at every dual
environment. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.categoricalScore_pointMasses
    (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    Integrability.PointMasses
      ((Code.Generated.categoricalScore (environment := environment) weights pure).interpretation.kernel
        dualInput) := by
  dsimp only [Code.Generated.categoricalScore, Code.Generated.drawScore]
  exact Integrability.pointMasses_bind (.index [count]) _
    (Code.Generated.drawScoreReturn (environment := environment) (result := .index [count])
      (frozen := .var .head)
      (Code.var_pure rfl _)
      (laneScore_pure pure))
    (pointMasses_call (scoreWeights_pure pure) _
      dualInput)
    fun _ => Integrability.pointMasses_ret _ _

end Categorical

section Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad

/-- Law-level score draw at arbitrary QBS `context` and `ty`. -/
@[trust_claim] def _root_.RePPL.Inference.ADEV.Code.GeneratedAt.drawScore {ty : Ty}
    {sampler : Dual.Core.dualCtx context ⊢ Prob ty}
    (drawSafe : Safe sampler Measure.Set.univ)
    (frozen : (Dual.Core.dualCtx context, ty) ⊢ Dual.Core.dualTy ty)
    (frozenPure : Pure frozen)
    (score : (Dual.Core.dualCtx context, ty) ⊢ ℝ)
    (scorePure : Pure score) : Code.GeneratedAt context ty where
  program :=
    ch% do
      let drawn ← sampler
      pure (frozen, ((1 : ℝ), score))
  safe := Safe.Meaning.bind_safe _ _ drawSafe
    (Safe.ret (Safe.pair (Safe.of_pure frozenPure Measure.Set.univ)
      (Safe.pair (Safe.literal _ _) (Safe.of_pure scorePure Measure.Set.univ))))

/-- Law-level score-function rule for draws at arbitrary QBS `context` and `ty`. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.SoundAt.drawScore {ty : Ty} {grade : Grade}
    {code : Code context grade ty} (sourceSafe : Safe code Measure.Set.univ)
    {sampler : Dual.Core.dualCtx context ⊢ Prob ty}
    (drawSafe : Safe sampler Measure.Set.univ)
    (frozen : (Dual.Core.dualCtx context, ty) ⊢ Dual.Core.dualTy ty)
    (frozenPure : Pure frozen)
    (score : (Dual.Core.dualCtx context, ty) ⊢ ℝ)
    (scorePure : Pure score)
    (loss : LossAt context ty side)
    (constant : ∀ (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
      (point : (space ty).Carrier),
      Rules.OutcomeRelated side ty (fun _ => point)
        (Safe.Meaning.meaning frozen (Safe.of_pure frozenPure Measure.Set.univ) (point, dualInput)))
    (analytic : Rules.AlongRelatedAt (side := side) context loss.domain fun curve dualInput =>
      ∃ (ratio : selection.Carrier → (space ty).Carrier → selection.Carrier)
        (family : IntegralFamily (Code.kernelAt sampler drawSafe dualInput)),
        (∀ step point,
            family.integrand step point = mul (loss.value (curve step) point) (ratio step point)) ∧
          NearZeroOn side (fun step =>
            HasRealIntegral (Code.kernelAt code sourceSafe (curve step)) (loss.value (curve step))
              (family.value step)) ∧
          (∀ point, ratio zero point = base.rat 1) ∧
          (∀ point,
            HasDerivativeOn side (fun step => ratio step point) zero
              (Safe.Meaning.meaning score (Safe.of_pure scorePure Measure.Set.univ)
                (point, dualInput)).val) ∧
          HasDominatedDifferenceQuotients family zero side) :
    Rules.SoundAt sourceSafe
      (Code.GeneratedAt.drawScore drawSafe frozen frozenPure score scorePure) loss := by
  intro curve dualInput related inside
  obtain ⟨ratio, family, integrand, reweight, ratioZero, ratioSlope, dominated⟩ :=
    analytic curve dualInput related inside
  have fSafe := Safe.of_pure frozenPure Measure.Set.univ
  have sSafe := Safe.of_pure scorePure Measure.Set.univ
  have lossRelated : ∀ point,
      loss.value (curve zero) point =
          (loss.dual dualInput (Safe.Meaning.meaning frozen fSafe (point, dualInput))).1 ∧
        HasDerivativeOn side (fun step => loss.value (curve step) point) zero
          (loss.dual dualInput (Safe.Meaning.meaning frozen fSafe (point, dualInput))).2 :=
    fun point => loss.related curve dualInput related inside (fun _ => point) _
      (constant dualInput point)
  let outVal : Val (ty :: Dual.Core.dualCtx context) (Code.entryTy ty) :=
    .pair frozen (.pair (.rat .all ⟨1, rfl⟩) score)
  have outSafe : Safe outVal Measure.Set.univ :=
    Safe.pair fSafe (Safe.pair (Safe.literal _ _) sSafe)
  have outMeaning : ∀ point : (space ty).Carrier,
      Safe.Meaning.meaning outVal outSafe (point, dualInput) =
        (Safe.Meaning.meaning frozen fSafe (point, dualInput),
          (⟨base.rat 1, base.in_all _⟩, Safe.Meaning.meaning score sSafe (point, dualInput))) := by
    intro point
    refine (Safe.Rules.pair_apply frozen (.pair (.rat .all ⟨1, rfl⟩) score) outSafe fSafe
        (Safe.pair (Safe.literal _ _) sSafe) (point, dualInput)).trans ?_
    refine congrArg (Prod.mk _) ((Safe.Rules.pair_apply (.rat .all ⟨1, rfl⟩) score
        (Safe.pair (Safe.literal _ _) sSafe) (Safe.literal _ _) sSafe (point, dualInput)).trans ?_)
    rw [Safe.Rules.literal_apply]
    rfl
  have outcomeMeasurable : MeasurableMap (space ty).toMeasurable (space (Code.entryTy ty)).toMeasurable
      (fun point =>
        (Safe.Meaning.meaning frozen fSafe (point, dualInput),
          (⟨base.rat 1, base.in_all _⟩, Safe.Meaning.meaning score sSafe (point, dualInput)))) :=
    (funext outMeaning) ▸ (Hom.comp (Safe.Meaning.meaning outVal outSafe)
      (QuasiBorel.Space.pair (Hom.identity _) (Hom.constant _ _ dualInput))).toMeasurable
  have differentiable : HasPointwiseDerivative family zero
      (fun point =>
        loss.tangentReadout dualInput
          (Safe.Meaning.meaning frozen fSafe (point, dualInput),
            (⟨base.rat 1, base.in_all _⟩, Safe.Meaning.meaning score sSafe (point, dualInput))))
      side := by
    intro point
    have product := hasDerivativeOn_mul (lossRelated point).2 (ratioSlope point)
    have lossAtZero : loss.value (curve zero) point =
        (loss.dual dualInput (Safe.Meaning.meaning frozen fSafe (point, dualInput))).1 :=
      (lossRelated point).1
    rw [ratioZero point, lossAtZero] at product
    have same : (fun step => family.integrand step point) =
        fun step => mul (loss.value (curve step) point) (ratio step point) := funext fun step =>
      integrand step point
    rw [same]
    exact product
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated dominated differentiable
    (MeasurableMap.comp (loss.tangentReadout_measurable dualInput) outcomeMeasurable)
  refine ⟨family.value, slope, reweight, jet.derivative, ?_⟩
  have gKernel : (Code.GeneratedAt.drawScore drawSafe frozen frozenPure score scorePure).kernel
        dualInput =
      (Code.kernelAt sampler drawSafe dualInput).map
        (fun point =>
          (Safe.Meaning.meaning frozen fSafe (point, dualInput),
            (⟨base.rat 1, base.in_all _⟩, Safe.Meaning.meaning score sSafe (point, dualInput))))
        outcomeMeasurable :=
    Code.kernelAt_bind_ret sampler outVal _ drawSafe outSafe dualInput _ outMeaning outcomeMeasurable
  erw [gKernel, Estimates.map_iff _ _ _
    (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
  refine ⟨estimates.primalMean.congr fun point => ?_, estimates.tangentMean⟩
  show family.integrand zero point =
    mul (loss.dual dualInput (Safe.Meaning.meaning frozen fSafe (point, dualInput))).1 (base.rat 1)
  rw [integrand, ratioZero point]
  exact congrArg (fun value => mul value (base.rat 1)) (lossRelated point).1

section CategoricalAt

variable {count : Nat} [NeZero count]

private theorem relativeTangent_meaning {current : Ctx} {domain : Domain}
    (jet : current ⊢ Dual.Core.JetAt domain) (jetSafe : Safe jet Measure.Set.univ)
    (safe : Safe (relativeTangent jet) Measure.Set.univ)
    (input : (environment current).Carrier) :
    (Safe.Meaning.meaning (relativeTangent jet) safe input).val =
      div (Safe.Meaning.meaning jet jetSafe input).2.val
        (Safe.Meaning.meaning jet jetSafe input).1.val := by
  let scrut := Phrase.classify .nonzero (Dual.Core.widenValue (Domain.le_all domain)
    (Phrase.projectFirst jet))
  have widenSafe : Safe (Dual.Core.widenValue (Domain.le_all domain)
      (Phrase.projectFirst jet)) Measure.Set.univ := by
    unfold Dual.Core.widenValue
    cases domain with
    | all => exact Safe.projectFirst jetSafe
    | _ => exact Safe.unary (.widen (Domain.le_all _)) (Safe.projectFirst jetSafe)
  have scrutSafe : Safe scrut Measure.Set.univ :=
    Safe.unary (.classify .nonzero) widenSafe
  have leftSafe : Safe (Phrase.rat .all ⟨0, rfl⟩ : Val (.unit :: current) (.real .all))
      Measure.Set.univ := Safe.literal _ _
  have rightSafe : Safe (Phrase.div (d := .all) (e := .nonzero) rfl
      (Phrase.projectSecond (jet.weaken (.real .nonzero))) (Phrase.var .head) :
      Val (.real .nonzero :: current) (.real .all)) Measure.Set.univ :=
    Safe.binary (.div rfl) (Safe.projectSecond (Safe.rename _ _ jetSafe)) (Safe.var .head)
  unfold relativeTangent
  rw [Safe.Values.valueSumCases_apply scrut _ _ safe scrutSafe leftSafe rightSafe input,
    Space.Operations.sumCases_apply]
  have scrutEq : Safe.Meaning.meaning scrut scrutSafe input =
      base.classify .nonzero (Safe.Meaning.meaning jet jetSafe input).1.val := by
    rw [Safe.Values.unary_apply _ _ scrutSafe widenSafe input]
    have widenEq : (Safe.Meaning.meaning (Dual.Core.widenValue (Domain.le_all domain)
          (Phrase.projectFirst jet)) widenSafe input).val =
        (Safe.Meaning.meaning jet jetSafe input).1.val := by
      unfold Dual.Core.widenValue at widenSafe ⊢
      cases domain with
      | all =>
          exact congrArg Subtype.val (Safe.Rules.projectFirst_apply jet _ jetSafe input)
      | _ =>
          exact (congrArg Subtype.val
            (Safe.Values.unary_apply (.widen (Domain.le_all _)) (Phrase.projectFirst jet)
              widenSafe (Safe.projectFirst jetSafe) input)).trans
            (congrArg Subtype.val (Safe.Rules.projectFirst_apply jet _ jetSafe input))
    exact congrArg (base.classify .nonzero) widenEq
  rw [scrutEq]
  by_cases vanishes : (Safe.Meaning.meaning jet jetSafe input).1.val = zero
  · rw [show base.classify .nonzero (Safe.Meaning.meaning jet jetSafe input).1.val = .inl ()
        from classify_of_not_holds (holds := (· ≠ zero)) (fun nonzero => nonzero vanishes),
      vanishes, div_zero]
    show (Safe.Meaning.meaning (Phrase.literal (.real .all) ⟨0, rfl⟩) leftSafe ((), input)).val = zero
    rw [Safe.Rules.literal_apply]
    exact ofRat_zero
  · rw [show base.classify .nonzero (Safe.Meaning.meaning jet jetSafe input).1.val = .inr ⟨_, vanishes⟩
        from classify_of_holds (holds := (· ≠ zero)) vanishes]
    let nz : (space (.real .nonzero)).Carrier :=
      ⟨(Safe.Meaning.meaning jet jetSafe input).1.val, vanishes⟩
    show (Safe.Meaning.meaning _ rightSafe (nz, input)).val = _
    rw [Safe.Values.binary_apply _ _ _ rightSafe (Safe.projectSecond (Safe.rename _ _ jetSafe))
        (Safe.var .head) (nz, input),
      Safe.Rules.projectSecond_apply (Phrase.weaken (.real .nonzero) jet) _
        (Safe.rename _ _ jetSafe) (nz, input),
      Safe.Meaning.weaken (bound := .real .nonzero) jet jetSafe _ nz input,
      Safe.Values.var_apply (context := .real .nonzero :: current) .head (Safe.var .head) (nz, input)]
    rfl

omit [NeZero count] in
private theorem scoreWeights_meaning {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) (lane : Shape.Index [count]) :
    Safe.Meaning.meaning (scoreWeights weights) (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ)
        dualInput lane =
      NNReal.ofReal
        (Safe.Meaning.meaning (Dual.Core.dualValue weights)
          (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) dualInput lane).1.val := by
  have ldSafe := Safe.of_pure (laneDuals_pure pure) Measure.Set.univ
  have lSafe := Safe.of_pure (laneDual_pure pure) Measure.Set.univ
  unfold scoreWeights
  rw [Safe.Values.tabulate_apply _ _ (Safe.projectFirst lSafe) dualInput lane,
    Safe.Rules.projectFirst_apply _ _ lSafe (lane, dualInput),
    Safe.Rules.tensorIndex_apply _ _ lSafe ldSafe (Safe.var .head) (lane, dualInput),
    Safe.Values.var_apply (context := .index [count] :: Dual.Core.dualCtx context) .head
      (Safe.var .head) (lane, dualInput),
    Safe.Meaning.weaken (bound := .index [count]) (Dual.Core.dualValue weights)
      (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) ldSafe lane dualInput]
  exact (NNReal.ofReal_toReal _).symm

omit [NeZero count] in
private theorem laneScore_meaning {weights : context ⊢ ℝ≥0^[count]} (pure : Pure weights)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) (lane : Shape.Index [count]) :
    (Safe.Meaning.meaning (laneScore weights) (Safe.of_pure (laneScore_pure pure) Measure.Set.univ)
        (lane, dualInput)).val =
      sub
        (div
          (Safe.Meaning.meaning (Dual.Core.dualValue weights)
            (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) dualInput lane).2.val
          (Safe.Meaning.meaning (Dual.Core.dualValue weights)
            (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) dualInput lane).1.val)
        (div
          (Safe.Meaning.meaning (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights))
            (Safe.of_pure (Dual.Core.dualValue_pure (total_pure pure)) Measure.Set.univ)
            dualInput).2.val
          (Safe.Meaning.meaning (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights))
            (Safe.of_pure (Dual.Core.dualValue_pure (total_pure pure)) Measure.Set.univ)
            dualInput).1.val) := by
  have ldSafe := Safe.of_pure (laneDuals_pure pure) Measure.Set.univ
  have lSafe := Safe.of_pure (laneDual_pure pure) Measure.Set.univ
  have tSafe := Safe.of_pure (laneTotal_pure pure) Measure.Set.univ
  let d1 : Val (.index [count] :: Dual.Core.dualCtx context) (Dual.Core.JetAt .nonneg) :=
    Phrase.tensorIndex (laneDuals weights) (Phrase.var .head)
  let d2 : Val (.index [count] :: Dual.Core.dualCtx context) (Dual.Core.JetAt .nonneg) :=
    (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)).weaken (.index [count])
  have r1Safe := Safe.of_pure (relativeTangent_pure (laneDual_pure pure)) Measure.Set.univ
  have r2Safe := Safe.of_pure (relativeTangent_pure (laneTotal_pure pure)) Measure.Set.univ
  unfold laneScore
  rw [Safe.Values.binary_apply _ _ _ _ r1Safe r2Safe (lane, dualInput)]
  change sub
      (Safe.Meaning.meaning (relativeTangent d1) r1Safe (lane, dualInput)).val
      (Safe.Meaning.meaning (relativeTangent d2) r2Safe (lane, dualInput)).val = _
  rw [relativeTangent_meaning d1 lSafe r1Safe (lane, dualInput),
    relativeTangent_meaning d2 tSafe r2Safe (lane, dualInput),
    Safe.Rules.tensorIndex_apply _ _ lSafe ldSafe (Safe.var .head) (lane, dualInput),
    Safe.Values.var_apply (context := .index [count] :: Dual.Core.dualCtx context) .head
      (Safe.var .head) (lane, dualInput),
    Safe.Meaning.weaken (bound := .index [count]) (Dual.Core.dualValue weights)
      (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) ldSafe lane dualInput,
    Safe.Meaning.weaken (bound := .index [count])
      (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights))
      (Safe.of_pure (Dual.Core.dualValue_pure (total_pure pure)) Measure.Set.univ) tSafe lane dualInput]
  rfl

/-- Law-level generated score draw at a categorical, with no first-order
premise on `context`. -/
@[trust_claim] def _root_.RePPL.Inference.ADEV.Code.GeneratedAt.categoricalScore
    (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights) :
    Code.GeneratedAt context (.index [count]) :=
  Code.GeneratedAt.drawScore
    (RePPL.Distributions.Categorical.Law.code_safe
      (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ))
    (ch% lane ⊢ lane) (Code.var_pure rfl _)
    (laneScore weights) (laneScore_pure pure)

/-- Law-level categorical support condition along a curve at arbitrary QBS
`context`. -/
def CategoricalSupportAt (side : Side) (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    (curve : selection.Carrier → (environment context).Carrier) : Prop :=
  Rules.AdmissibleAt side weights pure (curve zero) ∧
    lt zero (NNReal.toReal (laneTotal count
      (Safe.Meaning.meaning weights (Safe.of_pure pure Measure.Set.univ) (curve zero)))) ∧
    ∀ lane,
      lt zero (NNReal.toReal
          (Safe.Meaning.meaning weights (Safe.of_pure pure Measure.Set.univ) (curve zero) lane)) ∨
        NearZeroOn side fun step =>
          Safe.Meaning.meaning weights (Safe.of_pure pure Measure.Set.univ) (curve step) lane =
            NNReal.zero

private theorem categorical_kernelAt_map {ctx : Ctx}
    (weights : ctx ⊢ ℝ≥0^[count]) (weightsSafe : Safe weights Measure.Set.univ)
    (safe : Safe (RePPL.Distributions.Categorical.Code.code count weights) Measure.Set.univ)
    (input : (environment ctx).Carrier) :
    (Code.kernelAt (RePPL.Distributions.Categorical.Code.code count weights) safe input).map
        (Space.Comparison.toAtomic (.index [count]))
        (FirstOrder.Values.toAtomic_measurable (.index [count])) =
      laneDraw count (fun lane => Safe.Meaning.meaning weights weightsSafe input lane) := by
  change (Laws.embed .prob (space (.index [count]))
      (Safe.Meaning.meaning (RePPL.Distributions.Categorical.Code.code count weights) safe
        input)).val.map
      (Space.Comparison.toAtomic (.index [count]))
      (FirstOrder.Values.toAtomic_measurable (.index [count])) = _
  rw [RePPL.Distributions.Categorical.Law.code_law weights weightsSafe safe input]
  exact Space.Primitive.categoricalValue_toGiry count _

private theorem categorical_hasRealIntegral {ctx : Ctx}
    (weights : ctx ⊢ ℝ≥0^[count]) (weightsSafe : Safe weights Measure.Set.univ)
    (safe : Safe (RePPL.Distributions.Categorical.Code.code count weights) Measure.Set.univ)
    (input : (environment ctx).Carrier) (f : Shape.Index [count] → selection.Carrier)
    (answer : selection.Carrier)
    (hInt : HasRealIntegral
      (laneDraw count (fun lane => Safe.Meaning.meaning weights weightsSafe input lane))
      f answer) :
    HasRealIntegral
      (Code.kernelAt (RePPL.Distributions.Categorical.Code.code count weights) safe input)
      f answer := by
  rw [← categorical_kernelAt_map weights weightsSafe safe input] at hInt
  exact (Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _
    (Space.Comparison.toAtomic (.index [count]))
    (FirstOrder.Values.toAtomic_measurable (.index [count]))
    (fun _ => trivial)).mp hInt

/-- Law-level soundness of the categorical score rule at arbitrary QBS
`context` (finite categorical carrier `[count]` preserved). -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.SoundAt.categoricalScore
    (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    (loss : LossAt context (.index [count]) side)
    (support : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      CategoricalSupportAt side weights pure curve) :
    Rules.SoundAt
      (RePPL.Distributions.Categorical.Law.code_safe (Safe.of_pure pure Measure.Set.univ))
      (Code.GeneratedAt.categoricalScore weights pure) loss := by
  refine Rules.SoundAt.drawScore _ _ _ _ _ _ loss
    (fun dualInput lane => ⟨fun _ => lane, lane, fun _ => rfl,
      Safe.Values.var_apply (context := .index [count] :: Dual.Core.dualCtx context)
        .head (Safe.of_pure (Code.var_pure rfl _) Measure.Set.univ) (lane, dualInput),
      ⟨Dual.Relation.LocallyConstant.const lane, rfl⟩⟩) ?_
  intro curve dualInput related inside
  obtain ⟨admits, totalPositive, rowsAtZero⟩ := support curve dualInput related inside
  have wSafe := Safe.of_pure pure Measure.Set.univ
  have wdSafe := Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ
  have totSafe := Safe.of_pure (total_pure pure) Measure.Set.univ
  have totdSafe := Safe.of_pure (Dual.Core.dualValue_pure (total_pure pure)) Measure.Set.univ
  let weightsAt : selection.Carrier → Shape.Index [count] → NNReal :=
    fun step lane => Safe.Meaning.meaning weights wSafe (curve step) lane
  let weight := fun lane step => NNReal.toReal (weightsAt step lane)
  let total := fun step => NNReal.toReal (laneTotal count (weightsAt step))
  let weightJet : Shape.Index [count] → (Dual.Core.JetAt .nonneg).denote base :=
    fun lane => Safe.Meaning.meaning (Dual.Core.dualValue weights) wdSafe dualInput lane
  let totalJet := Safe.Meaning.meaning
    (Dual.Core.dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights)) totdSafe dualInput
  let score := fun lane =>
    (Safe.Meaning.meaning (laneScore weights) (Safe.of_pure (laneScore_pure pure) Measure.Set.univ)
      (lane, dualInput)).val
  have weightsOut := Rules.meaning_outcomeRelated (side := side) weights pure related admits
  obtain ⟨wRaw, wDualRaw, hWRaw, hWDual, weightsRelRaw⟩ := weightsOut
  have weightsRelated : Dual.Relation.Related side (ty% ℝ≥0^[count]) weightsAt weightJet := by
    have eq1 : weightsAt = wRaw := funext fun step => funext (hWRaw step)
    have eq2 : weightJet = wDualRaw := funext fun lane => Prod.ext (hWDual lane).1 (hWDual lane).2
    rw [eq1, eq2]
    exact weightsRelRaw
  have totalAdmits : Rules.AdmissibleAt side (Phrase.reduce .sum (.real .nonneg rfl) weights)
      (total_pure pure) (curve zero) := fun raw hRaw => ⟨admits raw hRaw, True.intro⟩
  have totalOut := Rules.meaning_outcomeRelated (side := side)
    (Phrase.reduce .sum (.real .nonneg rfl) weights) (total_pure pure) related totalAdmits
  obtain ⟨tRaw, tDualRaw, hTRaw, hTDual, totalRelRaw⟩ := totalOut
  have totalCurve : (fun step => NNReal.toReal (tRaw step)) = total := by
    funext step
    have hEq : Safe.Meaning.meaning (Phrase.reduce .sum (.real .nonneg rfl) weights) totSafe
        (curve step) = tRaw step := hTRaw step
    change NNReal.toReal (tRaw step) = NNReal.toReal (laneTotal count (weightsAt step))
    rw [← hEq, Safe.Values.reduce_apply .sum (.real .nonneg rfl) weights totSafe wSafe (curve step)]
    exact congrArg NNReal.toReal (RePPL.Distributions.Categorical.Law.reduce_laneTotal count _)
  have hTDualEq : totalJet = tDualRaw := Prod.ext hTDual.1 hTDual.2
  have totalDifferentiable : HasDerivativeOn side total zero totalJet.2.val := by
    rw [← totalCurve, hTDualEq]
    exact totalRelRaw.2
  have totalAtZero : total zero = totalJet.1.val := by
    rw [← totalCurve, hTDualEq]
    exact totalRelRaw.1
  have scored : ∀ lane,
      score lane =
        sub (div (weightJet lane).2.val (weight lane zero)) (div totalJet.2.val (total zero)) := by
    intro lane
    refine (laneScore_meaning pure dualInput lane).trans ?_
    rw [totalAtZero]
    exact congrArg
      (fun reading => sub (div (weightJet lane).2.val reading) (div totalJet.2.val totalJet.1.val))
      (weightsRelated lane).1.symm
  have totalNonzero : ∀ step,
      lt zero (total step) →
        laneTotal count (weightsAt step) ≠ NNReal.zero := fun step positive vanished => by
    have empty : total step = zero := by
      show NNReal.toReal (laneTotal count (weightsAt step)) = zero
      rw [vanished, NNReal.toReal_zero]
    rw [empty] at positive
    exact lt_irrefl zero positive
  have frozenWeights : (fun lane => Safe.Meaning.meaning (scoreWeights weights)
        (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ) dualInput lane) =
      weightsAt zero := by
    funext lane
    rw [scoreWeights_meaning pure dualInput lane, ← (weightsRelated lane).1]
    exact NNReal.ofReal_toReal _
  have samplerIntegral : ∀ (f : Shape.Index [count] → selection.Carrier),
      HasRealIntegral
        (Code.kernelAt
          (RePPL.Distributions.Categorical.Code.code count (scoreWeights weights))
          (RePPL.Distributions.Categorical.Law.code_safe
            (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ)) dualInput)
        f
        (additiveLaws.listSum ((indexLanes count).list.map fun lane =>
          mul
            (NNReal.toReal (NNReal.div (weightsAt zero lane) (laneTotal count (weightsAt zero))))
            (f lane))) := fun f => by
    apply categorical_hasRealIntegral (scoreWeights weights)
      (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ) _ dualInput
    have hDrawEq : laneDraw count (fun lane => Safe.Meaning.meaning (scoreWeights weights)
          (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ) dualInput lane) =
        Probability.Analysis.categorical (indexLanes count).list (weightsAt zero) :=
      (congrArg (laneDraw count) frozenWeights).trans
        (laneDraw_positive count _ (totalNonzero zero totalPositive))
    exact hDrawEq.symm ▸ Probability.Analysis.hasRealIntegral_categorical _ _ _
  let ratio := laneRatio weight total score
  let share := fun lane =>
    NNReal.toReal (NNReal.div (weightsAt zero lane) (laneTotal count (weightsAt zero)))
  let family : IntegralFamily (Code.kernelAt
      (RePPL.Distributions.Categorical.Code.code count (scoreWeights weights))
      (RePPL.Distributions.Categorical.Law.code_safe
        (Safe.of_pure (scoreWeights_pure pure) Measure.Set.univ)) dualInput) :=
    { integrand := fun step lane => mul (loss.value (curve step) lane) (ratio step lane)
      value := fun step =>
        additiveLaws.listSum ((indexLanes count).list.map fun lane =>
          mul (share lane) (mul (loss.value (curve step) lane) (ratio step lane)))
      certified := fun step => samplerIntegral _ }
  have ratioSlope : ∀ lane,
      HasDerivativeOn side (fun step => ratio step lane) zero (score lane) := fun lane =>
    laneRatio_slope (weightsRelated lane).2 totalDifferentiable totalPositive (scored lane)
  have lossRelated : ∀ lane : Shape.Index [count],
      loss.value (curve zero) lane = (loss.dual dualInput lane).1 ∧
        HasDerivativeOn side (fun step => loss.value (curve step) lane) zero
          (loss.dual dualInput lane).2 := fun lane =>
    loss.related curve dualInput related inside (fun _ => lane) lane
      ⟨fun _ => lane, lane, fun _ => rfl, rfl, ⟨Dual.Relation.LocallyConstant.const lane, rfl⟩⟩
  have rows : NearZeroOn side fun step =>
      ∀ lane ∈ (indexLanes count).list,
        lt zero (weight lane zero) ∨ weightsAt step lane = NNReal.zero := by
    obtain ⟨radius, radiusPositive, holds⟩ := Dual.near_all_balls (fun lane displacement =>
        lt zero (weight lane zero) ∨ weightsAt (side.along displacement) lane = NNReal.zero)
      (indexLanes count).list fun lane _ => by
        rcases rowsAtZero lane with positive | vanishing
        · exact ⟨one, one_positive, fun _ _ => .inl positive⟩
        · obtain ⟨laneRadius, lanePositive, laneHolds⟩ := vanishing
          exact ⟨laneRadius, lanePositive, fun displacement small =>
            .inr (laneHolds displacement small)⟩
    exact ⟨radius, radiusPositive, fun displacement small => holds displacement small⟩
  refine ⟨ratio, family, fun _ _ => rfl, ?_, fun _ => laneRatio_zero totalPositive _, ratioSlope,
    ?_⟩
  · refine (rows.and (Dual.positive_near totalDifferentiable totalPositive)).mono
      fun step ⟨rowsAt, totalAt⟩ => ?_
    apply categorical_hasRealIntegral weights wSafe _ (curve step)
    rw [laneDraw_positive count _ (totalNonzero step totalAt)]
    have sourceIntegral := Probability.Analysis.hasRealIntegral_categorical
      (indexLanes count).list (weightsAt step) (loss.value (curve step))
    suffices same : family.value step = additiveLaws.listSum ((indexLanes count).list.map
        fun lane => mul (NNReal.toReal (NNReal.div (weightsAt step lane)
          (laneTotal count (weightsAt step)))) (loss.value (curve step) lane)) by
      rw [same]
      exact sourceIntegral
    refine congrArg additiveLaws.listSum (List.map_congr_left fun lane member => ?_)
    rcases rowsAtZero lane with positive | vanishing
    · have ratioAt : ratio step lane =
          mul (inverse (div (weight lane zero) (total zero)))
            (div (weight lane step) (total step)) := by
        show laneRatio weight total score step lane = _
        unfold laneRatio
        exact ite_eq_left positive
      have shareNonzero : div (weight lane zero) (total zero) ≠ zero :=
        Dual.Relation.Related.positive_ne_zero (div_positive positive totalPositive)
      show mul (div (weight lane zero) (total zero))
          (mul (loss.value (curve step) lane) (ratio step lane)) =
        mul (div (weight lane step) (total step)) (loss.value (curve step) lane)
      rw [ratioAt, mul_comm (loss.value (curve step) lane), ← mul_assoc, ← mul_assoc,
        mul_inverse_cancel shareNonzero, one_mul]
    · have atZero : weightsAt zero lane = NNReal.zero := vanishing.at_zero
      have atStep : weightsAt step lane = NNReal.zero :=
        (rowsAt lane member).resolve_left fun positive => by
          have empty : weight lane zero = zero := by
            show NNReal.toReal (weightsAt zero lane) = zero
            rw [atZero, NNReal.toReal_zero]
          rw [empty] at positive
          exact lt_irrefl zero positive
      show mul (div (NNReal.toReal (weightsAt zero lane)) (total zero))
          (mul (loss.value (curve step) lane) (ratio step lane)) =
        mul (div (NNReal.toReal (weightsAt step lane)) (total step)) (loss.value (curve step) lane)
      rw [atZero, atStep, NNReal.toReal_zero]
      show mul (div zero (total zero)) _ = mul (div zero (total step)) _
      rw [zero_div, zero_div, zero_mul, zero_mul]
  · exact lanes_dominated family _
      (fun lane => hasDerivativeOn_mul (lossRelated lane).2 (ratioSlope lane))
      (dominatorValue := additiveLaws.listSum ((indexLanes count).list.map fun lane =>
        mul (share lane)
          (add
            (abs (add (mul (loss.dual dualInput lane).2 (ratio zero lane))
              (mul (loss.value (curve zero) lane) (score lane))))
            one)))
      (samplerIntegral _)

end CategoricalAt

end Law

end RePPL.Inference.ADEV.Rules.Score

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
