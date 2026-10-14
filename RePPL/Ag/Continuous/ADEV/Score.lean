import RePPL.Ag.Continuous.ADEV.Rules
import RePPL.Ch.Semantics.Lanes
import RePPL.Distributions.Categorical.Call
import Trust.Claim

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
of the weighted loss is then `dL + s·L` by the product rule, and Problib's
interchange theorem makes its mean the derivative of the objective.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics
open Problib.Inference.Derivative.Continuous (Estimates)

variable {side : Side} {context : Ctx}

namespace Generated

/-- A score draw samples the fixed law, holds the draw as its dual, and returns
the coefficient jet of value one and tangent the draw's score. -/
@[trust_claim] noncomputable def drawScore {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {sampler : dualCtx context ⊢ Prob ty}
    (draw : Interpretation (dual_firstOrderContext environment) result sampler)
    (frozen : (dualCtx context, ty) ⊢ dualTy ty)
    (frozenEvidence : ValueEvidence (FirstOrderContext.cons result
      (dual_firstOrderContext environment)) (dual_firstOrder result) frozen)
    (score : (dualCtx context, ty) ⊢ ℝ)
    (scoreEvidence : ValueEvidence (FirstOrderContext.cons result
      (dual_firstOrderContext environment)) .real score) :
    Generated environment result where
  program := .bind sampler (.ret (.pair frozen (.pair (.real 1) score)))
  interpretation := Interpretation.bind draw
    (Interpretation.ret _ (ValueMeasurable.pair frozenEvidence.measurable
      (ValueMeasurable.pair (ValueMeasurable.real _ 1) scoreEvidence.measurable)))

end Generated

namespace Sound

/-- A score draw is sound wherever its likelihood ratio carries the source's
objective and the weighted loss's difference quotients are dominated. Along a
related curve, the source's expectation of the loss near zero is the fixed
law's expectation of the loss times the ratio; the ratio is one at zero and has
the generated score as its derivative there. The frozen draw is related to the
constant curve, so the loss relation gives each draw's loss jet, and the
product rule gives the weighted loss's sample derivative `dL + s·L`. -/
@[trust_claim] theorem drawScore {ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : Code context grade ty}
    (source : Interpretation environment result code) {sampler : dualCtx context ⊢ Prob ty}
    (draw : Interpretation (dual_firstOrderContext environment) result sampler)
    (frozen : (dualCtx context, ty) ⊢ dualTy ty)
    (frozenEvidence : ValueEvidence (FirstOrderContext.cons result
      (dual_firstOrderContext environment)) (dual_firstOrder result) frozen)
    (score : (dualCtx context, ty) ⊢ ℝ)
    (scoreEvidence : ValueEvidence (FirstOrderContext.cons result
      (dual_firstOrderContext environment)) .real score)
    (loss : Loss context result side)
    (constant : ∀ (dualInput : Env base (dualCtx context)) (point : ty.denote base),
      Related side ty (fun _ => point)
        (frozen.eval base frozenEvidence.pure (point, dualInput)))
    (analytic : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      ∃ (ratio : selection.Carrier → ty.denote base → selection.Carrier)
        (family : IntegralFamily (draw.meaning.kernel dualInput)),
        (∀ step point, family.integrand step point =
          mul (loss.value (curve step) point) (ratio step point)) ∧
        NearZeroOn side (fun step => HasRealIntegral (⟦source⟧ (curve step))
          (loss.value (curve step)) (family.value step)) ∧
        (∀ point, ratio zero point = base.realLiteral 1) ∧
        (∀ point, HasDerivativeOn side (fun step => ratio step point) zero
          (score.eval base scoreEvidence.pure (point, dualInput))) ∧
        HasDominatedDifferenceQuotients family zero side) :
    Sound source (Generated.drawScore draw frozen frozenEvidence score scoreEvidence) loss := by
  intro curve dualInput related inside
  obtain ⟨ratio, family, integrand, reweight, ratioZero, ratioSlope, dominated⟩ :=
    analytic curve dualInput related inside
  have lossRelated : ∀ point, Related side (ty% ℝ) (fun step => loss.value (curve step) point)
      (loss.dual dualInput (frozen.eval base frozenEvidence.pure (point, dualInput))) :=
    fun point => loss.related curve dualInput related inside (fun _ => point) _
      (constant dualInput point)
  have outcomeMeasurable : MeasurableMap result.space
      (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder))
      (fun point => (frozen.eval base frozenEvidence.pure (point, dualInput),
        (base.realLiteral 1, score.eval base scoreEvidence.pure (point, dualInput)))) :=
    MeasurableMap.comp
      (ValueMeasurable.pair frozenEvidence.measurable
        (ValueMeasurable.pair (ValueMeasurable.real _ 1) scoreEvidence.measurable))
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space (dual_firstOrderContext environment).space
          dualInput))
  have differentiable : HasPointwiseDerivative family zero
      (fun point => loss.tangentReadout dualInput
        (frozen.eval base frozenEvidence.pure (point, dualInput),
          (base.realLiteral 1, score.eval base scoreEvidence.pure (point, dualInput)))) side := by
    intro point
    have product := hasDerivativeOn_mul (lossRelated point).2 (ratioSlope point)
    have lossAtZero : loss.value (curve zero) point =
        (loss.dual dualInput (frozen.eval base frozenEvidence.pure (point, dualInput))).1 :=
      (lossRelated point).1
    rw [ratioZero point, lossAtZero] at product
    have same : (fun step => family.integrand step point) =
        fun step => mul (loss.value (curve step) point) (ratio step point) :=
      funext fun step => integrand step point
    rw [same]
    exact product
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated dominated differentiable
    (MeasurableMap.comp (loss.tangentReadout_measurable dualInput) outcomeMeasurable)
  refine ⟨family.value, slope, reweight, jet.derivative, ?_⟩
  change Estimates ((draw.meaning.bind (Meaning.ret _ _)).kernel dualInput) _ _ _ _
  rw [bind_return_apply, Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput)]
  refine ⟨estimates.primalMean.congr fun point => ?_, estimates.tangentMean⟩
  show family.integrand zero point =
    mul (loss.dual dualInput (frozen.eval base frozenEvidence.pure (point, dualInput))).1
      (base.realLiteral 1)
  rw [integrand, ratioZero point]
  exact congrArg (fun value => mul value (base.realLiteral 1)) (lossRelated point).1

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
    Val (.index [count] :: dualCtx context) (dualTy (ty% ℝ≥0^[count])) :=
  (dualValue weights).weaken _

/-- The weights the generated draw samples: the primals of the dual weights,
read back as nonnegative reals. -/
def scoreWeights (weights : context ⊢ ℝ≥0^[count]) : dualCtx context ⊢ ℝ≥0^[count] :=
  .tabulate (.toNNReal (.fst (.tensorIndex (laneDuals weights) (.var .head))))

/-- The score of the drawn lane: its relative tangent less the total's. -/
def laneScore (weights : context ⊢ ℝ≥0^[count]) : Val (.index [count] :: dualCtx context) .real :=
  .realSub
    (.realDiv (.snd (.tensorIndex (laneDuals weights) (.var .head)))
      (.fst (.tensorIndex (laneDuals weights) (.var .head))))
    (.realDiv (.snd ((dualValue (Phrase.reduce .sum .nnreal weights)).weaken _))
      (.fst ((dualValue (Phrase.reduce .sum .nnreal weights)).weaken _)))

/-- The dual context with a drawn lane bound. -/
abbrev laneContext (environment : FirstOrderContext context) :
    FirstOrderContext (.index [count] :: dualCtx context) :=
  FirstOrderContext.cons (.index [count]) (dual_firstOrderContext environment)

/-- The dual weights beneath a lane binder are measurable. -/
noncomputable def laneDualsEvidence {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights)) :
    ValueEvidence (laneContext (count := count) environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (laneDuals weights) :=
  ⟨_, ValueMeasurable.rename dualEvidence.measurable _ (Renaming.weaken _)⟩

/-- The sampled weights are measurable. -/
noncomputable def scoreWeightsEvidence {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights)) :
    ValueEvidence (dual_firstOrderContext environment) (.tensor [count] .nnreal)
      (scoreWeights weights) :=
  ⟨_, ValueMeasurable.tabulate (ValueMeasurable.toNNReal
    (ValueMeasurable.fst (leftType := .real) (rightType := .real)
      (ValueMeasurable.tensorIndex (laneDualsEvidence (environment := environment) dualEvidence).measurable
        (ValueMeasurable.var (laneContext (count := count) environment) .head))))⟩

/-- The drawn lane's dual weight is measurable. -/
noncomputable def laneDualEvidence {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights)) :
    ValueEvidence (laneContext (count := count) environment) jetFirstOrder
      (.tensorIndex (laneDuals weights) (.var .head)) :=
  ⟨_, ValueMeasurable.tensorIndex (laneDualsEvidence (environment := environment) dualEvidence).measurable
    (ValueMeasurable.var (laneContext (count := count) environment) .head)⟩

/-- The dual total beneath a lane binder is measurable. -/
noncomputable def laneTotalEvidence {weights : context ⊢ ℝ≥0^[count]}
    (totalEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights))) :
    ValueEvidence (laneContext (count := count) environment) jetFirstOrder
      ((dualValue (Phrase.reduce .sum .nnreal weights)).weaken (.index [count])) :=
  ⟨_, ValueMeasurable.rename totalEvidence.measurable (laneContext (count := count) environment)
    (Renaming.weaken _)⟩

/-- The lane score is measurable. -/
noncomputable def laneScoreEvidence {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (totalEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights))) :
    ValueEvidence (laneContext (count := count) environment) .real (laneScore weights) :=
  ⟨_, ValueMeasurable.realSub
    (ValueMeasurable.realDiv
      (ValueMeasurable.snd (leftType := .real) (rightType := .real)
        (laneDualEvidence (environment := environment) dualEvidence).measurable)
      (ValueMeasurable.fst (leftType := .real) (rightType := .real)
        (laneDualEvidence (environment := environment) dualEvidence).measurable))
    (ValueMeasurable.realDiv
      (ValueMeasurable.snd (leftType := .real) (rightType := .real)
        (laneTotalEvidence (environment := environment) (count := count) totalEvidence).measurable)
      (ValueMeasurable.fst (leftType := .real) (rightType := .real)
        (laneTotalEvidence (environment := environment) (count := count) totalEvidence).measurable))⟩

/-- The generated categorical draw: the categorical law of the sampled weights. -/
@[trust_claim] noncomputable def scoreDraw (weights : context ⊢ ℝ≥0^[count])
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights)) :
    Interpretation (dual_firstOrderContext environment) (.index [count])
      (RePPL.Distributions.Categorical.code count (scoreWeights weights)) :=
  RePPL.Distributions.Categorical.callInterpretation count
    (scoreWeightsEvidence (environment := environment) dualEvidence)

/-- The score draw at a categorical: the lane drawn at the origin's weights,
held as its own dual, with coefficient jet `(1, dw_i / w_i - dZ / Z)`. -/
@[trust_claim] noncomputable def Generated.categoricalScore (weights : context ⊢ ℝ≥0^[count])
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (totalEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights))) :
    Generated environment (.index [count]) :=
  Generated.drawScore (scoreDraw (environment := environment) weights dualEvidence) (.var .head)
    ⟨_, ValueMeasurable.var (laneContext (count := count) environment) .head⟩ (laneScore weights)
    (laneScoreEvidence (environment := environment) dualEvidence totalEvidence)

/-! #### Reading the generated program -/

omit [NeZero count] in
/-- The sampled weights are the dual weights' primals, read back as
nonnegative reals. -/
theorem scoreWeights_eval {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (dualInput : Env base (dualCtx context)) :
    (scoreWeights weights).eval base
        (scoreWeightsEvidence (environment := environment) dualEvidence).pure dualInput =
      fun lane => NNReal.ofReal
        ((dualValue weights).eval base dualEvidence.pure dualInput lane).1 := by
  funext lane
  show NNReal.ofReal ((laneDuals weights).eval base
    (laneDualsEvidence (environment := environment) dualEvidence).pure (lane, dualInput) lane).1 = _
  rw [weaken_eval (dualValue weights) dualEvidence.pure]

omit [NeZero count] in
/-- The drawn lane's score reads its dual weight and the dual total. -/
theorem laneScore_eval {weights : context ⊢ ℝ≥0^[count]}
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (totalEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights)))
    (dualInput : Env base (dualCtx context)) (lane : Shape.Index [count]) :
    (laneScore weights).eval base
        (laneScoreEvidence (environment := environment) dualEvidence totalEvidence).pure
        (lane, dualInput) =
      sub (div ((dualValue weights).eval base dualEvidence.pure dualInput lane).2
          ((dualValue weights).eval base dualEvidence.pure dualInput lane).1)
        (div ((dualValue (Phrase.reduce .sum .nnreal weights)).eval base totalEvidence.pure
            dualInput).2
          ((dualValue (Phrase.reduce .sum .nnreal weights)).eval base totalEvidence.pure
            dualInput).1) := by
  show sub (div ((laneDuals weights).eval base
        (laneDualsEvidence (environment := environment) dualEvidence).pure (lane, dualInput) lane).2
      ((laneDuals weights).eval base
        (laneDualsEvidence (environment := environment) dualEvidence).pure (lane, dualInput) lane).1)
    (div (((dualValue (Phrase.reduce .sum .nnreal weights)).weaken (.index [count])).eval base
        (laneTotalEvidence (environment := environment) (count := count) totalEvidence).pure
        (lane, dualInput)).2
      (((dualValue (Phrase.reduce .sum .nnreal weights)).weaken (.index [count])).eval base
        (laneTotalEvidence (environment := environment) (count := count) totalEvidence).pure
        (lane, dualInput)).1) = _
  rw [weaken_eval (dualValue weights) dualEvidence.pure,
    weaken_eval (dualValue (Phrase.reduce .sum .nnreal weights)) totalEvidence.pure]

/-! #### The likelihood ratio of a lane -/

/-- The ratio of a lane's moving share against its share at the origin, for a
lane positive at the origin, and the line through one with the lane's score as
slope for a lane that is zero there. -/
noncomputable def laneRatio (weight : Shape.Index [count] → selection.Carrier → selection.Carrier)
    (total : selection.Carrier → selection.Carrier) (score : Shape.Index [count] → selection.Carrier)
    (step : selection.Carrier) (lane : Shape.Index [count]) : selection.Carrier := by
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
    (mul_eq_zero_iff.mp vanished).elim weightNonzero
      (fun inverseZero => totalNonzero (by
        have := mul_inverse_cancel totalNonzero
        rw [inverseZero, mul_zero] at this
        exact absurd this.symm one_ne_zero))
  rw [Related.quotient_slope weight weightSlope totalSlope totalNonzero]
  have scaled : mul (div weight total) (sub (div weightSlope weight) (div totalSlope total)) =
      div (sub weightSlope (mul (div weight total) totalSlope)) total := by
    rw [mul_sub, sub_div, mul_div_assoc (div weight total) totalSlope total]
    congr 1
    rw [div_eq_mul_inverse weight, div_eq_mul_inverse weightSlope weight,
      div_eq_mul_inverse weightSlope total, mul_comm weightSlope (inverse weight),
      ← mul_assoc, mul_assoc weight (inverse total) (inverse weight),
      mul_comm (inverse total) (inverse weight), ← mul_assoc weight (inverse weight),
      mul_inverse_cancel weightNonzero, one_mul, mul_comm]
  rw [← scaled, ← mul_assoc, inverse_mul_cancel shareNonzero, one_mul]

omit [NeZero count] in
/-- A lane's ratio is one at the origin. -/
theorem laneRatio_zero {weight : Shape.Index [count] → selection.Carrier → selection.Carrier}
    {total : selection.Carrier → selection.Carrier} {score : Shape.Index [count] → selection.Carrier}
    (totalPositive : lt zero (total zero)) (lane : Shape.Index [count]) :
    laneRatio weight total score zero lane = base.realLiteral 1 := by
  have unit : base.realLiteral 1 = one := ofRat_one
  rw [unit]
  unfold laneRatio
  split
  · rename_i positive
    exact inverse_mul_cancel (Related.positive_ne_zero (div_positive positive totalPositive))
  · rw [mul_zero, add_zero]

omit [NeZero count] in
/-- A lane's ratio has the lane's score as its derivative at zero. -/
theorem laneRatio_slope {weight : Shape.Index [count] → selection.Carrier → selection.Carrier}
    {total : selection.Carrier → selection.Carrier} {score : Shape.Index [count] → selection.Carrier}
    {lane : Shape.Index [count]} {weightSlope totalSlope : selection.Carrier}
    (weightDifferentiable : HasDerivativeOn side (weight lane) zero weightSlope)
    (totalDifferentiable : HasDerivativeOn side total zero totalSlope)
    (totalPositive : lt zero (total zero))
    (scored : score lane = sub (div weightSlope (weight lane zero)) (div totalSlope (total zero))) :
    HasDerivativeOn side (fun step => laneRatio weight total score step lane) zero (score lane) := by
  classical
  by_cases positive : lt zero (weight lane zero)
  · have same : (fun step => laneRatio weight total score step lane) = fun step =>
        mul (inverse (div (weight lane zero) (total zero)))
          (div (weight lane step) (total step)) :=
      funext fun step => by unfold laneRatio; exact ite_eq_left positive
    rw [same, scored, ← share_slope (Related.positive_ne_zero positive)
      (Related.positive_ne_zero totalPositive)]
    exact hasDerivativeOn_smul _ (hasDerivativeOn_div weightDifferentiable totalDifferentiable
      (Related.positive_ne_zero totalPositive))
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
    (differentiable : ∀ lane, HasDerivativeOn side (fun step => family.integrand step lane) zero
      (slope lane))
    {dominatorValue : selection.Carrier}
    (dominatorIntegral : HasRealIntegral law (fun lane => add (abs (slope lane)) one)
      dominatorValue) :
    HasDominatedDifferenceQuotients family zero side := by
  obtain ⟨radius, radiusPositive, holds⟩ := near_all_balls (fun lane displacement =>
      displacement ≠ zero → le (abs (secant (fun step => family.integrand step lane) zero
        (side.along displacement))) (add (abs (slope lane)) one))
    (indexLanes count).list fun lane _ => by
      obtain ⟨laneRadius, lanePositive, close⟩ := differentiable lane one one_positive
      exact ⟨laneRadius, lanePositive, fun displacement small nonzero =>
        secant_bounded (close displacement nonzero small)⟩
  exact ⟨radius, fun lane => add (abs (slope lane)) one, dominatorValue, radiusPositive,
    dominatorIntegral,
    fun lane => add_nonnegative (abs_nonnegative _) (le_of_lt one_positive),
    fun displacement nonzero small lane =>
      holds displacement small lane ((indexLanes count).enumeration.2 lane) nonzero⟩

/-! #### The rule -/

/-- Where the score rule applies at a categorical, along one curve: the weights
are admissible at the curve's origin, their total is positive there, and every
lane is either positive at the origin or zero near it. -/
def CategoricalSupport (side : Side) (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    (curve : selection.Carrier → Env base context) : Prop :=
  Admissible side weights pure (curve zero) ∧
    lt zero (NNReal.toReal (laneTotal count (weights.eval base pure (curve zero)))) ∧
    ∀ lane, lt zero (NNReal.toReal (weights.eval base pure (curve zero) lane)) ∨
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
@[trust_claim] theorem Sound.categoricalScore (weights : context ⊢ ℝ≥0^[count])
    (sourceEvidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (totalEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights)))
    (loss : Loss context (FirstOrder.index [count]) side)
    (support : AlongRelated (side := side) context loss.domain fun curve _ =>
      CategoricalSupport side weights sourceEvidence.pure curve) :
    Sound (RePPL.Distributions.Categorical.callInterpretation count sourceEvidence)
      (Generated.categoricalScore (environment := environment) weights dualEvidence totalEvidence)
      loss := by
  refine Sound.drawScore _ _ _ _ _ _ loss (fun _ lane => ⟨LocallyConstant.const lane, rfl⟩) ?_
  intro curve dualInput related inside
  obtain ⟨admits, totalPositive, rowsAtZero⟩ := support curve dualInput related inside
  let weightsAt := fun step => weights.eval base sourceEvidence.pure (curve step)
  let weight := fun lane step => NNReal.toReal (weightsAt step lane)
  let total := fun step => NNReal.toReal (laneTotal count (weightsAt step))
  let weightJet := (dualValue weights).eval base dualEvidence.pure dualInput
  let totalJet := (dualValue (Phrase.reduce .sum .nnreal weights)).eval base totalEvidence.pure
    dualInput
  let score := fun lane => (laneScore weights).eval base
    (laneScoreEvidence (environment := environment) dualEvidence totalEvidence).pure
    (lane, dualInput)
  have weightsRelated : Related side (ty% ℝ≥0^[count]) weightsAt weightJet :=
    dualValue_related weights sourceEvidence.pure related admits
  have totalRelated : Related side (ty% ℝ≥0)
      (fun step => (Phrase.reduce .sum .nnreal weights).eval base sourceEvidence.pure (curve step))
      totalJet :=
    dualValue_related (Phrase.reduce .sum .nnreal weights) sourceEvidence.pure related
      ⟨admits, True.intro⟩
  have totalCurve : (fun step => NNReal.toReal
      ((Phrase.reduce .sum .nnreal weights).eval base sourceEvidence.pure (curve step))) = total :=
    funext fun step => congrArg NNReal.toReal
      (Shape.fold_eq_listSum NNReal.additiveLaws (weightsAt step))
  have totalDifferentiable : HasDerivativeOn side total zero totalJet.2 := by
    rw [← totalCurve]
    exact totalRelated.2
  have totalAtZero : total zero = totalJet.1 := by
    rw [← totalCurve]
    exact totalRelated.1
  have scored : ∀ lane, score lane =
      sub (div (weightJet lane).2 (weight lane zero)) (div totalJet.2 (total zero)) := by
    intro lane
    refine (laneScore_eval (environment := environment) dualEvidence totalEvidence dualInput
      lane).trans ?_
    rw [totalAtZero]
    exact congrArg (fun reading => sub (div (weightJet lane).2 reading) (div totalJet.2 totalJet.1))
      (weightsRelated lane).1.symm
  have totalNonzero : ∀ step, lt zero (total step) →
      laneTotal count (weightsAt step) ≠ NNReal.zero := fun step positive vanished => by
    have empty : total step = zero := by
      show NNReal.toReal (laneTotal count (weightsAt step)) = zero
      rw [vanished, NNReal.toReal_zero]
    rw [empty] at positive
    exact lt_irrefl zero positive
  have frozenWeights : (scoreWeights weights).eval base
      (scoreWeightsEvidence (environment := environment) dualEvidence).pure dualInput =
        weightsAt zero := by
    rw [scoreWeights_eval (environment := environment) dualEvidence dualInput]
    funext lane
    rw [← (weightsRelated lane).1]
    exact NNReal.ofReal_toReal _
  have samplerLaw : (scoreDraw (environment := environment) weights dualEvidence).meaning.kernel
      dualInput = Problib.Analysis.categorical (indexLanes count).list (weightsAt zero) := by
    have law := RePPL.Distributions.Categorical.call_law count
      (scoreWeightsEvidence (environment := environment) dualEvidence)
      (scoreDraw (environment := environment) weights dualEvidence)
    simp only [Interpretation.kernel] at law ⊢
    rw [law, Kernel.precomp_apply, frozenWeights]
    exact laneDraw_positive count _ (totalNonzero zero totalPositive)
  let ratio := laneRatio weight total score
  let share := fun lane =>
    NNReal.toReal (NNReal.div (weightsAt zero lane) (laneTotal count (weightsAt zero)))
  let family : IntegralFamily
      ((scoreDraw (environment := environment) weights dualEvidence).meaning.kernel dualInput) :=
    { integrand := fun step lane => mul (loss.value (curve step) lane) (ratio step lane)
      value := fun step => additiveLaws.listSum ((indexLanes count).list.map fun lane =>
        mul (share lane) (mul (loss.value (curve step) lane) (ratio step lane)))
      certified := fun step => by
        rw [samplerLaw]
        exact Problib.Analysis.hasRealIntegral_categorical _ _ _ }
  have ratioSlope : ∀ lane, HasDerivativeOn side (fun step => ratio step lane) zero (score lane) :=
    fun lane => laneRatio_slope (weightsRelated lane).2 totalDifferentiable totalPositive
      (scored lane)
  have lossRelated : ∀ lane : Shape.Index [count], Related side (ty% ℝ)
      (fun step => loss.value (curve step) lane) (loss.dual dualInput lane) :=
    fun lane => loss.related curve dualInput related inside (fun _ => lane) lane
      ⟨LocallyConstant.const lane, rfl⟩
  have rows : NearZeroOn side fun step => ∀ lane ∈ (indexLanes count).list,
      lt zero (weight lane zero) ∨ weightsAt step lane = NNReal.zero := by
    obtain ⟨radius, radiusPositive, holds⟩ := near_all_balls (fun lane displacement =>
        lt zero (weight lane zero) ∨ weightsAt (side.along displacement) lane = NNReal.zero)
      (indexLanes count).list fun lane _ => by
        rcases rowsAtZero lane with positive | vanishing
        · exact ⟨one, one_positive, fun _ _ => .inl positive⟩
        · obtain ⟨laneRadius, lanePositive, laneHolds⟩ := vanishing
          exact ⟨laneRadius, lanePositive, fun displacement small =>
            .inr (laneHolds displacement small)⟩
    exact ⟨radius, radiusPositive, fun displacement small => holds displacement small⟩
  refine ⟨ratio, family, fun _ _ => rfl, ?_, fun _ => laneRatio_zero totalPositive _,
    ratioSlope, ?_⟩
  · refine (rows.and (positive_near totalDifferentiable totalPositive)).mono
      fun step ⟨rowsAt, totalAt⟩ => ?_
    have law := RePPL.Distributions.Categorical.call_law count sourceEvidence
      (RePPL.Distributions.Categorical.callInterpretation count sourceEvidence)
    simp only [Interpretation.kernel] at law ⊢
    rw [law, Kernel.precomp_apply, laneDraw_positive count _ (totalNonzero step totalAt)]
    have sourceIntegral := Problib.Analysis.hasRealIntegral_categorical (indexLanes count).list
      (weightsAt step) (loss.value (curve step))
    suffices same : family.value step = additiveLaws.listSum ((indexLanes count).list.map
        fun lane => mul (NNReal.toReal (NNReal.div (weightsAt step lane)
          (laneTotal count (weightsAt step)))) (loss.value (curve step) lane)) by
      rw [same]
      exact sourceIntegral
    refine congrArg additiveLaws.listSum (List.map_congr_left fun lane member => ?_)
    rcases rowsAtZero lane with positive | vanishing
    · have ratioAt : ratio step lane = mul (inverse (div (weight lane zero) (total zero)))
          (div (weight lane step) (total step)) := by
        show laneRatio weight total score step lane = _
        unfold laneRatio
        exact ite_eq_left positive
      have shareNonzero : div (weight lane zero) (total zero) ≠ zero :=
        Related.positive_ne_zero (div_positive positive totalPositive)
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
        mul (share lane) (add (abs (add (mul (loss.dual dualInput lane).2 (ratio zero lane))
          (mul (loss.value (curve zero) lane) (score lane)))) one)))
      (by
        rw [samplerLaw]
        exact Problib.Analysis.hasRealIntegral_categorical _ _ _)

end Categorical

end RePPL.Ag.Continuous.ADEV
