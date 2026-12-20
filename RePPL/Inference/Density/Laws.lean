module
public import RePPL.Ch.Meaning.Safe.Normalize
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Core

import RePPL.Inference.Density.Registry
import RePPL.Inference.Density.LawAttr
public import RePPL.Ch.Meaning.Reading.DerivedRead
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! The canonical kernel equations and scalar normal forms used by
`churchSimp`. Each reading observes the existing higher-order law. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Laws

/-- Grade inclusion keeps a probability law normalizable. -/
@[church, trust_claim] theorem lift_normalizable {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} {environment : Ch.Carrier.Space.FirstOrderContext context}
    {result : Ch.Syntax.FirstOrder ty} {source : context ⊢ Prob ty}
    (reading : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source.lift)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    Probability.Measure.Measure.IsNormalizable (reading.kernel input) := by
  rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_lift_apply]
  exact (Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isProbability
    ⟨reading.safe.lift_body⟩ input).to_normalizable

/-- Returning the bound variable leaves the source's kernel, so a request at
`let x ← draw; return x` reads `draw`. -/
@[church, trust_claim] theorem bind_return_rewrite {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} {grade : Ch.Syntax.Type.Grade}
    (environment : Ch.Carrier.Space.FirstOrderContext context) (result : Ch.Syntax.FirstOrder ty)
    {draw : Ch.Syntax.Core.Code context grade ty}
    (drawInterpretation : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      draw)
    (interpretation : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Ch.Syntax.Core.Code.bind draw (Ch.Syntax.Core.Code.ret (.var .head)))) :
    interpretation.kernel = drawInterpretation.kernel := by
  have pure : Ch.Syntax.Core.Pure
      (Ch.Syntax.Core.Val.var .head : Ch.Syntax.Core.Val (ty :: context) ty) := result.total
  refine Probability.Measure.Kernel.ext fun input => ?_
  have measured : Probability.Measure.MeasurableMap result.space result.space (fun point =>
    (Ch.Syntax.Core.Val.var .head : Ch.Syntax.Core.Val (ty :: context) ty).eval Ch.Carrier.Base.base
      pure (point, input)) :=
    Probability.Measure.MeasurableMap.comp
      (Ch.Meaning.Measurable.Evidence.valueMeasurable
        (Ch.Carrier.Space.FirstOrderContext.cons result environment) result _ pure)
      (Probability.Measure.Space.pair_measurable (Probability.Measure.MeasurableMap.identity _)
        (Probability.Measure.MeasurableMap.constant _ _ input))
  refine (Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret result pure
      interpretation (Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pure) input
      measured).trans
    ?_
  rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr
      (interpretation.source (a := result)) drawInterpretation rfl]
  refine (Probability.Measure.Measure.map_congr_function _ measured
      (Probability.Measure.MeasurableMap.identity result.space)
      (funext fun point => by simp only [phrase_eval, Ch.Syntax.Core.Var.get])).trans
    ?_
  exact Probability.Measure.Measure.map_id _

/-- `uniform_threshold` on `realSpace .unitInterval`, the carrier a first-order reading of a unit-interval
draw produces, at the rational the comparison reads. The literal's membership is a side condition, since
reading a literal's value drops its proof. -/
@[trust_claim] theorem uniform_threshold_reading (value : Rat)
    (holds : Ch.Syntax.Type.Domain.unitInterval.HoldsRat value = true) :
    @Probability.Measure.Measure.map (Ch.Carrier.Base.base.Refined .unitInterval) Bool
        (Ch.Carrier.Space.realSpace .unitInterval) (Probability.Measure.Space.discrete Bool)
        Probability.Measure.Real.uniform01
        (fun point : Ch.Carrier.Base.base.Refined .unitInterval =>
          Ch.Carrier.Base.base.lt point.val (Ch.Carrier.Base.base.rat value))
        (Ch.Carrier.Uniform.threshold_measurable ⟨value, holds⟩) =
      (Ch.Carrier.Threshold.thresholdMeasure ⟨value, holds⟩).toMeasure
        (Probability.Measure.Space.discrete Bool) :=
  Ch.Carrier.Uniform.uniform_threshold ⟨value, holds⟩

/-- `nnrealLiteral_finite` at the pair `LiteralForm.denote` unfolds a nonnegative
literal to, the form the literal takes once the set has rewritten it. -/
@[trust_claim] theorem nnrealLiteral_finite_unfolded
    (literal : Ch.Syntax.Type.Domain.RatIn .nonneg) :
    Probability.Real.ENNReal.finite (⟨Ch.Carrier.Base.base.rat literal.val,
        Ch.Carrier.Base.base.rat_mem literal.property⟩ : Ch.Carrier.Base.base.Refined .nonneg) =
      literal.toNNRat.toENNReal :=
  Ch.Carrier.Space.nnrealLiteral_finite literal

/-- A point mass's mean weight on the nonnegative line is the weight at the point. -/
@[trust_claim] theorem lintegral_dirac_weight (value : Ch.Carrier.Base.base.Refined .nonneg) :
    Probability.Measure.lintegral
        (Probability.Measure.Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) value)
        (fun weight => Probability.Real.ENNReal.finite weight) =
      Probability.Real.ENNReal.finite value :=
  Probability.Measure.lintegral_dirac _ _
    (Ch.Carrier.Space.ennreal_of_nnreal_measurable (Probability.Measure.MeasurableMap.identity _))

attribute [church_law]
  Ch.Carrier.Space.denote_unit Ch.Carrier.Space.denote_bool Ch.Carrier.Space.denote_atom Ch.Carrier.Space.denote_nat Ch.Carrier.Space.denote_real Ch.Carrier.Space.denote_nnreal Ch.Carrier.Space.denote_unitInterval Ch.Carrier.Space.denote_index
  RePPL.Ch.Syntax.Core.LiteralForm.denote RePPL.Ch.Syntax.Core.BinaryOp.eval nnrealLiteral_finite_unfolded
  Ch.Syntax.FirstOrder.unit_space Ch.Syntax.FirstOrder.bool_space Ch.Syntax.FirstOrder.atom_space Ch.Syntax.FirstOrder.nat_space
  Ch.Syntax.FirstOrder.real_space Ch.Syntax.FirstOrder.nnreal_space Ch.Syntax.FirstOrder.unitInterval_space Ch.Syntax.FirstOrder.index_space

end RePPL.Inference.Density.Laws

attribute [church_law]
  RePPL.Ch.Syntax.Core.Var.get
  RePPL.Ch.Surface.Derived.Memo.FiniteKey.memo_expands RePPL.Ch.Surface.Derived.Memo.FiniteKey.read RePPL.Ch.Surface.Derived.Memo.FiniteKey.read_shared
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_lift_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply
  Probability.Measure.Measure.withDensity_const

attribute [church_law 1100]
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_unary_eval
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_nullary_eval
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_exp_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_pi_apply

attribute [church_law 1100]
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_unary_bind
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_exp_bind
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_pi_bind
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promoteNormalizeOk_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_score_ret_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniformReal_apply
  RePPL.Ch.Carrier.Uniform.uniform_threshold
  RePPL.Inference.Density.Laws.uniform_threshold_reading
  Probability.Measure.Measure.map_id
