module
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Distributions.Gamma.BoostKernel
meta import Trust.Claim

@[expose] public section

/-! The canonical Gamma source is safe at every positive shape and rate.
Its reading is the Gamma kernel, and a pure call substitutes its actual
arguments into that reading. Registration stays beside these value laws. -/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Law

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-- The sampler's meaning at a shape and rate is the Gamma law there. -/
@[trust_claim] theorem gamma_law (safe : Safe Code.gamma Set.univ)
    (input : (Space.Types.environment [.real .positive, .real .positive]).Carrier) :
    Safe.Meaning.meaning Code.gamma safe input = Code.value input := by
  apply FirstOrder.Values.lawMeasure_injective .prob (FirstOrder.real .positive)
  let g : Safe.FirstOrder.FirstOrderInterpretation Code.gammaEnvironment (.real .positive)
      Code.gamma := ⟨safe⟩
  have read := Safe.FirstOrder.FirstOrderInterpretation.kernel_apply g
    (FirstOrder.Values.toAtomicEnvironment Code.gammaEnvironment input)
  rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have valueRead : FirstOrder.Values.lawMeasure .prob (FirstOrder.real .positive)
        (Code.value input) =
      Code.kernel (FirstOrder.Values.toAtomicEnvironment Code.gammaEnvironment input) := by
    refine Eq.trans ?_ (Code.value_toGiry input)
    show (QuasiBorel.Probability.StandardBorel.toGiry _
        (QuasiBorel.Probability.map (Space.Comparison.toAtomic (FirstOrder.real .positive))
          (Code.value input))).val = _
    rw [show Space.Comparison.toAtomic (FirstOrder.real .positive) = QuasiBorel.Hom.identity _
        from QuasiBorel.Hom.ext fun _ => rfl,
      QuasiBorel.Probability.map_id]
    rfl
  rw [valueRead]
  generalize FirstOrder.Values.toAtomicEnvironment Code.gammaEnvironment input = point
  obtain ⟨rate, shape, ⟨⟩⟩ := point
  exact BoostKernel.gamma_kernel_raw g rate shape

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `gamma shape rate` elaborates to. -/
abbrev callSubstitution (shape rate : context ⊢ ℝ>0) :
    RePPL.Ch.Syntax.Binding.Substitution [.real .positive, .real .positive] context :=
  (Assignment.cons rate (Assignment.cons shape Assignment.nil)).substitution

/-- Each entry of a call's substitution is pure where the arguments are. -/
theorem callSubstitution_pure {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape)
    (ratePure : Pure rate) :
    ∀ {ty : Ty} (boundVar : Var [.real .positive, .real .positive] ty),
      Pure (callSubstitution shape rate boundVar)
  | _, .head => ratePure
  | _, .tail .head => shapePure

/-- A call's substitution reads the rate above the shape. -/
theorem callSubstitution_eval {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape)
    (ratePure : Pure rate) (input : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (callSubstitution shape rate)
        (callSubstitution_pure shapePure ratePure) input =
      (rate.eval base ratePure input, (shape.eval base shapePure input, ())) := rfl

/-- A call's first-order kernel is the Gamma law at the call's shape and rate. -/
@[trust_claim] theorem gamma_call_kernel {environment : FirstOrderContext context}
    {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape) (ratePure : Pure rate)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment (.real .positive)
      (Code.gamma.subst (callSubstitution shape rate)))
    (input : Env base context) :
    meaning.kernel input =
      Code.kernel (rate.eval base ratePure input, (shape.eval base shapePure input, ())) := by
  let source : Safe.FirstOrder.FirstOrderInterpretation Code.gammaEnvironment (.real .positive)
      Code.gamma := ⟨Boost.gamma_safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply meaning source
      (callSubstitution_pure shapePure ratePure)
      (fun boundVar => Safe.of_pure (callSubstitution_pure shapePure ratePure boundVar) Set.univ),
    callSubstitution_eval]
  exact BoostKernel.gamma_kernel_raw source _ _

variable {environment : FirstOrderContext context}

/-- Reading a call's arguments is measurable. -/
theorem callArguments_measurable {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment (.real .positive) shape)
    (rateEvidence : ValueEvidence environment (.real .positive) rate) :
    MeasurableMap environment.space Code.gammaEnvironment.space (fun input =>
      (rate.eval base rateEvidence.pure input, (shape.eval base shapeEvidence.pure input, ()))) :=
  Space.pair_measurable rateEvidence.measurable
    (Space.pair_measurable shapeEvidence.measurable (MeasurableMap.constant _ _ ()))

/-- The kernel of a call at every first-order reading, precomposed with
its arguments. -/
@[trust_claim] theorem gamma_call_law {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment (.real .positive) shape)
    (rateEvidence : ValueEvidence environment (.real .positive) rate)
    (interpretation : Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .positive : FirstOrder (ty% ℝ>0)) (Code.gamma.subst (callSubstitution shape rate))) :
    interpretation.kernel =
      Code.kernel.precomp _ (callArguments_measurable shapeEvidence rateEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.kernel input = _
  rw [gamma_call_kernel shapeEvidence.pure rateEvidence.pure]
  rfl

end Call

end RePPL.Distributions.Gamma.Law
