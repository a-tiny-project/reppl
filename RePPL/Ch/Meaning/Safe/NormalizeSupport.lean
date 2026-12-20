module

public import RePPL.Ch.Meaning.Safe.Normalize
public import Probability.Measure.Additive.AbsoluteContinuity
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.NormalizeSupport

open Probability Probability.Measure Probability.Real Probability.QuasiBorel

@[trust_claim] theorem normalizeOk_absolutelyContinuous {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.normalizeOk body) Set.univ) (bodySafe : Safe body Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Measure.AbsolutelyContinuous
      (Meaning.meaning (Syntax.Core.Code.normalizeOk body) safe input).val
      (Meaning.meaning body bodySafe input).val := by
  classical
  intro set measurable null
  by_cases zero : (Meaning.meaning body bodySafe input).val Set.univ = ENNReal.zero
  · rw [Normalize.normalizeOk_zeroMass body safe bodySafe input zero]
    exact Measure.zero_apply _
  by_cases infinite : (Meaning.meaning body bodySafe input).val Set.univ = ENNReal.top
  · rw [Normalize.normalizeOk_infiniteMass body safe bodySafe input infinite]
    exact Measure.zero_apply _
  have ready : Measure.IsNormalizable (Meaning.meaning body bodySafe input).val :=
    ⟨⟨ENNReal.finite_iff_ne_top.mpr infinite⟩, zero⟩
  rw [Normalize.normalizeOk_normalized body safe bodySafe input ready, Measure.normalize_def]
  rw [Measure.smul_apply_measurable _ _ (show (Space.Types.space result).toMeasurable.Measurable set from measurable), null, ENNReal.mul_zero]

namespace FirstOrderInterpretation

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_normalizeOk_absolutelyContinuous
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {body : Syntax.Core.Code context .sfin ty}
    (normalized : FirstOrder.FirstOrderInterpretation environment result
      (Syntax.Core.Code.normalizeOk body))
    (source : FirstOrder.FirstOrderInterpretation environment result body)
    (input : Syntax.Core.Env Carrier.Base.base context) :
    Measure.AbsolutelyContinuous (normalized.kernel input) (source.kernel input) := by
  rw [FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq,
    FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq]
  exact Measure.AbsolutelyContinuous.map
    (normalizeOk_absolutelyContinuous body normalized.safe source.safe
      (FirstOrder.Values.ofAtomicEnvironmentHom environment input))
    (Space.Comparison.toAtomic result) (FirstOrder.Values.toAtomic_measurable result)

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Safe.NormalizeSupport
