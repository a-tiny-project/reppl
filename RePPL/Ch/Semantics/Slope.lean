import RePPL.Ch.Semantics.Analytic
import Problib.Analysis.Exponential.Derivative
import Problib.Analysis.Logarithm.Derivative
import Trust.Claim

/-! # Slopes of library calls

The derivative of each library call, where the call is differentiable, and the
continuity of that derivative there. ADEV's generated tangent multiplies by the
slope, and a Jacobian request of a registered bijection integrates it through
Problib's change of variables, which needs it continuous.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Real Problib.Analysis.Real
open Problib.Real.Construction.Dedekind

/-- The derivative of each library call, as its generated tangent computes it. -/
noncomputable def realFnSlope : RealFunction → selection.Carrier → selection.Carrier
  | .exp, point => realFunction .exp point
  | .log, point => inverse point
  | .sqrt, point => inverse (mul (base.realLiteral 2) (realFunction .sqrt point))
  | .pi, _ => zero

/-- Where each library call is differentiable with the slope its tangent uses:
everywhere for exp and π, at positive points for log and √. It is `True` at exp
and π, so `derive` closes their smoothness premise by computation. -/
@[trust_claim] def RealFunction.Smooth : RealFunction → selection.Carrier → Prop
  | .exp, _ => True
  | .log, point => lt zero point
  | .sqrt, point => lt zero point
  | .pi, _ => True

/-- Each library call is differentiable wherever it is smooth, with the slope its
generated tangent uses. -/
@[trust_claim] theorem real_fn_hasDerivative {function : RealFunction} {point : selection.Carrier}
    (smooth : RealFunction.Smooth function point) :
    HasDerivative (realFunction function) point (realFnSlope function point) := by
  cases function with
  | exp => exact Problib.Analysis.hasDerivative_exp point
  | log => exact Problib.Analysis.Logarithm.hasDerivative_log smooth
  | sqrt =>
      show HasDerivative _ point (inverse (mul (selection.ofRat 2) (realFunction .sqrt point)))
      rw [← one_add_one]
      exact Problib.Analysis.sqrt_hasDerivative point smooth
  | pi => exact hasDerivative_const Problib.Analysis.pi point

/-- Each library call's slope is continuous wherever the call is smooth. -/
@[trust_claim] theorem realFnSlope_continuous {function : RealFunction} {point : selection.Carrier}
    (smooth : RealFunction.Smooth function point) :
    Approaches (fun displacement => realFnSlope function (add point displacement))
      (realFnSlope function point) := by
  have shifted : Approaches (fun displacement => add point displacement) point := by
    have sum := approaches_add (approaches_const point) approaches_displacement
    rwa [add_zero] at sum
  cases function with
  | exp => exact hasDerivative_continuous (real_fn_hasDerivative (function := .exp) trivial)
  | log => exact approaches_inverse shifted (nonzero_of_positive smooth)
  | sqrt =>
      have twice : lt zero (base.realLiteral 2) := by
        show lt zero (selection.ofRat 2)
        rw [← one_add_one]
        exact add_positive one_positive one_positive
      exact approaches_inverse
        (approaches_mul (approaches_const _)
          (hasDerivative_continuous (real_fn_hasDerivative (function := .sqrt) smooth)))
        (nonzero_of_positive (mul_positive twice (sqrt_ofReal_positive point smooth)))
  | pi => exact approaches_const zero

end RePPL.Ch.Semantics
