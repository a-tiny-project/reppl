import RePPL.Ch.Semantics.Uniform
import Problib.Real.Grind
import Trust.Claim

/-! # The error function

`erf x = 2 Φ(x √2) - 1`, a value function over the row `normalCdf`, with its
`eval` equation. Its value `erfValue` is odd (`erfValue_neg`) and zero at zero
(`erfValue_zero`), both from Φ's reflection `Φ(-x) = 1 - Φ(x)`.

`erf` passes through a probability, which carries no tangent, so ADEV asks its
operand to be steady, as it asks of `normalCdf`. A gradient through the
Gaussian tail goes through `logNormalCdf` instead.
-/

set_option autoImplicit false

namespace RePPL.Functions

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Real Problib.Real.Construction
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add sub neg mul zero one selection)
open Problib.Analysis.Gaussian (cdf cdf_neg cdf_zero)

/-- `√2` as a real: the root of the positive literal two. -/
def sqrtTwo {c : Ctx} : Val c .real :=
  .positiveToReal (.positiveSqrt (.positive ⟨2, by decide⟩))

/-- `erf x = 2 Φ(x √2) - 1`. -/
def erfOf {c : Ctx} (x : Val c .real) : Val c .real :=
  .realSub (.realMul (.real 2) (.intervalToReal (.normalCdf (.realMul x sqrtTwo)))) (.real 1)

/-- `√2`, the value `sqrtTwo` computes. -/
noncomputable def rootTwo : Carrier :=
  (Problib.Analysis.sqrt (NNReal.ofReal (selection.ofRat 2))).val

/-- The value `erfOf` computes. -/
noncomputable def erfValue (x : Carrier) : Carrier :=
  sub (mul (selection.ofRat 2) (cdf (mul x rootTwo))) (selection.ofRat 1)

@[trust_claim] theorem erfOf_eval {c : Ctx} (x : Val c .real) (pure : Pure (erfOf x))
    (xPure : Pure x) (env : Env base c) :
    (erfOf x).eval base pure env = erfValue (x.eval base xPure env) :=
  rfl

/-- `erf` is odd. -/
@[trust_claim] theorem erfValue_neg (x : Carrier) : erfValue (neg x) = neg (erfValue x) := by
  unfold erfValue
  rw [Dedekind.neg_mul, cdf_neg]
  real_grind

/-- `erf 0 = 0`. -/
@[trust_claim] theorem erfValue_zero : erfValue zero = zero := by
  unfold erfValue
  rw [Dedekind.zero_mul, cdf_zero]
  unfold Problib.Analysis.Real.half Problib.Analysis.Real.two
  real_grind

end RePPL.Functions
