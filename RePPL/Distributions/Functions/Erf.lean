module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The error function

`erf x = 2 Φ(x √2) - 1`, a value function over the row `normalCdf`, with its
`eval` equation. Its value `erfValue` is odd (`erfValue_neg`) and zero at zero
(`erfValue_zero`), both from Φ's reflection `Φ(-x) = 1 - Φ(x)`.

`erf` passes through a probability, which carries no tangent, so ADEV asks its
operand to be steady, as it asks of `normalCdf`. A gradient through the
Gaussian tail goes through `logNormalCdf` instead.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.Erf

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add sub neg mul zero one selection)
open Probability.Analysis.Gaussian (cdf cdf_neg cdf_zero)

/-- `√2` as a real: the root of the positive literal two. -/
def sqrtTwo {c : Ctx} : Val c (.real .all) := ch% toReal (sqrt (2 : ℝ>0))

/-- `erf x = 2 Φ(x √2) - 1`. -/
def erfOf {c : Ctx} (x : Val c (.real .all)) : Val c (.real .all) :=
  ch% 2 * toReal (normalCdf (x * sqrtTwo)) - 1

/-- `√2`, the value `sqrtTwo` computes. -/
noncomputable def rootTwo : Carrier :=
  (Probability.Analysis.sqrt (NNReal.ofReal (selection.ofRat 2))).val

/-- The value `erfOf` computes. -/
noncomputable def erfValue (x : Carrier) : Carrier :=
  sub (mul (selection.ofRat 2) (cdf (mul x rootTwo))) (selection.ofRat 1)

@[trust_claim] theorem erfOf_eval {c : Ctx} (x : Val c (.real .all)) (pure : Pure (erfOf x))
    (xPure : Pure x) (env : Env base c) :
    ((erfOf x).eval base pure env).val = erfValue (x.eval base xPure env).val := by
  simp only [erfOf, sqrtTwo, phrase_eval] <;> rfl

/-- `erf` is odd. -/
@[trust_claim] theorem erfValue_neg (x : Carrier) : erfValue (neg x) = neg (erfValue x) := by
  unfold erfValue
  rw [Dedekind.neg_mul, cdf_neg]
  real_grind

/-- `erf 0 = 0`. -/
@[trust_claim] theorem erfValue_zero : erfValue zero = zero := by
  unfold erfValue
  rw [Dedekind.zero_mul, cdf_zero]
  unfold Probability.Analysis.Real.half Probability.Analysis.Real.two
  real_grind

end RePPL.Distributions.Functions.Erf

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
