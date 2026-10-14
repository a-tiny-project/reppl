import RePPL.Ch.Semantics.Carrier
import Problib.Analysis.Exponential
import Problib.Analysis.Logarithm.Basic
import Problib.Analysis.Sqrt
import Problib.Analysis.Pi
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- Exact real meanings of deterministic library calls. Logarithm is zero
on nonpositive inputs, square root is zero on negative inputs, and π is the
constant function at the Gaussian-integral π of Problib. -/
noncomputable def realFunction : RealFunction → Carrier → Carrier
  | .exp => Problib.Analysis.exp
  | .log => Problib.Analysis.Logarithm.logIntegral
  | .sqrt => fun value => (Problib.Analysis.sqrt (NNReal.ofReal value)).val
  | .pi => fun _ => Problib.Analysis.pi

/-- The positive exponential row reads the number the library call `exp`
returns. -/
@[trust_claim] theorem expPositive_val (value : Carrier) :
    (base.expPositive value).val = realFunction .exp value :=
  rfl

/-- The constant π reads the number the library call `π` returns at every
operand. -/
@[trust_claim] theorem positivePi_val (value : Carrier) : base.positivePi.val = realFunction .pi value :=
  rfl

/-- Each library call is globally measurable, including its totalized domain. -/
@[trust_claim] theorem realFunction_measurable (function : RealFunction) :
    MeasurableMap borel borel (realFunction function) := by
  cases function with
  | exp => exact Problib.Analysis.exp_measurable
  | log => exact Problib.Analysis.Logarithm.log_measurable
  | sqrt =>
      exact monotone_measurable (fun _ _ bound =>
        Problib.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
  | pi => exact MeasurableMap.constant _ _ _

/-- The constant call is π at every operand. -/
@[trust_claim] theorem realFunction_pi (value : Carrier) : realFunction .pi value = Problib.Analysis.pi :=
  rfl

/-- The log extension used by compiled code is the exact source convention. -/
@[trust_claim] theorem realFunction_log_nonpositive (value : Carrier) (nonpositive : le value zero) :
    realFunction .log value = zero :=
  Problib.Analysis.Logarithm.log_of_nonpositive value nonpositive

/-- Clipping to nonnegative reals makes square root zero on the excluded ray. -/
@[trust_claim] theorem realFunction_sqrt_nonpositive (value : Carrier) (nonpositive : le value zero) :
    realFunction .sqrt value = zero := by
  change (Problib.Analysis.sqrt (NNReal.ofReal value)).val = zero
  rw [NNReal.ofReal_eq_zero_iff.mpr nonpositive, Problib.Analysis.sqrt_zero]
  rfl

end RePPL.Ch.Semantics
