module

public import RePPL.Ch.Surface

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.AlarmDerivative.Code

open RePPL

open Ch Ch.Syntax.Type.Domain

def probabilityDerivative (hit falseAlarm : RatIn .nonneg) (value : Rat) : Rat :=
  let mass := (1 - value) * falseAlarm.val + value * hit.val
  hit.val * falseAlarm.val / (mass * mass)

section Code

variable (hit falseAlarm : RatIn .nonneg)

ch def probabilityDerivativeCode : ℝ → ℝ := fun (p : ℝ) =>
  let mass := (1 - p) * falseAlarm.val + p * hit.val
  match toNonzero? mass² with
  | inl _none => 0
  | inr square => hit.val * falseAlarm.val / square

end Code

end Examples.Studies.AlarmDerivative.Code
