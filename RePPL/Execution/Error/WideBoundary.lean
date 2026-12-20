module

public import RePPL.Execution.Error.CombineTrees
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.WideBoundary

open RePPL.Choir.Binary64

@[trust_claim] theorem finite_below_overflow {value : Rat} (finite : Polar.FiniteValue value) :
    value < 2 ^ 1024 := by
  have h := Format.FloatSpec.finite_below_overflow (spec := .binary64) finite
  have eq : Format.FloatSpec.binary64.overflowThreshold = (2 : Rat) ^ 1024 := by
    unfold Format.FloatSpec.overflowThreshold Format.FloatSpec.binary64
    exact Format.power_ofNat 1024
  rwa [eq] at h

@[trust_claim] theorem no_exact_scalar_overflow (bits : UInt64) :
    Word.meaning bits ≠ .finite ((2 : Rat) ^ 1024) := by
  intro decoded
  exact Rat.lt_irrefl (finite_below_overflow (Word.finite_value decoded))

@[trust_claim] theorem no_exact_format_overflow (fmt : Format.IEEEFormat) (raw : Nat) :
    Word.meaningOf fmt raw ≠ .finite fmt.toFloatSpec.overflowThreshold := by
  intro decoded
  exact Rat.lt_irrefl
    (Format.FloatSpec.finite_below_overflow (Word.meaningOf_finite_value fmt decoded))

end RePPL.Execution.Error.WideBoundary
