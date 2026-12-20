module

public import Probability.Discrete
public import RePPL.Ch.Syntax.Type.Domain
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The table of a uniform threshold

A flip compares a Uniform draw with an interval literal, and it holds with the
literal's own probability. The literal is a rational the program wrote, so the
flip's table has rational weights: the literal and its complement. The
semantics proves the continuous law of the flip equal to this table, and every
evaluator reads a flip through it.
-/

set_option autoImplicit false

namespace RePPL.Ch

open Probability.Discrete

namespace Carrier.Threshold

def thresholdComplement (literal : Syntax.Type.Domain.RatIn .unitInterval) : NNRat :=
  NNRat.ofRat (1 - literal.val)
    ((Rat.le_iff_sub_nonneg literal.val 1).mp
      (Syntax.Type.Domain.holdsRat_unitInterval literal.property).2)

def thresholdValue (literal : Syntax.Type.Domain.RatIn .unitInterval) : NNRat :=
  NNRat.ofRat literal.val (Syntax.Type.Domain.holdsRat_unitInterval literal.property).1

@[trust_claim] theorem thresholdComplement_add (literal : Syntax.Type.Domain.RatIn .unitInterval) :
    thresholdComplement literal + thresholdValue literal = 1 := by
  apply NNRat.ext
  exact Rat.sub_add_cancel

def thresholdMeasure (literal : Syntax.Type.Domain.RatIn .unitInterval) : FiniteMeasure Bool :=
  ⟨[(false, thresholdComplement literal), (true, thresholdValue literal)]⟩

@[trust_claim] theorem thresholdMeasure_total (literal : Syntax.Type.Domain.RatIn .unitInterval) :
    (thresholdMeasure literal).total = 1 := by
  change thresholdComplement literal + (thresholdValue literal + 0) = 1
  rw [NNRat.add_zero]
  exact thresholdComplement_add literal

end Carrier.Threshold

end RePPL.Ch

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
