import Problib.Probability
import RePPL.Ch.Syntax
import Trust.Claim

/-! # The table of a uniform threshold

A flip compares a Uniform draw with an interval literal, and it holds with the
literal's own probability. The literal is a rational the program wrote, so the
flip's table has rational weights: the literal and its complement. The
semantics proves the continuous law of the flip equal to this table, and every
evaluator reads a flip through it.
-/

set_option autoImplicit false

namespace RePPL.Ch

open Problib.Probability

namespace Finite

/-- Exact complement the evaluator gives a uniform threshold. -/
def IntervalLiteral.complement (literal : IntervalLiteral) : NNRat :=
  NNRat.ofRat (1 - (literal.value : Rat))
    ((Rat.le_iff_sub_nonneg (literal.value : Rat) 1).mp literal.at_most_one)

@[trust_claim] theorem IntervalLiteral.complement_add (literal : IntervalLiteral) :
    IntervalLiteral.complement literal + literal.value = 1 := by
  apply NNRat.ext
  exact Rat.sub_add_cancel

/-- The exact Boolean table induced by thresholding a uniform source. -/
def thresholdMeasure (literal : IntervalLiteral) : FiniteMeasure Bool :=
  ⟨[(false, IntervalLiteral.complement literal), (true, literal.value)]⟩

@[trust_claim] theorem thresholdMeasure_total (literal : IntervalLiteral) :
    (thresholdMeasure literal).total = 1 := by
  change IntervalLiteral.complement literal + (literal.value + 0) = 1
  rw [NNRat.add_zero]
  exact IntervalLiteral.complement_add literal

end Finite

end RePPL.Ch
