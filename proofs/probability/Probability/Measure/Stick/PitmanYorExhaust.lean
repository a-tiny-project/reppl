module
import Probability.Real.Grind

public import Probability.Measure.Stick.Beta
public import Probability.Measure.Stick.Exhaust

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

noncomputable section

private theorem ofRat_natCast (index : Nat) : selection.ofRat (index : Rat) = (index : C) := by
  induction index with
  | zero => rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, Probability.Real.Grind.zero_eq]; grind
  | succ index induction =>
      rw [Rat.natCast_add, ofRat_add, induction,
        show ((1 : Nat) : Rat) = 1 from rfl, ofRat_one, Probability.Real.Grind.one_eq,
        Probability.Real.Grind.add_eq]
      grind

theorem pitmanYor_denominator_positive {theta discount : C}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) (index : Nat) :
    lt zero (add (add theta one) (mul (selection.ofRat (index : Rat)) discount)) := by
  rw [← pitmanYor_shape_sum]
  exact add_positive (sub_positive_iff.mpr discountBelowOne)
    (pitmanYor_second_positive discountNonnegative thetaAdmissible index)

theorem expectedStop_pitmanYor {theta discount : C}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) (index : Nat) :
    expectedStop unitBreak (pitmanYorLaws theta discount) index =
      div (sub one discount)
        (add (add theta one) (mul (selection.ofRat (index : Rat)) discount)) := by
  rw [expectedStop, stickMoment_pitmanYor_take discountNonnegative discountBelowOne thetaAdmissible,
    ENNReal.toReal_ofReal]
  exact div_nonnegative (sub_nonnegative discountBelowOne.left)
    (pitmanYor_denominator_positive discountNonnegative discountBelowOne thetaAdmissible index).left

theorem pitmanYor_harmonic_scale_positive {theta discount : C}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) :
    0 < (1 - discount) / (theta + 1 + discount) := by
  have positive := pitmanYor_denominator_positive discountNonnegative discountBelowOne thetaAdmissible 1
  have first : lt zero (sub one discount) := sub_positive_iff.mpr discountBelowOne
  have second : lt zero (theta + 1 + discount) := by real_grind
  simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.one_eq,
    Probability.Real.Grind.sub_eq, Probability.Real.Grind.div_eq, Probability.Real.Grind.lt_eq] using
    div_positive first second

theorem pitmanYor_expectedStop_harmonic {theta discount : C}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) (index : Nat) :
    (1 - discount) / (theta + 1 + discount) * Exhaustion.reciprocal index ≤
      expectedStop unitBreak (pitmanYorLaws theta discount) index := by
  rw [expectedStop_pitmanYor discountNonnegative discountBelowOne thetaAdmissible]
  rw [ofRat_natCast]
  simp only [Probability.Real.Grind.one_eq, Probability.Real.Grind.sub_eq,
    Probability.Real.Grind.add_eq, Probability.Real.Grind.mul_eq, Probability.Real.Grind.div_eq]
  change _ ≤ (1 - discount) / (theta + 1 + (index : C) * discount)
  have denominatorPositive :=
    pitmanYor_denominator_positive discountNonnegative discountBelowOne thetaAdmissible index
  have baseline := pitmanYor_denominator_positive discountNonnegative discountBelowOne thetaAdmissible 0
  rw [ofRat_natCast] at denominatorPositive
  have firstPositive : (0 : C) < 1 - discount := by real_grind
  have basePositive : (0 : C) < theta + 1 := by real_grind
  have natNonnegative : (0 : C) ≤ (index : C) := Lean.Grind.OrderedRing.natCast_nonneg
  have gap := Lean.Grind.OrderedRing.mul_nonneg natNonnegative
    (show (0 : C) ≤ theta + 1 by grind)
  have denominatorBound : le (theta + 1 + (index : C) * discount)
      ((theta + 1 + discount) * ((index : C) + 1)) := by real_grind
  have denominatorPositive' : lt zero (theta + 1 + (index : C) * discount) := by
    simpa only [Probability.Real.Grind.one_eq, Probability.Real.Grind.add_eq,
      Probability.Real.Grind.mul_eq] using denominatorPositive
  have comparison := div_le_div_of_positive
    (numerator := 1 - discount) (by real_grind) denominatorPositive' denominatorBound
  have scalePositive : (0 : C) < theta + 1 + discount := by real_grind
  have successorPositive : (0 : C) < (index : C) + 1 := by grind
  have factorization :
      (1 - discount) / ((theta + 1 + discount) * ((index : C) + 1)) =
        (1 - discount) / (theta + 1 + discount) * Exhaustion.reciprocal index := by
    unfold Exhaustion.reciprocal
    grind
  simp only [Probability.Real.Grind.div_eq, Probability.Real.Grind.le_eq] at comparison
  rw [factorization] at comparison
  exact comparison

theorem exhausts_pitmanYor {theta discount : C}
    {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws theta discount))
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) :
    Exhausts (stickMoment unitBreak (pitmanYorLaws theta discount)) :=
  exhausts_of_harmonic_expectedStop product unitBreak
    (pitmanYor_harmonic_scale_positive discountNonnegative discountBelowOne thetaAdmissible)
    (pitmanYor_expectedStop_harmonic discountNonnegative discountBelowOne thetaAdmissible)

theorem weights_sum_one_pitmanYor {theta discount : C}
    {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws theta discount))
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) :
    table.AEEq (fun point => ENNReal.tsum (weight unitBreak point)) (fun _ => ENNReal.one) :=
  weights_sum_one product unitBreak
    (exhausts_pitmanYor product discountNonnegative discountBelowOne thetaAdmissible 0 1 Nat.zero_lt_one)

end
end Probability.Measure.Stick
