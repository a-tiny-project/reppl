module

public import Probability.Measure.Stick.Sticks
public import Probability.Analysis.Beta.Moments

@[expose] public section

set_option autoImplicit false

open scoped Probability.Real.AC

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure.Real Probability.Analysis
open Probability.Real.Construction.Dedekind

noncomputable section

def unitBreak : Break borel where
  take value := ENNReal.ofReal (clampValue value)
  pass value := ENNReal.ofReal (sub one (clampValue value))
  take_measurable := ofReal_measurable.comp clampValue_measurable
  pass_measurable := ofReal_measurable.comp
    (measurable_sub (MeasurableMap.constant borel borel one) clampValue_measurable)
  total value := by
    rw [← ENNReal.ofReal_add (clampValue_nonnegative value)
      (sub_nonnegative (clampValue_le_one value)), add_sub_cancel, ENNReal.ofReal_one]

theorem unitBreak_mixedPow_ae {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (taken passed : Nat) :
    (Beta.law first second).AEEq
      (fun value => ENNReal.mul (ENNReal.pow (unitBreak.take value) taken)
        (ENNReal.pow (unitBreak.pass value) passed)) (Beta.mixedPow taken passed) :=
  (Beta.law_ae_unit firstPositive secondPositive).mono fun value member => by
    simp only [unitBreak, Beta.mixedPow, clampValue_of_mem member]

theorem stickMoment_beta {first second : Nat → Carrier} {start : Nat}
    (firstPositive : lt zero (first start)) (secondPositive : lt zero (second start))
    (taken passed : Nat) :
    stickMoment unitBreak (fun index => Beta.law (first index) (second index)) start taken passed =
      ENNReal.ofReal (div (mul (risingFactorial (first start) taken)
        (risingFactorial (second start) passed))
        (risingFactorial (add (first start) (second start)) (taken + passed))) := by
  unfold stickMoment
  rw [lintegral_congr_ae (unitBreak_mixedPow_ae firstPositive secondPositive taken passed),
    Beta.lintegral_mixedPow_rising firstPositive secondPositive]

theorem stickMoment_beta_take {first second : Nat → Carrier} {start : Nat}
    (firstPositive : lt zero (first start)) (secondPositive : lt zero (second start)) :
    stickMoment unitBreak (fun index => Beta.law (first index) (second index)) start 1 0 =
      ENNReal.ofReal (div (first start) (add (first start) (second start))) := by
  simpa only [risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, add_zero, mul_one] using
    stickMoment_beta firstPositive secondPositive 1 0

theorem stickMoment_beta_pass {first second : Nat → Carrier} {start : Nat}
    (firstPositive : lt zero (first start)) (secondPositive : lt zero (second start)) :
    stickMoment unitBreak (fun index => Beta.law (first index) (second index)) start 0 1 =
      ENNReal.ofReal (div (second start) (add (first start) (second start))) := by
  simpa only [risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, add_zero, mul_one, one_mul] using
    stickMoment_beta firstPositive secondPositive 0 1

def pitmanYorLaws (theta discount : Carrier) (index : Nat) : Measure borel :=
  Beta.law (sub one discount)
    (add theta (mul (selection.ofRat ((index + 1 : Nat) : Rat)) discount))

theorem pitmanYor_second_positive {theta discount : Carrier}
    (discountNonnegative : le zero discount) (thetaAdmissible : lt (neg discount) theta)
    (index : Nat) :
    lt zero (add theta (mul (selection.ofRat ((index + 1 : Nat) : Rat)) discount)) := by
  have baseline := add_lt_add_right discount thetaAdmissible
  rw [add_comm (neg discount) discount, add_neg] at baseline
  have raised := add_lt_add_le baseline
    (mul_nonnegative (ofRat_nat_nonnegative index) discountNonnegative)
  rw [add_zero] at raised
  have shifted : add theta (mul (selection.ofRat ((index + 1 : Nat) : Rat)) discount) =
      add (add theta discount) (mul (selection.ofRat (index : Rat)) discount) := by
    rw [Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, ofRat_one,
      add_mul, one_mul]
    rw [add_assoc, add_comm discount, ← add_assoc]
  rwa [shifted]

theorem pitmanYor_shape_sum (theta discount : Carrier) (index : Nat) :
    add (sub one discount)
      (add theta (mul (selection.ofRat ((index + 1 : Nat) : Rat)) discount)) =
      add (add theta one) (mul (selection.ofRat (index : Rat)) discount) := by
  rw [Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, ofRat_one,
    add_mul, one_mul, sub_eq_add_neg]
  calc
    _ = add (add theta one)
        (add (mul (selection.ofRat (index : Rat)) discount) (add discount (neg discount))) := by ac_rfl
    _ = _ := by rw [add_neg, add_zero]

theorem stickMoment_pitmanYor {theta discount : Carrier}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) (index taken passed : Nat) :
    stickMoment unitBreak (pitmanYorLaws theta discount) index taken passed =
      ENNReal.ofReal (div (mul (risingFactorial (sub one discount) taken)
        (risingFactorial (add theta
          (mul (selection.ofRat ((index + 1 : Nat) : Rat)) discount)) passed))
        (risingFactorial (add (add theta one) (mul (selection.ofRat (index : Rat)) discount))
          (taken + passed))) := by
  have moment := stickMoment_beta (first := fun _ => sub one discount)
    (second := fun key => add theta (mul (selection.ofRat ((key + 1 : Nat) : Rat)) discount))
    (start := index) (sub_positive_iff.mpr discountBelowOne)
    (pitmanYor_second_positive discountNonnegative thetaAdmissible index) taken passed
  rw [pitmanYor_shape_sum] at moment
  exact moment

theorem stickMoment_pitmanYor_take {theta discount : Carrier}
    (discountNonnegative : le zero discount) (discountBelowOne : lt discount one)
    (thetaAdmissible : lt (neg discount) theta) (index : Nat) :
    stickMoment unitBreak (pitmanYorLaws theta discount) index 1 0 =
      ENNReal.ofReal (div (sub one discount)
        (add (add theta one) (mul (selection.ofRat (index : Rat)) discount))) := by
  simpa only [risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl,
    ofRat_zero, add_zero, mul_one] using
    stickMoment_pitmanYor discountNonnegative discountBelowOne thetaAdmissible index 1 0

end
end Probability.Measure.Stick
