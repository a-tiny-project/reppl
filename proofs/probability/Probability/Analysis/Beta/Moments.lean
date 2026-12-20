module

public import Probability.Analysis.Beta.Density
public import Probability.Real.Extended.Power

@[expose] public section

set_option autoImplicit false

open scoped Probability.Real.AC

namespace Probability.Analysis

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

def risingFactorial (shape : Carrier) : Nat → Carrier
  | 0 => one
  | count + 1 => mul (add shape (selection.ofRat (count : Rat))) (risingFactorial shape count)

theorem add_nat_positive {shape : Carrier} (positive : lt zero shape) (count : Nat) :
    lt zero (add shape (selection.ofRat (count : Rat))) := by
  have raised := add_le_add (le_refl shape) (ofRat_nat_nonnegative count)
  rw [add_zero] at raised
  exact lt_of_lt_of_le positive raised

theorem gamma_add_nat {shape : Carrier} (positive : lt zero shape) (count : Nat) :
    gamma (add shape (selection.ofRat (count : Rat))) =
      mul (risingFactorial shape count) (gamma shape) := by
  induction count with
  | zero => rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, add_zero, risingFactorial, one_mul]
  | succ count induction =>
      have shifted : add shape (selection.ofRat ((count + 1 : Nat) : Rat)) =
          add (add shape (selection.ofRat (count : Rat))) one := by
        rw [Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, ofRat_one, add_assoc]
      rw [shifted, gamma_add_one (add_nat_positive positive count), induction, risingFactorial,
        mul_assoc]

theorem risingFactorial_positive {shape : Carrier} (positive : lt zero shape) (count : Nat) :
    lt zero (risingFactorial shape count) := by
  induction count with
  | zero => exact one_positive
  | succ count induction => exact mul_positive (add_nat_positive positive count) induction

theorem shapePower_add_nat (shape value : Carrier) (count : Nat) :
    shapePower (add shape (selection.ofRat (count : Rat))) value =
      ENNReal.mul (shapePower shape value) (ENNReal.pow (ENNReal.ofReal value) count) := by
  induction count with
  | zero => rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero, add_zero,
      ENNReal.pow_zero, ENNReal.mul_one]
  | succ count induction =>
      have shifted : add shape (selection.ofRat ((count + 1 : Nat) : Rat)) =
          add (add shape (selection.ofRat (count : Rat))) one := by
        rw [Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 from rfl, ofRat_one, add_assoc]
      rw [shifted, shapePower_add_one, induction, ENNReal.pow_succ]
      ac_rfl

namespace Beta

def mixedPow (taken passed : Nat) (value : Carrier) : ENNReal :=
  ENNReal.mul (ENNReal.pow (ENNReal.ofReal value) taken)
    (ENNReal.pow (ENNReal.ofReal (sub one value)) passed)

theorem ofReal_pow_measurable {α : Type} {space : Space α} {function : α → Carrier}
    (measurable : MeasurableMap space borel function) (count : Nat) :
    ENNRealMeasurable space (fun value => ENNReal.pow (ENNReal.ofReal (function value)) count) := by
  induction count with
  | zero => exact ENNRealMeasurable.constant _ _
  | succ count induction => exact (ofReal_measurable.comp measurable).mul induction

theorem mixedPow_measurable (taken passed : Nat) : ENNRealMeasurable borel (mixedPow taken passed) :=
  (ofReal_pow_measurable (MeasurableMap.identity borel) taken).mul
    (ofReal_pow_measurable (measurable_sub (MeasurableMap.constant borel borel one)
      (MeasurableMap.identity borel)) passed)

theorem weight_mul_mixedPow (first second value : Carrier) (taken passed : Nat) :
    ENNReal.mul (weight first second one value) (mixedPow taken passed value) =
      weight (add first (selection.ofRat (taken : Rat)))
        (add second (selection.ofRat (passed : Rat))) one value := by
  unfold weight mixedPow
  rw [shapePower_add_nat, shapePower_add_nat]
  ac_rfl

theorem lintegral_mixedPow {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (taken passed : Nat) :
    lintegral (law first second) (mixedPow taken passed) =
      ENNReal.ofReal (div (beta (add first (selection.ofRat (taken : Rat)))
        (add second (selection.ofRat (passed : Rat)))) (beta first second)) := by
  rw [law_eq_withDensity firstPositive secondPositive,
    lintegral_withDensity _ (density_measurable first second) (mixedPow_measurable taken passed)]
  have integrand : (fun value => ENNReal.mul (density first second value) (mixedPow taken passed value)) =
      (fun value => ENNReal.mul (ENNReal.ofReal (inverse (beta first second)))
        (weight (add first (selection.ofRat (taken : Rat)))
          (add second (selection.ofRat (passed : Rat))) one value)) := by
    funext value
    rw [density, ENNReal.mul_assoc, weight_mul_mixedPow]
  rw [integrand, lintegral_smul _ _ (weight_measurable _ _ _), ← betaIntegral, ← ofReal_beta
    (add_nat_positive firstPositive taken) (add_nat_positive secondPositive passed),
    ← ofReal_mul (inverse_nonnegative (beta_positive firstPositive secondPositive).1)
      (beta_positive (add_nat_positive firstPositive taken) (add_nat_positive secondPositive passed)).1,
    div_eq_mul_inverse, mul_comm]

theorem beta_ratio_nat {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (taken passed : Nat) :
    div (beta (add first (selection.ofRat (taken : Rat)))
      (add second (selection.ofRat (passed : Rat)))) (beta first second) =
      div (mul (risingFactorial first taken) (risingFactorial second passed))
        (risingFactorial (add first second) (taken + passed)) := by
  have shifted : add (add first (selection.ofRat (taken : Rat)))
      (add second (selection.ofRat (passed : Rat))) =
      add (add first second) (selection.ofRat ((taken + passed : Nat) : Rat)) := by
    rw [Rat.natCast_add, ofRat_add]
    ac_rfl
  rw [beta_eq (add_nat_positive firstPositive taken) (add_nat_positive secondPositive passed),
    beta_eq firstPositive secondPositive, shifted, gamma_add_nat firstPositive,
    gamma_add_nat secondPositive, gamma_add_nat (add_positive firstPositive secondPositive)]
  simp only [div_eq_mul_inverse, inverse_mul_total, inverse_inverse]
  have cancelFirst := mul_inverse_cancel (nonzero_of_positive (gamma_positive firstPositive))
  have cancelSecond := mul_inverse_cancel (nonzero_of_positive (gamma_positive secondPositive))
  have cancelSum := mul_inverse_cancel
    (nonzero_of_positive (gamma_positive (add_positive firstPositive secondPositive)))
  calc
    _ = mul (mul (mul (risingFactorial first taken) (risingFactorial second passed))
          (inverse (risingFactorial (add first second) (taken + passed))))
        (mul (mul (gamma first) (inverse (gamma first)))
          (mul (mul (gamma second) (inverse (gamma second)))
            (mul (gamma (add first second)) (inverse (gamma (add first second)))))) := by ac_rfl
    _ = _ := by rw [cancelFirst, cancelSecond, cancelSum, one_mul, one_mul, mul_one]

theorem lintegral_mixedPow_rising {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (taken passed : Nat) :
    lintegral (law first second) (mixedPow taken passed) =
      ENNReal.ofReal (div (mul (risingFactorial first taken) (risingFactorial second passed))
        (risingFactorial (add first second) (taken + passed))) := by
  rw [lintegral_mixedPow firstPositive secondPositive, beta_ratio_nat firstPositive secondPositive]

theorem mixedPow_take : mixedPow 1 0 = ENNReal.ofReal := by
  funext value
  simp only [mixedPow, ENNReal.pow_succ, ENNReal.pow_zero, ENNReal.mul_one]

theorem mixedPow_pass : mixedPow 0 1 = fun value => ENNReal.ofReal (sub one value) := by
  funext value
  simp only [mixedPow, ENNReal.pow_succ, ENNReal.pow_zero, ENNReal.mul_one, ENNReal.one_mul]

theorem lintegral_take {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    lintegral (law first second) ENNReal.ofReal = ENNReal.ofReal (div first (add first second)) := by
  simpa only [mixedPow_take, risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl,
    ofRat_zero, add_zero, mul_one] using lintegral_mixedPow_rising firstPositive secondPositive 1 0

theorem lintegral_pass {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    lintegral (law first second) (fun value => ENNReal.ofReal (sub one value)) =
      ENNReal.ofReal (div second (add first second)) := by
  simpa only [mixedPow_pass, risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl,
    ofRat_zero, add_zero, mul_one, one_mul] using
    lintegral_mixedPow_rising firstPositive secondPositive 0 1

theorem law_ae_unit {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) : (law first second).AE unitSet := by
  have measurable : borel.Measurable unitSet := measurable_icc zero one
  change law first second (Set.complement unitSet) = ENNReal.zero
  rw [law_eq_withDensity firstPositive secondPositive,
    Measure.withDensity_apply _ _ (borel.complement measurable)]
  have vanishing : (volume.restrict (Set.complement unitSet)).AEEq (density first second)
      (fun _ => ENNReal.zero) :=
    (volume.ae_restrict_mem (borel.complement measurable)).mono fun value outside => by
      classical
      show ENNReal.mul _ (ENNReal.mul (shapePower first value)
        (shapePower second (sub one value))) = ENNReal.zero
      by_cases nonnegative : le zero value
      · have above : le one value := by
          exact (le_total one value).resolve_right fun below => outside ⟨nonnegative, below⟩
        have gap : le (sub one value) zero := by
          apply not_lt_iff_le.mp
          exact fun positive => (sub_positive_iff.mp positive).2 above
        rw [shapePower_of_nonpositive _ gap, ENNReal.mul_zero, ENNReal.mul_zero]
      · have nonpositive : le value zero := (le_total value zero).resolve_right nonnegative
        rw [shapePower_of_nonpositive _ nonpositive, ENNReal.zero_mul, ENNReal.mul_zero]
  rw [lintegral_congr_ae vanishing, lintegral_zero]

end Beta
end
end Probability.Analysis
