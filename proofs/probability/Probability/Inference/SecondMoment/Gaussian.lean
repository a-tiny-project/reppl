module

public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Inference.Stein.GaussianMoment
import Probability.Measure.Integral.Real.Nonnegative
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Analysis Probability.Analysis.Gaussian

open Stein.GaussianMoment

variable {v : Carrier}

private theorem even_density_integral (hv : lt zero v) (n : Nat) :
    HasRealIntegral volume (fun x => mul (density zero v x).toReal (even n x)) (moment v n) := by
  let b := inverse (mul (selection.ofRat 2) v)
  have hb : lt zero b := inverse_of_positive_positive (mul_positive ofRat_two_positive hv)
  have scaled := (integral hb n).smul (inverse (normalizer v).toReal)
  have norm : sqrt (NNReal.ofReal (div pi b)) = normalizer v := by
    unfold normalizer b
    rw [div_eq_mul_inverse, inverse_inverse, ← mul_assoc, mul_comm pi]
  have nonzero : (normalizer v).toReal ≠ zero := nonzero_of_positive (normalizer_positive v hv)
  have coeff : inverse (mul (selection.ofRat 2) b) = v := reciprocal_coefficient v hv
  erw [norm, coeff, mul_comm _ (normalizer v).val, ← mul_assoc, inverse_mul_cancel nonzero,
    one_mul] at scaled
  refine scaled.congr fun x => ?_
  rw [integrand, curve, density_toReal, sub_zero, div_eq_mul_inverse, div_eq_mul_inverse,
    mul_comm (mul x x) b]
  real_grind

@[trust_claim] theorem gaussian_even (hv : lt zero v) (n : Nat) :
    HasRealIntegral (law zero v) (even n) (moment v n) := by
  have nonnegative := fun x => mul_nonnegative (density zero v x).property (even_nonnegative n x)
  have integral := even_density_integral hv n
  refine HasRealIntegral.of_lintegral_ofReal (even_measurable n) (even_nonnegative n)
    (integral.value_nonnegative nonnegative) ?_
  rw [law_integral zero v hv (ofReal_measurable.comp (even_measurable n)),
    ← integral.lintegral_ofReal nonnegative]
  apply lintegral_congr
  intro x
  rw [ofReal_mul (density zero v x).property (even_nonnegative n x),
    ENNReal.ofReal_of_nonnegative (density zero v x).property]
  rfl

@[trust_claim] theorem gaussian_fourth (hv : lt zero v) :
    HasRealIntegral (law zero v) (fun x => mul (mul x x) (mul x x))
      (mul (selection.ofRat 3) (mul v v)) := by
  have fourth := gaussian_even hv 2
  rw [moment_two] at fourth
  exact fourth.congr even_two

@[trust_claim] theorem gaussian_square_variance (hv : lt zero v) :
    HasRealIntegral (law zero v) (fun x => mul (sub (mul x x) v) (sub (mul x x) v))
      (mul (selection.ofRat 2) (mul v v)) := by
  have moment : HasRealIntegral (law zero v) (fun x => mul x x) v := by
    simpa only [sub_zero] using variance_expectation zero v hv
  have centered := HasRealIntegral.centred_mul (law_isProbability zero v) moment moment
    (gaussian_fourth hv)
  rw [show sub (mul (selection.ofRat 3) (mul v v)) (mul v v) = mul (selection.ofRat 2) (mul v v)
    by real_grind] at centered
  exact centered

@[trust_claim] theorem gaussian_eighth (hv : lt zero v) :
    HasRealIntegral (law zero v)
      (fun x => mul (mul (mul x x) (mul x x)) (mul (mul x x) (mul x x)))
      (mul (selection.ofRat 105) (mul (mul v v) (mul v v))) := by
  have eighth := gaussian_even hv 4
  have f : factor 3 = selection.ofRat 7 := congrArg selection.ofRat (by decide +kernel)
  have g : factor 2 = selection.ofRat 5 := congrArg selection.ofRat (by decide +kernel)
  rw [show moment v 4 = mul (selection.ofRat 105) (mul (mul v v) (mul v v)) by
    rw [moment, moment, moment_two, f, g]
    real_grind] at eighth
  refine eighth.congr fun x => ?_
  rw [show even 4 x = mul (even 2 x) (even 2 x) from Real.SignedSeries.power_add _ 2 2, even_two]

@[trust_claim] theorem gaussian_fourth_variance (hv : lt zero v) :
    let q := mul (selection.ofRat 3) (mul v v)
    HasRealIntegral (law zero v)
      (fun x => mul (sub (mul (mul x x) (mul x x)) q) (sub (mul (mul x x) (mul x x)) q))
      (mul (selection.ofRat 96) (mul (mul v v) (mul v v))) := by
  have fourth := gaussian_fourth hv
  have centered := HasRealIntegral.centred_mul (law_isProbability zero v) fourth fourth
    (gaussian_eighth hv)
  rw [show sub (mul (selection.ofRat 105) (mul (mul v v) (mul v v)))
    (mul (mul (selection.ofRat 3) (mul v v)) (mul (selection.ofRat 3) (mul v v))) =
    mul (selection.ofRat 96) (mul (mul v v) (mul v v)) by real_grind] at centered
  exact centered

end Probability.Inference
