module

public import Probability.Analysis.Gaussian.Dominator
public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Analysis.Real.GeometricSeries
public import Probability.Inference.Stein.IntegrationByParts
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Inference.Stein.GaussianMoment

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Analysis Probability.Analysis.Gaussian
open Probability.Analysis.Real Probability.Analysis.Real.SignedSeries
open Probability.Inference.Derivative.Continuous

noncomputable section

variable {b : Carrier}

def factor (n : Nat) : Carrier := selection.ofRat (2 * (n : Rat) + 1)

def moment (v : Carrier) : Nat → Carrier
  | 0 => one
  | n + 1 => mul v (mul (factor n) (moment v n))

def even (n : Nat) (x : Carrier) : Carrier := power (mul x x) n

def curve (b x : Carrier) : Carrier := exp (neg (mul b (mul x x)))

def integrand (b : Carrier) (n : Nat) (x : Carrier) : Carrier := mul (even n x) (curve b x)

theorem even_nonnegative (n : Nat) (x : Carrier) : le zero (even n x) :=
  power_nonnegative (mul_self_nonnegative x) n

theorem integrand_nonnegative (b : Carrier) (n : Nat) (x : Carrier) :
    le zero (integrand b n x) :=
  mul_nonnegative (even_nonnegative n x) (exp_positive _).1

theorem integrand_zero (b x : Carrier) : integrand b 0 x = curve b x :=
  one_mul _

theorem integrand_succ (b : Carrier) (n : Nat) (x : Carrier) :
    integrand b (n + 1) x = mul (mul x x) (integrand b n x) :=
  mul_assoc _ _ _

private theorem exp_bound (hb : lt zero b) (x : Carrier) :
    le (mul (mul x x) (curve b x)) (inverse b) := by
  have upper : le (mul b (mul x x)) (exp (mul b (mul x x))) := by
    have := exp_tangent (mul b (mul x x))
    have := one_positive
    real_grind
  apply (mul_le_mul_left_iff hb).mp
  rw [← mul_assoc, mul_inverse_cancel (nonzero_of_positive hb)]
  have bound := mul_le_mul_nonnegative_right upper (exp_positive (neg (mul b (mul x x)))).1
  rw [← exp_add, add_neg, exp_zero] at bound
  exact bound

private theorem split (b x : Carrier) : curve b x = mul (curve (half b) x) (curve (half b) x) := by
  unfold curve
  rw [← exp_add, ← neg_add, ← add_mul, add_half]

private theorem bounded (hb : lt zero b) (n : Nat) :
    ∃ C, lt zero C ∧ ∀ x, le (integrand b n x) C := by
  induction n generalizing b with
  | zero =>
    refine ⟨one, one_positive, fun x => ?_⟩
    rw [integrand_zero, curve, ← exp_zero]
    apply exp_monotone
    have := mul_nonnegative hb.1 (mul_self_nonnegative x)
    real_grind
  | succ n ih =>
    have hp := half_positive hb
    obtain ⟨C, pos, bound⟩ := ih hp
    refine ⟨mul (inverse (half b)) C, mul_positive (inverse_of_positive_positive hp) pos,
      fun x => ?_⟩
    rw [integrand_succ, show integrand b n x = mul (curve (half b) x) (integrand (half b) n x)
      by unfold integrand; rw [split b]; real_grind, ← mul_assoc]
    exact le_trans (mul_le_mul_nonnegative_right (exp_bound hp x) (integrand_nonnegative _ _ _))
      (mul_le_mul_nonnegative_left (bound x) (inverse_of_positive_positive hp).1)

private theorem vanishes (hb : lt zero b) (n : Nat) {f : Carrier → Carrier}
    (dom : ∀ x, le one (abs x) → le (mul (abs x) (abs (f x))) (integrand b n x)) :
    VanishesAtInfinity f := by
  obtain ⟨C, positive, bound⟩ := bounded hb n
  intro ε pos
  have ratio := div_positive positive pos
  refine ⟨add one (div C ε), add_positive one_positive ratio, fun x far => ?_⟩
  have large : le one (abs x) := by real_grind
  have big : lt (div C ε) (abs x) := by real_grind
  have beyond := (mul_lt_mul_left_iff pos).mpr big
  rw [mul_div_cancel _ (nonzero_of_positive pos), mul_comm ε] at beyond
  apply (mul_lt_mul_left_iff (lt_of_lt_of_le one_positive large)).mp
  exact lt_of_le_of_lt (le_trans (dom x large) (bound x)) beyond

theorem vanishes_curve (hb : lt zero b) : VanishesAtInfinity (curve b) := by
  apply vanishes hb 1
  intro x large
  have square := mul_le_mul_nonnegative_left large (abs_nonnegative x)
  rw [mul_one, ← abs_mul, abs_of_nonnegative (mul_self_nonnegative _)] at square
  rw [integrand_succ, integrand_zero, abs_of_nonnegative (show le zero (curve b x) from
    (exp_positive _).1)]
  exact mul_le_mul_nonnegative_right square (exp_positive _).1

private theorem vanishes_odd (hb : lt zero b) (n : Nat) :
    VanishesAtInfinity (fun x => mul x (integrand b n x)) := by
  apply vanishes hb (n + 1)
  intro x _
  rw [abs_mul, ← mul_assoc, ← abs_mul, abs_of_nonnegative (mul_self_nonnegative x),
    abs_of_nonnegative (integrand_nonnegative _ _ _), integrand_succ]
  exact le_refl _

theorem even_measurable (n : Nat) : MeasurableMap borel borel (even n) := by
  induction n with
  | zero => exact MeasurableMap.constant _ _ one
  | succ _ ih =>
    exact measurable_mul (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)) ih

private theorem curve_measurable (b : Carrier) : MeasurableMap borel borel (curve b) :=
  MeasurableMap.comp exp_measurable (MeasurableMap.comp neg_measurable
    (measurable_mul (MeasurableMap.constant borel borel b)
      (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel))))

theorem integral_curve (hb : lt zero b) :
    HasRealIntegral volume (curve b) (sqrt (NNReal.ofReal (div pi b))).val := by
  refine HasRealIntegral.of_lintegral_ofReal (curve_measurable b) (fun _ => (exp_positive _).1)
    (sqrt (NNReal.ofReal (div pi b))).property ?_
  rw [ENNReal.ofReal_of_nonnegative (sqrt (NNReal.ofReal (div pi b))).property]
  exact gaussian_integral b hb

private theorem integrable (hb : lt zero b) (n : Nat) :
    ∃ m, HasRealIntegral volume (integrand b n) m := by
  have hp := half_positive hb
  obtain ⟨C, _, bound⟩ := bounded hp n
  apply (hasRealIntegral_of_ae_dominated (measurable_mul (even_measurable n) (curve_measurable b))
    _ ((integral_curve hp).smul C)).2
  apply Measure.ae_of_forall
  intro x
  change le (abs (integrand b n x)) _
  rw [abs_of_nonnegative (integrand_nonnegative _ _ _), integrand, split b, ← mul_assoc]
  exact mul_le_mul_nonnegative_right (bound x) (exp_positive _).1

theorem factor_zero : factor 0 = one := by
  rw [factor, ← ofRat_one]
  exact congrArg selection.ofRat (by decide +kernel)

theorem moment_one (v : Carrier) : moment v 1 = v := by
  rw [moment, factor_zero, moment, mul_one, mul_one]

theorem moment_two (v : Carrier) : moment v 2 = mul (selection.ofRat 3) (mul v v) := by
  have f : factor 1 = selection.ofRat 3 := congrArg selection.ofRat (by decide +kernel)
  rw [moment, f, moment_one]
  real_grind

theorem even_two (x : Carrier) : even 2 x = mul (mul x x) (mul x x) := by
  rw [even, power_succ, power_succ, power_zero, mul_one]

private theorem curve_diff (b x : Carrier) :
    HasDerivative (curve b) x
      (mul (neg (mul (selection.ofRat 2) b)) (mul x (curve b x))) := by
  have sq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
  have deriv := hasDerivative_comp (hasDerivative_exp _) (hasDerivative_neg (hasDerivative_smul b sq))
  rw [show mul (neg (mul (selection.ofRat 2) b)) (mul x (curve b x)) =
    mul (curve b x) (neg (mul b (add (mul one x) (mul x one)))) by real_grind]
  exact deriv

theorem factor_succ (n : Nat) : factor (n + 1) = add (selection.ofRat 2) (factor n) := by
  unfold factor
  rw [Rat.natCast_add, Rat.natCast_ofNat, ofRat_add, ofRat_mul, ofRat_add, ofRat_one,
    ofRat_add, ofRat_mul, ofRat_one]
  real_grind

private theorem odd_diff (n : Nat) (x : Carrier) :
    HasDerivative (fun y => mul y (even n y)) x (mul (factor n) (even n x)) := by
  induction n with
  | zero =>
    simp only [even, power_zero, mul_one, factor_zero]
    exact hasDerivative_identity _
  | succ n ih =>
    have prod := hasDerivative_mul
      (hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)) ih
    rw [show (fun y => mul y (even (n + 1) y)) = fun y => mul (mul y y) (mul y (even n y)) by
      funext y; rw [even, power_succ, even]; real_grind,
      factor_succ, show even (n + 1) x = mul (mul x x) (even n x) from rfl]
    rw [show mul (add (selection.ofRat 2) (factor n)) (mul (mul x x) (even n x)) =
      add (mul (add (mul one x) (mul x one)) (mul x (even n x)))
        (mul (mul x x) (mul (factor n) (even n x))) by real_grind]
    exact prod

private theorem integrand_cont (b : Carrier) (n : Nat) (x : Carrier) :
    Approaches (fun d => integrand b n (add x d)) (integrand b n x) := by
  induction n with
  | zero =>
    simp only [integrand_zero]
    exact hasDerivative_continuous (curve_diff b x)
  | succ n ih =>
    simp only [integrand_succ]
    have id := hasDerivative_continuous (hasDerivative_identity x)
    exact approaches_mul (approaches_mul id id) ih

private theorem diff (b : Carrier) (n : Nat) (x : Carrier) :
    HasDerivative (fun y => mul y (integrand b n y)) x
      (sub (mul (factor n) (integrand b n x)) (mul (mul (selection.ofRat 2) b)
        (integrand b (n + 1) x))) := by
  have prod := hasDerivative_mul (odd_diff n x) (curve_diff b x)
  rw [show (fun y => mul y (integrand b n y)) =
    (fun y => mul (mul y (even n y)) (curve b y)) by funext y; exact (mul_assoc _ _ _).symm,
    integrand_succ, integrand]
  rw [show sub (mul (factor n) (mul (even n x) (curve b x)))
      (mul (mul (selection.ofRat 2) b) (mul (mul x x) (mul (even n x) (curve b x)))) =
      add (mul (mul (factor n) (even n x)) (curve b x))
        (mul (mul x (even n x)) (mul (neg (mul (selection.ofRat 2) b)) (mul x (curve b x))))
        by real_grind]
  exact prod

@[trust_claim] theorem integral (hb : lt zero b) (n : Nat) :
    HasRealIntegral volume (integrand b n)
      (mul (moment (inverse (mul (selection.ofRat 2) b)) n)
        (sqrt (NNReal.ofReal (div pi b))).val) := by
  induction n with
  | zero =>
    rw [moment, one_mul]
    exact (integral_curve hb).congr fun x => (integrand_zero b x).symm
  | succ n ih =>
    obtain ⟨value, next⟩ := integrable hb (n + 1)
    have derivative := (ih.smul (factor n)).sub (next.smul (mul (selection.ofRat 2) b))
    have boundary := hasRealIntegral_volume_derivative_zero (diff b n)
      (fun x => approaches_sub (approaches_mul (approaches_const _) (integrand_cont b n x))
        (approaches_mul (approaches_const _) (integrand_cont b (n + 1) x)))
      derivative.measurable (Exists.elim derivative fun parts _ => parts.lintegral_abs_finite)
      (vanishes_odd hb n)
    have same := derivative.unique boundary
    have solve : value = mul (moment (inverse (mul (selection.ofRat 2) b)) (n + 1))
        (sqrt (NNReal.ofReal (div pi b))).val := by
      rw [moment]
      apply mul_left_cancel_of_nonzero (nonzero_of_positive (mul_positive ofRat_two_positive hb))
      rw [← mul_assoc, ← mul_assoc, mul_inverse_cancel
        (nonzero_of_positive (mul_positive ofRat_two_positive hb)), one_mul]
      real_grind
    exact solve ▸ next

end

end Probability.Inference.Stein.GaussianMoment
