module

public import Probability.Analysis.OrnsteinUhlenbeck
public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Analysis.Gaussian.Affine
public import Probability.Analysis.Real.Dominated
public import Probability.Measure.TestBound.Comparison
public import Probability.Measure.Real.Arithmetic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Analysis.OrnsteinUhlenbeck

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

variable {h : Carrier}

def quadratic (x : Carrier) : ENNReal := ENNReal.ofReal (mul x x)

theorem quadratic_measurable : ENNRealMeasurable borel quadratic :=
  ofReal_measurable.comp (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel))

theorem second_moment {v : Carrier} (positive : lt zero v) :
    lintegral (Gaussian.law zero v) quadratic = ENNReal.ofReal v := by
  unfold quadratic
  simpa only [sub_zero] using Gaussian.centered_second_moment zero v positive

theorem stationary_second_moment : lintegral stationary quadratic = ENNReal.one :=
  (second_moment one_positive).trans ENNReal.ofReal_one

@[trust_claim] theorem euler_second_moment (hh : lt zero h) (n : Nat) :
    lintegral (terminal (euler h) n) quadratic =
      ENNReal.add ENNReal.one (ENNReal.ofReal (excess h n)) := by
  rw [euler_terminal hh, second_moment (variance_positive h n),
    ENNReal.ofReal_add one_positive.1 (excess_nonnegative h n), ENNReal.ofReal_one]

@[trust_claim] theorem quadratic_iff (hh : lt zero h) (n : Nat) (ε : ENNReal) :
    TestBound (terminal (transition h) n) (terminal (euler h) n) quadratic ε ↔
      ENNReal.le (ENNReal.ofReal (excess h n)) ε := by
  unfold TestBound
  rw [exact_terminal hh.1, stationary_second_moment, euler_second_moment hh,
    ENNReal.Within.add_iff (show ENNReal.Finite ENNReal.one from trivial)]

@[trust_claim] theorem evidence_iff (hh : lt zero h) (n : Nat) (ε : ENNReal) :
    ENNReal.Within (((terminal (transition h) n).withDensity quadratic) Set.univ)
      (((terminal (euler h) n).withDensity quadratic) Set.univ) ε ↔
      ENNReal.le (ENNReal.ofReal (excess h n)) ε :=
  TestBound.evidence.trans (quadratic_iff hh n ε)

@[trust_claim] theorem quadratic_bound (hh : lt zero h) (small : le h one) (n : Nat) :
    TestBound (terminal (transition h) n) (terminal (euler h) n) quadratic (ENNReal.ofReal h) :=
  (quadratic_iff hh n _).mpr (ENNReal.ofReal_monotone (excess_upper hh.1 small n))

@[trust_claim] theorem evidence_bias (hh : lt zero h) (n : Nat) :
    ((terminal (transition h) (n + 1)).withDensity quadratic) Set.univ ≠
      ((terminal (euler h) (n + 1)).withDensity quadratic) Set.univ := by
  intro same
  have small := (evidence_iff hh (n + 1) _).mp (ENNReal.Within.zero_iff.mpr same)
  have vanish := ENNReal.ofReal_eq_zero_iff.mp (ENNReal.eq_zero_of_le_zero small)
  exact (mul_positive hh hh).2 (le_trans (excess_lower h n) vanish)

def absoluteMoment : ENNReal :=
  ENNReal.finite (NNReal.add (Gaussian.halfMoment one) (Gaussian.halfMoment one))

theorem stationary_absolute_moment :
    (lintegral stationary fun x => ENNReal.ofReal (Real.abs x)) = absoluteMoment := by
  simpa only [sub_zero, Real.ofReal_abs, stationary, absoluteMoment] using
    Gaussian.absolute_centered_moment zero one one_positive

theorem scale_distance {s d : Carrier} (hs : le zero s) (hd : le zero d)
    (square : mul s s = add one d) : le (Real.abs (sub one s)) d := by
  have lower : le one s := by
    rcases le_total one s with high | low
    · exact high
    · have product := mul_le_mul_nonnegative_left low hs
      rw [mul_one, square] at product
      real_grind
  have product := mul_le_mul_nonnegative_left lower hs
  rw [mul_one, square] at product
  rw [Real.abs_sub_comm, Real.abs_of_nonnegative (sub_nonnegative lower)]
  real_grind

@[trust_claim] theorem lipschitz_bound (hh : lt zero h) (small : le h one) (n : Nat)
    {f : Carrier → ENNReal} (mf : ENNRealMeasurable borel f) (L : ENNReal)
    (lip : ∀ x y, ENNReal.Within (f x) (f y)
      (ENNReal.mul L (ENNReal.ofReal (Real.abs (sub x y))))) :
    TestBound (terminal (transition h) n) (terminal (euler h) n) f
      (ENNReal.mul (ENNReal.mul L (ENNReal.ofReal h)) absoluteMoment) := by
  let v := add one (excess h n)
  let s := (sqrt (NNReal.ofReal v)).toReal
  have hs : le zero s := (sqrt (NNReal.ofReal v)).property
  have sq : mul s s = v :=
    (congrArg NNReal.toReal (sqrt_square (NNReal.ofReal v))).trans
      (NNReal.toReal_ofReal (variance_positive h n).1)
  have close := le_trans (scale_distance hs (excess_nonnegative h n) sq) (excess_upper hh.1 small n)
  let cost := fun x => ENNReal.mul (ENNReal.mul L (ENNReal.ofReal h)) (ENNReal.ofReal (Real.abs x))
  have ma := Real.abs_measurable (MeasurableMap.identity borel)
  have mc : ENNRealMeasurable borel cost :=
    (ENNRealMeasurable.constant borel _).mul ma
  have coupled := TestBound.coupling stationary (MeasurableMap.identity borel)
    (Gaussian.affine_measurable s zero) mf mc (Measure.ae_of_forall (fun x => by
      apply (lip x _).mono
      rw [zero_add, show sub x (mul s x) = mul (sub one s) x by real_grind, Real.abs_mul]
      unfold cost
      rw [ofReal_mul (Real.abs_nonnegative _) (Real.abs_nonnegative _), ENNReal.mul_assoc]
      exact ENNReal.mul_le_mul_left (ENNReal.mul_le_mul_right (ENNReal.ofReal_monotone close) _) _))
  have mapped := Gaussian.law_standard_variance zero _ (variance_positive h n)
  rw [Measure.map_id, show stationary.map _ (Gaussian.affine_measurable s zero) =
      Gaussian.law zero v from mapped] at coupled
  unfold cost at coupled
  rw [lintegral_smul _ _ ma, stationary_absolute_moment] at coupled
  rw [exact_terminal hh.1, euler_terminal hh]
  exact coupled

def mesh (n : Nat) : Carrier := inverse (selection.ofRat ((n + 1 : Nat) : Rat))

theorem mesh_positive (n : Nat) : lt zero (mesh n) :=
  inverse_of_positive_positive (ofRat_succ_positive n)

theorem mesh_small (n : Nat) : le (mesh n) one := by
  have lower : le one (selection.ofRat ((n + 1 : Nat) : Rat)) := by
    rw [Rat.natCast_add, Rat.natCast_ofNat, ofRat_add, ofRat_one]
    have := ofRat_nat_nonnegative n
    real_grind
  have bound := inverse_le_inverse_of_positive one_positive lower
  rw [inverse_one] at bound
  exact bound

@[trust_claim] theorem unit_horizon (n : Nat) :
    (transition (mesh n)).iterate (n + 1) = transition one := by
  rw [transition_iterate (mesh_positive n).1, mesh,
    mul_inverse_cancel (nonzero_of_positive (ofRat_succ_positive n))]

@[trust_claim] theorem bias_vanishes (steps : Nat → Nat) :
    Real.ConvergesTo (fun n => excess (mesh n) (steps n)) zero := by
  apply Real.convergesTo_of_le_inverse one_positive.1 (fun _ => excess_nonnegative _ _)
  intro n
  rw [one_mul]
  exact excess_upper (mesh_positive n).1 (mesh_small n) _

end

end Probability.Analysis.OrnsteinUhlenbeck
