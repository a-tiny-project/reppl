module

public import Probability.Analysis.Gaussian.Network.Scalar
public import Probability.Analysis.Exponential
public import Probability.Measure.Kernel.Iteration.Basic
public import Probability.Analysis.Real.GeometricSeries
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Analysis.OrnsteinUhlenbeck

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

def stationary : Measure borel := Gaussian.law zero one

def decay (t : Carrier) : Carrier := exp (neg t)

def innovation (t : Carrier) : Carrier := sub one (mul (decay t) (decay t))

open Classical in
def transition (t : Carrier) : Kernel borel borel :=
  if t = zero then Kernel.deterministic id (MeasurableMap.identity borel)
  else Gaussian.affineKernel (decay t) zero (innovation t)

def euler (h : Carrier) : Kernel borel borel :=
  Gaussian.affineKernel (sub one h) zero (add h h)

def terminal (step : Kernel borel borel) (count : Nat) : Measure borel :=
  stationary.bind (step.iterate count)

def excess (h : Carrier) : Nat → Carrier
  | 0 => zero
  | n + 1 => add (mul (mul (sub one h) (sub one h)) (excess h n)) (mul h h)

variable {t s h : Carrier}

theorem innovation_positive (ht : lt zero t) : lt zero (innovation t) := by
  have below : lt (decay t) one := exp_zero ▸ exp_strict (neg_negative_iff.mp ht)
  have contraction := (mul_lt_mul_left_iff (exp_positive (neg t))).mpr below
  rw [mul_one] at contraction
  exact sub_positive_iff.mpr (lt_trans contraction below)

theorem transition_zero :
    transition zero = Kernel.deterministic (fun x => x) (MeasurableMap.identity borel) := by
  rw [transition, ite_eq_left rfl]
  rfl

theorem transition_positive (ht : lt zero t) :
    transition t = Gaussian.affineKernel (decay t) zero (innovation t) := by
  rw [transition, ite_eq_right (nonzero_of_positive ht)]

@[trust_claim] theorem transition_probability (t x : Carrier) : (transition t x).IsProbability := by
  by_cases z : t = zero
  · rw [z, transition_zero, Kernel.deterministic_apply]
    exact Measure.IsProbability.dirac _ _
  rw [transition, ite_eq_right z, Gaussian.affineKernel_apply]
  exact Gaussian.law_isProbability _ _

@[trust_claim] theorem euler_probability (h x : Carrier) : (euler h x).IsProbability :=
  Gaussian.law_isProbability _ _

@[trust_claim] theorem semigroup (ht : le zero t) (hs : le zero s) :
    (transition t).comp (transition s) = transition (add t s) := by
  by_cases tz : t = zero
  · rw [tz, zero_add, transition_zero]
    exact Kernel.ext fun _ => Kernel.deterministic_comp_apply _ _ _ _
  by_cases sz : s = zero
  · rw [sz, add_zero, transition_zero, Kernel.comp_deterministic]
    exact Kernel.ext fun _ => Measure.map_id _
  have tp : lt zero t := ⟨ht, fun back => tz (le_antisymm back ht)⟩
  have sp : lt zero s := ⟨hs, fun back => sz (le_antisymm back hs)⟩
  rw [transition_positive tp, transition_positive sp, transition_positive (add_positive tp sp)]
  apply Kernel.ext
  intro x
  rw [Kernel.comp_apply, Gaussian.affineKernel_apply, Gaussian.affineKernel_apply,
    Gaussian.scalar_predict _ _ _ _ _ (innovation_positive tp) (innovation_positive sp)]
  have factor : decay (add t s) = mul (decay t) (decay s) := by
    rw [decay, neg_add, exp_add]
    rfl
  unfold innovation
  rw [factor]
  congr 1 <;> real_grind

@[trust_claim] theorem transition_iterate (ht : le zero t) (n : Nat) :
    (transition t).iterate n = transition (mul (selection.ofRat (n : Rat)) t) := by
  induction n with
  | zero =>
    rw [Kernel.iterate_zero, show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero,
      zero_mul, transition_zero]
  | succ n ih =>
    rw [Kernel.iterate_succ_right, ih, semigroup (mul_nonnegative (ofRat_nat_nonnegative n) ht) ht,
      Rat.natCast_add, Rat.natCast_ofNat, ofRat_add, ofRat_one, add_mul, one_mul]

@[trust_claim] theorem invariant (ht : le zero t) : stationary.bind (transition t) = stationary := by
  by_cases tz : t = zero
  · rw [tz, transition_zero, Measure.bind_deterministic, Measure.map_id]
  have tp : lt zero t := ⟨ht, fun back => tz (le_antisymm back ht)⟩
  rw [stationary, transition_positive tp, Gaussian.scalar_predict _ _ _ _ _ one_positive
    (innovation_positive tp), mul_zero, zero_add, mul_one, innovation, add_sub_cancel]

@[trust_claim] theorem exact_terminal (ht : le zero t) (n : Nat) :
    terminal (transition t) n = stationary := by
  rw [terminal, transition_iterate ht, invariant (mul_nonnegative (ofRat_nat_nonnegative n) ht)]

theorem excess_one (h : Carrier) : excess h 1 = mul h h := by
  rw [excess, excess, mul_zero, zero_add]

theorem excess_nonnegative (h : Carrier) (n : Nat) : le zero (excess h n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    exact add_nonnegative (mul_nonnegative (mul_self_nonnegative _) ih) (mul_self_nonnegative _)

theorem variance_positive (h : Carrier) (n : Nat) : lt zero (add one (excess h n)) := by
  have sum := add_lt_add_le one_positive (excess_nonnegative h n)
  rw [zero_add] at sum
  exact sum

theorem excess_lower (h : Carrier) (n : Nat) : le (mul h h) (excess h (n + 1)) := by
  have sum := add_le_add (mul_nonnegative (mul_self_nonnegative (sub one h))
    (excess_nonnegative h n)) (le_refl (mul h h))
  rw [zero_add] at sum
  exact sum

@[trust_claim] theorem excess_upper (hh : le zero h) (small : le h one) (n : Nat) :
    le (excess h n) h := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    have step := mul_le_mul_nonnegative_left ih (mul_self_nonnegative (sub one h))
    have less : le (sub one h) one := by real_grind
    have square := mul_le_mul_nonnegative_left less (sub_nonnegative small)
    rw [mul_one] at square
    have bound := add_le_add (le_trans step (mul_le_mul_nonnegative_right square hh))
      (le_refl (mul h h))
    rw [show add (mul (sub one h) h) (mul h h) = h by real_grind] at bound
    exact bound

@[trust_claim] theorem excess_formula (h : Carrier) (n : Nat) :
    mul (sub (add one one) h) (excess h n) =
      mul h (sub one (Real.SignedSeries.power (mul (sub one h) (sub one h)) n)) := by
  induction n with
  | zero => rw [excess, Real.SignedSeries.power_zero, sub_self, mul_zero, mul_zero]
  | succ n ih =>
    rw [excess, Real.SignedSeries.power_succ]
    real_grind

@[trust_claim] theorem euler_terminal (hh : lt zero h) (n : Nat) :
    terminal (euler h) n = Gaussian.law zero (add one (excess h n)) := by
  unfold terminal
  induction n with
  | zero =>
    rw [Kernel.iterate_zero, Measure.bind_deterministic, Measure.map_id, excess, add_zero]
    rfl
  | succ n ih =>
    rw [Kernel.iterate_succ_right, ← Measure.bind_assoc, ih, euler,
      Gaussian.scalar_predict _ _ _ _ _ (variance_positive h n) (add_positive hh hh),
      mul_zero, zero_add, excess]
    congr 1
    real_grind

end

end Probability.Analysis.OrnsteinUhlenbeck
