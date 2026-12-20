module

public import Probability.Measure.Convergence
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Real Probability.Analysis.Real

universe u

variable {b r ε : Carrier}

private theorem ratio_deviation (he : le zero ε) (x y : Carrier)
    (far : le ε (abs (sub (div x y) r))) :
    le (mul ε b) (add (abs (sub x (mul r b))) (mul (add (abs r) ε) (abs (sub y b)))) := by
  have scaled : le (mul ε (abs y)) (abs (sub x (mul r y))) := by
    by_cases hy : y = zero
    · rw [hy, abs_of_nonnegative (le_refl zero), mul_zero]
      exact abs_nonnegative _
    have h := mul_le_mul_nonnegative_left far (abs_nonnegative y)
    rw [← abs_mul, mul_sub, mul_div_cancel _ hy, mul_comm y r, mul_comm (abs y)] at h
    exact h
  have total := abs_add_le (sub x (mul r b)) (mul r (sub b y))
  rw [show add (sub x (mul r b)) (mul r (sub b y)) = sub x (mul r y) by real_grind,
    abs_mul, abs_sub_comm b y] at total
  have gap : le b (add (abs y) (abs (sub y b))) := by
    have a := le_abs y
    have d := le_abs (sub b y)
    rw [abs_sub_comm] at d
    real_grind
  have bound := mul_le_mul_nonnegative_left gap he
  rw [mul_add] at bound
  real_grind

private theorem square_sum (a c d : Carrier) :
    le (mul (add (abs a) (mul c (abs d))) (add (abs a) (mul c (abs d))))
      (mul (selection.ofRat 2) (add (mul a a) (mul (mul c c) (mul d d)))) := by
  have p := mul_self_nonnegative (sub (abs a) (mul c (abs d)))
  have abs_sq (x : Carrier) : mul (abs x) (abs x) = mul x x := by
    rw [← abs_mul, abs_of_nonnegative (mul_self_nonnegative x)]
  rw [← abs_sq a, ← abs_sq d]
  real_grind

private theorem ratio_deviation_sq (he : le zero ε) (hb : le zero b) (x y : Carrier)
    (far : le ε (abs (sub (div x y) r))) :
    le (mul (mul ε b) (mul ε b))
      (mul (selection.ofRat 2) (add (mul (sub x (mul r b)) (sub x (mul r b)))
        (mul (mul (add (abs r) ε) (add (abs r) ε)) (mul (sub y b) (sub y b))))) := by
  have bound := ratio_deviation (b := b) he x y far
  have pos := mul_nonnegative he hb
  exact le_trans (mul_le_mul_nonnegative_right bound pos) (le_trans
    (mul_le_mul_nonnegative_left bound (le_trans pos bound)) (square_sum _ _ _))

@[trust_claim] theorem ratio_tail {α : Type u} {X : Space α} {μ : Measure X}
    {A B : α → Carrier} {a d : Carrier} (he : le zero ε) (hb : le zero b)
    (numerator : HasRealIntegral μ
      (fun x => mul (sub (A x) (mul r b)) (sub (A x) (mul r b))) a)
    (denominator : HasRealIntegral μ (fun x => mul (sub (B x) b) (sub (B x) b)) d) :
    ENNReal.le (ENNReal.mul (ENNReal.ofReal (mul (mul ε b) (mul ε b)))
      (μ (farEvent (fun x => div (A x) (B x)) r ε)))
      (ENNReal.ofReal (mul (selection.ofRat 2)
        (add a (mul (mul (add (abs r) ε) (add (abs r) ε)) d)))) := by
  let c := add (abs r) ε
  let cost := fun x => mul (selection.ofRat 2) (add (mul (sub (A x) (mul r b)) (sub (A x) (mul r b)))
    (mul (mul c c) (mul (sub (B x) b) (sub (B x) b))))
  have integral : HasRealIntegral μ cost (mul (selection.ofRat 2) (add a (mul (mul c c) d))) :=
    (numerator.add (denominator.smul (mul c c))).smul _
  have nonneg : ∀ x, le zero (cost x) := fun _ =>
    mul_nonnegative ofRat_two_positive.1 (add_nonnegative (mul_self_nonnegative _)
      (mul_nonnegative (mul_self_nonnegative _) (mul_self_nonnegative _)))
  rw [← integral.lintegral_ofReal nonneg]
  refine ENNReal.le_trans (ENNReal.mul_le_mul_left (Measure.mono μ ?_) _)
    (Measure.markov μ (ofReal_measurable.comp integral.measurable) _)
  intro x far
  exact ENNReal.ofReal_monotone (ratio_deviation_sq he hb _ _ far)

end Probability.Measure
