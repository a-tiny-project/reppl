module

public import Probability.Analysis.Gaussian.Cdf.Logarithm
public import Probability.Analysis.Real.Convex
import Probability.Real.Grind

set_option autoImplicit false

namespace Probability.Analysis.Gaussian

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Real (Carrier)
open Probability.Analysis.Real

noncomputable section

local notation "φ(" x ")" => NNReal.toReal (density zero one x)

private theorem left_limit {f : Carrier → Carrier} {scale : Carrier}
    (nonnegative : le zero scale)
    (mono : ∀ x y, le x y → le (f x) (f y))
    (bound : ∀ x, le x zero → le (neg (mul scale φ(x))) (f x)) (x : Carrier) :
    le zero (f x) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,bx,b0⟩ : ∃ b, le b x ∧ le b zero := by
    rcases le_total x zero with h|h
    · exact ⟨x,le_refl _,h⟩
    · exact ⟨zero,h,le_refl _⟩
  let w := neg (f x)
  have wx : lt zero w := by
    have := lt_of_not_le bad
    unfold w
    real_grind
  let d := div (add scale one) w
  have dp : lt zero d := div_positive (by have := one_positive; real_grind) wx
  have dw : mul w d = add scale one := by
    rw [mul_comm]
    exact div_mul_cancel _ (nonzero_of_positive wx)
  let g := fun t => sub (mul scale (cdf t)) (mul w t)
  have dg (t) : HasDerivative g t (sub (mul scale φ(t)) w) := by
    have r := hasDerivative_sub (hasDerivative_smul scale (hasDerivative_cdf t))
      (hasDerivative_smul w (hasDerivative_identity t))
    rw [mul_one] at r
    exact r
  have rising := le_of_hasDerivative_nonnegative_closed (show le (sub b d) b by real_grind) dg
    (fun t _ h => by
      have l := bound t (le_trans (le_of_lt h) b0)
      have u := mono t x (le_trans (le_of_lt h) bx)
      unfold w
      real_grind)
  have lo := mul_nonnegative nonnegative (cdf_nonnegative (sub b d))
  have hi := mul_le_mul_nonnegative_left (cdf_le_one b) nonnegative
  have := one_positive
  unfold g at rising
  real_grind

private def scale (x : Carrier) := add one (mul x x)

private theorem scale_pos (x : Carrier) : lt zero (scale x) := by
  have := mul_self_nonnegative x
  have := one_positive
  unfold scale
  real_grind

private def estimate (x : Carrier) := add (cdf x) (div (mul x φ(x)) (scale x))

private theorem density_slope (x : Carrier) :
    HasDerivative (fun t => φ(t)) x (neg (mul φ(x) x)) := by
  have h := hasDerivative_density_value zero one x one_positive
  rw [sub_zero,div_one] at h
  exact h

private theorem estimate_slope (x : Carrier) :
    HasDerivative estimate x (div (add φ(x) φ(x)) (mul (scale x) (scale x))) := by
  have pos := scale_pos x
  have nz := nonzero_of_positive pos
  have h := hasDerivative_add (hasDerivative_cdf x)
    (hasDerivative_div (hasDerivative_mul (hasDerivative_identity x) (density_slope x))
      (hasDerivative_add (hasDerivative_const one x)
        (hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x))) nz)
  refine Eq.mp ?_ h
  unfold estimate scale
  unfold scale at pos
  congr 1
  apply mul_right_cancel_of_nonzero (nonzero_of_positive (mul_positive pos pos))
  rw [add_mul,div_mul_cancel _ (nonzero_of_positive (mul_positive pos pos)),
    div_mul_cancel _ (nonzero_of_positive (mul_positive pos pos))]
  real_grind

private theorem estimate_nonnegative (x : Carrier) :
    le zero (add (mul (scale x) (cdf x)) (mul x φ(x))) := by
  have h : le zero (estimate x) := by
    apply left_limit (scale := one) (le_of_lt one_positive) _ _ x
    · intro a b h
      exact le_of_hasDerivative_nonnegative_closed h estimate_slope (fun t _ _ => le_of_lt
        (div_positive (add_positive (density_positive _ _ one_positive _)
          (density_positive _ _ one_positive _)) (mul_positive (scale_pos t) (scale_pos t))))
    · intro t _
      have sp := scale_pos t
      have h1 := mul_self_nonnegative (add t one)
      have h2 := mul_self_nonnegative t
      have h3 := one_positive
      have combined : le zero (add t (scale t)) := by unfold scale; real_grind
      have product := mul_nonnegative combined (le_of_lt (density_positive zero one one_positive t))
      have rest := mul_nonnegative (cdf_nonnegative t) (le_of_lt sp)
      apply Classical.byContradiction
      intro bad
      have scaled := mul_lt_mul_positive_right (lt_of_not_le bad) sp
      unfold estimate at scaled
      rw [add_mul,div_mul_cancel _ (nonzero_of_positive sp)] at scaled
      real_grind
  have out := mul_nonnegative h (le_of_lt (scale_pos x))
  unfold estimate at out
  rwa [add_mul,div_mul_cancel _ (nonzero_of_positive (scale_pos x)),mul_comm (cdf x)] at out

private def residual (x : Carrier) :=
  sub (sub (mul (cdf x) (cdf x)) (mul x (mul (cdf x) φ(x)))) (mul φ(x) φ(x))

private theorem residual_slope (x : Carrier) :
    HasDerivative residual x (mul φ(x) (add (mul (scale x) (cdf x)) (mul x φ(x)))) := by
  have a := hasDerivative_cdf x
  have b := density_slope x
  have h := hasDerivative_sub
    (hasDerivative_sub (hasDerivative_mul a a)
      (hasDerivative_mul (hasDerivative_identity x) (hasDerivative_mul a b)))
    (hasDerivative_mul b b)
  refine Eq.mp ?_ h
  unfold residual scale
  congr 1
  real_grind

private theorem residual_nonnegative (x : Carrier) : le zero (residual x) := by
  let m := NNReal.ofReal (inverse (normalizer one).toReal)
  apply left_limit (scale := m.toReal) m.property _ _ x
  · intro a b h
    exact le_of_hasDerivative_nonnegative_closed h residual_slope (fun t _ _ =>
      mul_nonnegative (le_of_lt (density_positive zero one one_positive t)) (estimate_nonnegative t))
  · intro t h
    have hp := le_of_lt (density_positive zero one one_positive t)
    have up : le φ(t) m.toReal := density_bound one one_positive zero t
    have z := mul_le_mul_nonnegative_right up hp
    have a := mul_self_nonnegative (cdf t)
    have b := mul_le_mul_nonnegative_right h (mul_nonnegative (cdf_nonnegative t) hp)
    unfold residual
    real_grind

@[expose] public def inverseMills (x : Carrier) := div φ(x) (cdf x)

public theorem hasDerivative_inverseMills (x : Carrier) :
    HasDerivative inverseMills x (neg (mul (inverseMills x) (add x (inverseMills x)))) := by
  have nz := nonzero_of_positive (cdf_positive x)
  have h := hasDerivative_div (density_slope x) (hasDerivative_cdf x) nz
  unfold inverseMills
  rw [div_eq_mul_inverse,inverse_mul nz nz] at h
  simp only [div_eq_mul_inverse]
  refine Eq.mp ?_ h
  congr 1
  real_grind

public theorem inverseMills_curvature (x : Carrier) :
    le (mul (inverseMills x) (add x (inverseMills x))) one := by
  let a := inverseMills x
  have h : mul a (cdf x) = φ(x) := div_mul_cancel _ (nonzero_of_positive (cdf_positive x))
  have prod := residual_nonnegative x
  unfold residual at prod
  rw [← h] at prod
  apply Classical.byContradiction
  intro bad
  have pos := cdf_positive x
  have lifted := mul_lt_mul_positive_right (lt_of_not_le bad) (mul_positive pos pos)
  change lt _ (mul (mul a (add x a)) _) at lifted
  real_grind

public theorem logCdf_quadratic (x y : Carrier) :
    le (sub (add (logCdf x) (mul (inverseMills x) (sub y x)))
      (half (mul (sub y x) (sub y x)))) (logCdf y) := by
  let g := fun t => add (logCdf t) (mul (half one) (mul t t))
  let slope := fun t => add (inverseMills t) t
  have dg (t) : HasDerivative g t (slope t) := by
    have h := hasDerivative_add (hasDerivative_logCdf t)
      (hasDerivative_smul (half one) (hasDerivative_mul (hasDerivative_identity t) (hasDerivative_identity t)))
    rw [one_mul,mul_one,mul_add,← add_mul,add_half,one_mul] at h
    exact h
  have ddg (t) := hasDerivative_add (hasDerivative_inverseMills t) (hasDerivative_identity t)
  have mono (a b) (h : le a b) : le (slope a) (slope b) := by
    apply le_of_hasDerivative_nonnegative_closed h ddg
    intro t _ _
    have := inverseMills_curvature t
    real_grind
  have tangent := supporting_line dg mono x y
  unfold g slope at tangent
  clear dg ddg mono
  have twice (t : Carrier) : add (mul (half one) (mul t t)) (mul (half one) (mul t t)) = mul t t := by
    rw [← add_mul, add_half, one_mul]
  have hx := twice x
  have hy := twice y
  clear twice
  have e := add_half (mul (sub y x) (sub y x))
  real_grind

end

end Probability.Analysis.Gaussian
