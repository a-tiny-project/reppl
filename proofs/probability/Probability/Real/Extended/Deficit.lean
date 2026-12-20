module

public import Probability.Real.Extended.Multiplication

/-! # Shortfall bounds in truncated subtraction

The shortfall of a mass `m` from one is `1 − m`, in truncated subtraction. Two
masses mixed by weights summing to one lose at most the weighted losses
(`sub_pair_le`), with no bound on the masses. A scaled shortfall bound `s·(1 − m) ≤ R` is the
lower bound `s ≤ R + s·m` on the scaled mass (`scaled_sub_le_iff`).
-/

namespace Probability.Real.ENNReal

open Probability.Algebra

set_option autoImplicit false

/-- A sum of extended nonnegative reals is monotone in its terms. -/
public theorem finSum_le : (count : Nat) → {left right : Fin count → ENNReal} →
    (∀ index, ENNReal.le (left index) (right index)) →
      ENNReal.le (ENNReal.additiveLaws.finSum count left)
        (ENNReal.additiveLaws.finSum count right)
  | 0, _, _, _ => ENNReal.le_refl _
  | count + 1, _, _, included =>
      ENNReal.add_le_add (included 0) (finSum_le count fun index => included index.succ)

/-- Two weights summing to one lose at most their weighted losses. -/
public theorem sub_pair_le {first second firstMass secondMass : ENNReal}
    (total : ENNReal.add first second = ENNReal.one) :
    ENNReal.le
      (ENNReal.sub ENNReal.one
        (ENNReal.add (ENNReal.mul first firstMass) (ENNReal.mul second secondMass)))
      (ENNReal.add (ENNReal.mul first (ENNReal.sub ENNReal.one firstMass))
        (ENNReal.mul second (ENNReal.sub ENNReal.one secondMass))) := by
  apply ENNReal.sub_le_iff_le_add.mpr
  -- 1 = a + b ≤ a((1 − x) + x) + b((1 − y) + y).
  have whole : ENNReal.le ENNReal.one (ENNReal.add
      (ENNReal.mul first (ENNReal.add (ENNReal.sub ENNReal.one firstMass) firstMass))
      (ENNReal.mul second (ENNReal.add (ENNReal.sub ENNReal.one secondMass) secondMass))) := by
    conv => lhs; rw [← total, ← ENNReal.mul_one first, ← ENNReal.mul_one second]
    exact ENNReal.add_le_add (ENNReal.mul_le_mul_left (ENNReal.le_sub_add _ _) _)
      (ENNReal.mul_le_mul_left (ENNReal.le_sub_add _ _) _)
  rw [ENNReal.mul_add, ENNReal.mul_add] at whole
  refine ENNReal.le_trans whole ?_
  rw [ENNReal.add_assoc (ENNReal.mul first (ENNReal.sub ENNReal.one firstMass)),
    ← ENNReal.add_assoc (ENNReal.mul first firstMass),
    ENNReal.add_comm (ENNReal.mul first firstMass),
    ENNReal.add_assoc (ENNReal.mul second (ENNReal.sub ENNReal.one secondMass)),
    ← ENNReal.add_assoc (ENNReal.mul first (ENNReal.sub ENNReal.one firstMass))]
  exact ENNReal.le_refl _

/-- A scaled deficit bound is a lower bound on the scaled mass: for a finite
scale s, s · (1 − m) ≤ R exactly when s ≤ R + s · m. -/
public theorem scaled_sub_le_iff {scale : ENNReal} (scaleFinite : ENNReal.Finite scale)
    (mass bound : ENNReal) :
    ENNReal.le (ENNReal.mul scale (ENNReal.sub ENNReal.one mass)) bound ↔
      ENNReal.le scale (ENNReal.add bound (ENNReal.mul scale mass)) := by
  constructor
  · intro deficit
    have whole : ENNReal.le scale (ENNReal.mul scale ENNReal.one) := by
      rw [ENNReal.mul_one]; exact ENNReal.le_refl _
    refine ENNReal.le_trans whole (ENNReal.le_trans
      (ENNReal.mul_le_mul_left (ENNReal.le_sub_add ENNReal.one mass) scale) ?_)
    rw [ENNReal.mul_add]
    exact ENNReal.add_le_add_right deficit _
  · intro lower
    cases ENNReal.le_total ENNReal.one mass with
    | inl atLeastOne =>
        rw [ENNReal.sub_eq_zero_iff_le.mpr atLeastOne, ENNReal.mul_zero]
        exact ENNReal.zero_le _
    | inr atMostOne =>
        have massFinite : ENNReal.Finite mass := ENNReal.finite_of_le atMostOne True.intro
        refine ENNReal.le_of_add_le_add_right_of_finite
          (ENNReal.mul_finite scaleFinite massFinite) ?_
        rw [← ENNReal.mul_add, ENNReal.sub_add_cancel atMostOne, ENNReal.mul_one]
        exact lower

end Probability.Real.ENNReal
