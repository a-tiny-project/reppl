module

public import Probability.Algebra.Sum.Nat
public import Probability.Real.Extended.Conversion

/-! # Naturals and their ratios in the extended nonnegative reals

`natural n` is `n` as a finite extended nonnegative real. It sends ℕ's sums,
products and order to ENNReal's, so a bound stated over ℕ transfers term by
term. `ratio n d` is `n / d`: times `d` it gives `n` when `d` is positive, and
it is below one when `n < d`.
-/

namespace Probability.Real.ENNReal

open Probability.Algebra

set_option autoImplicit false

/-- A natural number as an extended nonnegative real. -/
@[expose] public def natural (count : Nat) : ENNReal :=
  ofRat (count : Rat) Rat.natCast_nonneg

public theorem natural_finite (count : Nat) : Finite (natural count) := True.intro

public theorem natural_zero : natural 0 = zero :=
  (congrArg finite (NNReal.ofRat_congr (by decide : ((0 : Nat) : Rat) = 0))).trans ofRat_zero

public theorem natural_one : natural 1 = one :=
  (congrArg finite (NNReal.ofRat_congr (by decide : ((1 : Nat) : Rat) = 1))).trans ofRat_one

public theorem natural_add (left right : Nat) :
    natural (left + right) = add (natural left) (natural right) :=
  (congrArg finite (NNReal.ofRat_congr (Rat.natCast_add left right))).trans
    (ofRat_add _ _ Rat.natCast_nonneg Rat.natCast_nonneg)

public theorem natural_mul (left right : Nat) :
    natural (left * right) = mul (natural left) (natural right) :=
  (congrArg finite (NNReal.ofRat_congr (Rat.natCast_mul left right))).trans
    (ofRat_mul _ _ Rat.natCast_nonneg Rat.natCast_nonneg)

public theorem natural_le {left right : Nat} (included : left ≤ right) :
    le (natural left) (natural right) :=
  (ofRat_le_iff _ _ _ _).mpr (Rat.natCast_le_natCast.mpr included)

public theorem natural_positive {count : Nat} (positive : 0 < count) :
    lt zero (natural count) := by
  rw [← natural_zero]
  exact (ofRat_lt_iff _ _ _ _).mpr (Rat.natCast_lt_natCast.mpr positive)

/-- A sum of naturals is the sum of their images. -/
public theorem natural_finSum (count : Nat) (values : Fin count → Nat) :
    natural (AdditiveCommutativeMonoidLaws.nat.finSum count values) =
      additiveLaws.finSum count fun index => natural (values index) :=
  AdditiveCommutativeMonoidLaws.finSum_hom AdditiveCommutativeMonoidLaws.nat additiveLaws natural
    natural_zero natural_add count values

private theorem natCast_inv_nonneg : (count : Nat) → 0 ≤ ((count : Rat))⁻¹
  | 0 => by
      rw [show ((0 : Nat) : Rat) = 0 from by decide, Rat.inv_zero]
      exact Rat.le_refl
  | count + 1 => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos count)))

/-- The ratio `numerator / denominator` of two naturals. -/
@[expose] public noncomputable def ratio (numerator denominator : Nat) : ENNReal :=
  ofRat ((numerator : Rat) / (denominator : Rat))
    (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (natCast_inv_nonneg denominator))

public theorem ratio_mul (numerator : Nat) {denominator : Nat} (positive : 0 < denominator) :
    mul (ratio numerator denominator) (natural denominator) = natural numerator := by
  unfold ratio natural
  rw [← ofRat_mul]
  exact congrArg finite (NNReal.ofRat_congr
    (Rat.div_mul_cancel fun zero =>
      Nat.pos_iff_ne_zero.mp positive (Rat.natCast_eq_zero_iff.mp zero)))

public theorem ratio_lt_one {numerator denominator : Nat} (below : numerator < denominator) :
    lt (ratio numerator denominator) one := by
  unfold ratio
  rw [← ofRat_one]
  refine (ofRat_lt_iff _ _ _ _).mpr ?_
  refine (Rat.div_lt_iff (Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) below))).mpr ?_
  rw [Rat.one_mul]
  exact Rat.natCast_lt_natCast.mpr below

end Probability.Real.ENNReal
