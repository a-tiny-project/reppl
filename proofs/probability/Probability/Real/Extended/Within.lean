module

public import Probability.Real.Extended.Multiplication
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Real.ENNReal

structure Within (a b error : ENNReal) : Prop where
  left : le a (add error b)
  right : le b (add error a)

namespace Within

variable {a b c d e δ : ENNReal}

theorem symm (h : Within a b e) : Within b a e := ⟨h.right, h.left⟩

theorem mono (h : Within a b e) (larger : le e δ) : Within a b δ :=
  ⟨le_trans h.left (add_le_add_right larger _), le_trans h.right (add_le_add_right larger _)⟩

@[trust_claim] theorem zero_iff : Within a b zero ↔ a = b := by
  constructor
  · rintro ⟨l, r⟩
    rw [zero_add] at l r
    exact le_antisymm l r
  · rintro rfl
    exact ⟨by rw [zero_add]; exact le_refl _, by rw [zero_add]; exact le_refl _⟩

theorem refl (a e : ENNReal) : Within a a e :=
  (zero_iff.mpr rfl).mono (zero_le _)

@[trust_claim] theorem add_iff (finite : Finite a) :
    Within a (add a b) e ↔ le b e := by
  constructor
  · intro h
    apply le_of_add_le_add_left_of_finite finite
    rw [add_comm a e]
    exact h.right
  · intro h
    constructor
    · rw [add_comm e]
      exact le_trans (le_self_add a b) (le_self_add _ e)
    · rw [add_comm e]
      exact add_le_add_left h a

theorem top (a b : ENNReal) : Within a b ENNReal.top :=
  ⟨by rw [top_add]; exact le_top _, by rw [top_add]; exact le_top _⟩

theorem finite_right (h : Within a b e) (start : Finite a) (budget : Finite e) : Finite b :=
  finite_of_le h.right (add_finite budget start)

@[trust_claim] theorem trans (first : Within a b e) (next : Within b c δ) :
    Within a c (add e δ) := by
  constructor
  · rw [add_assoc]
    exact le_trans first.left (add_le_add_left next.left e)
  · rw [add_comm e, add_assoc]
    exact le_trans next.right (add_le_add_left first.right δ)

@[trust_claim] theorem plus (first : Within a b e) (next : Within c d δ) :
    Within (add a c) (add b d) (add e δ) := by
  constructor
  · rw [add_add_comm]
    exact add_le_add first.left next.left
  · rw [add_add_comm]
    exact add_le_add first.right next.right

@[trust_claim] theorem scale (h : Within a b e) (k : ENNReal) :
    Within (mul k a) (mul k b) (mul k e) := by
  constructor
  · rw [← mul_add]
    exact mul_le_mul_left h.left k
  · rw [← mul_add]
    exact mul_le_mul_left h.right k

@[trust_claim] theorem unscale {k : ENNReal} (finite : Finite k) (positive : lt zero k)
    (h : Within (mul k a) (mul k b) (mul k e)) : Within a b e := by
  have left := h.left
  have right := h.right
  rw [← mul_add] at left right
  exact ⟨(mul_le_mul_left_iff finite positive).mp left, (mul_le_mul_left_iff finite positive).mp right⟩

end Within

end Probability.Real.ENNReal
