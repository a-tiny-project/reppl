module

public import Init

set_option autoImplicit false

namespace Probability.Discrete.Nat

public section

theorem blt_decide (left right : Nat) : Nat.blt left right = decide (left < right) :=
  Bool.eq_iff_iff.mpr (by simp only [Nat.blt_eq, decide_eq_true_eq])

theorem beq_decide (left right : Nat) : Nat.beq left right = decide (left = right) :=
  Bool.eq_iff_iff.mpr (by simp only [Nat.beq_eq, decide_eq_true_eq])

end

end Probability.Discrete.Nat
