module

public import Probability.Algebra.Sum

/-! # Sums of naturals

Addition on ℕ as additive laws, so finite sums of naturals reduce in the kernel,
and each term of such a sum is at most the sum.
-/

namespace Probability.Algebra.AdditiveCommutativeMonoidLaws

set_option autoImplicit false

/-- Addition on ℕ, for sums the kernel reduces. -/
@[expose, reducible] public def nat : AdditiveCommutativeMonoidLaws Nat where
  zero := 0
  add := Nat.add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  add_zero := Nat.add_zero

/-- Each term of a sum of naturals is at most the sum. -/
public theorem le_finSum_nat : (count : Nat) → (values : Fin count → Nat) → (index : Fin count) →
    values index ≤ nat.finSum count values
  | 0, _, index => index.elim0
  | count + 1, values, index => by
      show values index ≤ values 0 + nat.finSum count (fun other => values other.succ)
      cases index using Fin.cases with
      | zero => exact Nat.le_add_right _ _
      | succ index =>
          exact Nat.le_trans (le_finSum_nat count (fun other => values other.succ) index)
            (Nat.le_add_left _ _)

end Probability.Algebra.AdditiveCommutativeMonoidLaws
