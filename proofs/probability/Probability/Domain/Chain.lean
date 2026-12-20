module

public import Probability.Domain.Order

/-!
# Chain suprema

Facts about suprema of increasing `ω`-chains that hold in every CPO: a chain
is increasing when each step is, dropping finitely many stages keeps the
supremum, a chain constant from some stage on has that constant as its
supremum, and a doubly increasing family has the supremum of its diagonal.
-/

set_option autoImplicit false

namespace Probability.Domain.CPO

public section

universe u

variable {α : Type u}

/-- A sequence that increases at each step is a chain. -/
theorem chain_of_succ (D : CPO α) {chain : Nat → α}
    (step : ∀ index, D.le (chain index) (chain (index + 1))) : D.Chain chain := by
  intro first second before
  induction before with
  | refl => exact D.refl _
  | step _ below => exact D.trans below (step _)

/-- Dropping the first `offset` stages keeps the supremum. -/
theorem sup_shift (D : CPO α) (chain : Nat → α) (increasing : D.Chain chain) (offset : Nat) :
    D.sup chain increasing = D.sup (fun index => chain (index + offset))
      (fun _ _ before => increasing _ _ (Nat.add_le_add_right before offset)) :=
  D.antisymm
    (D.sup_least _ _ _ (fun index => D.trans (increasing _ _ (Nat.le_add_right index offset))
      (D.below_sup (fun index => chain (index + offset)) _ index)))
    (D.sup_least _ _ _ (fun index => D.below_sup chain increasing (index + offset)))

/-- A chain constant from some stage on has that constant as its supremum. -/
theorem sup_eventually (D : CPO α) (chain : Nat → α) (increasing : D.Chain chain)
    (offset : Nat) (value : α) (constant : ∀ index, chain (index + offset) = value) :
    D.sup chain increasing = value :=
  D.antisymm
    (D.sup_least _ _ _ (fun index => by
      rw [← constant index]
      exact increasing _ _ (Nat.le_add_right index offset)))
    (by rw [← constant 0]; exact D.below_sup chain increasing _)

/-- A family increasing in both indices has the supremum of its diagonal. -/
theorem sup_diagonal (D : CPO α) (family : Nat → Nat → α)
    (increasing : ∀ {first first' second second'}, first ≤ first' → second ≤ second' →
      D.le (family first second) (family first' second')) :
    D.sup (fun first => D.sup (fun second => family first second)
        (fun _ _ before => increasing (Nat.le_refl first) before))
      (fun _ _ before => D.sup_mono (fun second => increasing before (Nat.le_refl second))) =
      D.sup (fun index => family index index) (fun _ _ before => increasing before before) :=
  D.antisymm
    (D.sup_least _ _ _ (fun first => D.sup_least _ _ _ (fun second =>
      D.trans (increasing (Nat.le_max_left first second) (Nat.le_max_right first second))
        (D.below_sup (fun index => family index index) _ (max first second)))))
    (D.sup_least _ _ _ (fun index => D.trans
      (D.below_sup (fun second => family index second) _ index)
      (D.below_sup (fun first => D.sup (fun second => family first second) _) _ index)))

end

end Probability.Domain.CPO
