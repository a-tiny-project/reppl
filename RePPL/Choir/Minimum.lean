module

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Minimum

open Std

variable {α β : Type} [LE β] [DecidableLE β]

def prefer (current next : α × β) : α × β :=
  if current.2 ≤ next.2 then current else next

def consider {m : Type → Type} [Monad m] (price : α → m β)
    (best : α × β) (x : α) : m (α × β) := do
  return prefer best (x, ← price x)

def select {m : Type → Type} [Monad m] (price : α → m β) (xs : List α) : m (Option α) := do
  let x :: xs := xs | return none
  let best ← xs.foldlM (consider price) (x, ← price x)
  return some best.1

variable {ε : Type} {price : α → Except ε β} {xs : List α} [Std.IsLinearPreorder β]

private theorem bestCost {current best : α × β} (known : price current.1 = .ok current.2)
    (found : xs.foldlM (consider price) current = .ok best) :
    best.1 ∈ current.1 :: xs ∧ price best.1 = .ok best.2 ∧
      best.2 ≤ current.2 ∧ ∀ x ∈ xs, ∃ cost, price x = .ok cost ∧ best.2 ≤ cost := by
  induction xs generalizing current with
  | nil =>
    cases found
    simp [known]
  | cons x xs ih =>
    rw [List.foldlM_cons] at found
    unfold consider at found
    cases hx : price x <;> rw [hx] at found
    · cases found
    rename_i cost
    let next := prefer current (x, cost)
    have better : (next.1 = current.1 ∨ next.1 = x) ∧ price next.1 = .ok next.2 ∧
        next.2 ≤ current.2 ∧ next.2 ≤ cost := by
      unfold next prefer
      split
      · exact ⟨Or.inl rfl, known, le_refl _, by assumption⟩
      · exact ⟨Or.inr rfl, hx, le_total.resolve_left (by assumption), le_refl _⟩
    obtain ⟨member, value, bound, rest⟩ := ih (current := next) better.2.1 found
    refine ⟨?_, value, le_trans bound better.2.2.1, ?_⟩
    · rcases List.mem_cons.mp member with eq | tail
      · rw [eq]
        simp only [List.mem_cons]
        exact better.1.imp_right Or.inl
      · exact .tail _ (.tail _ tail)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨_, hx, le_trans bound better.2.2.2⟩
    exact rest y h

theorem select_spec {winner : α} (selected : select price xs = .ok (some winner)) :
    winner ∈ xs ∧ ∃ cost, price winner = .ok cost ∧
      ∀ x ∈ xs, ∃ other, price x = .ok other ∧ cost ≤ other := by
  cases xs with
  | nil => cases selected
  | cons x xs =>
    unfold select at selected
    dsimp only at selected
    cases hx : price x <;> rw [hx] at selected
    · cases selected
    rename_i cost
    change (do
      let best ← xs.foldlM (consider price) (x, cost)
      return some best.1) = _ at selected
    cases hf : xs.foldlM (consider price) (x, cost) <;>
      rw [hf] at selected
    · cases selected
    cases selected
    obtain ⟨member, value, bound, rest⟩ := bestCost (current := (x, cost)) (price := price) hx hf
    refine ⟨member, _, value, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨_, hx, bound⟩
    exact rest y h

end RePPL.Choir.Minimum
