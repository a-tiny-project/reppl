module

public import RePPL.Choir.Minimum

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Minimum

variable {α β δ ε : Type} [LE β] [DecidableLE β] {xs : List α}
  {observe : α → Except ε δ} {values : List δ}

@[macro_inline] def selectMeasured (_ : xs.mapM observe = .ok values) (price : α → δ → β) :
    Except ε (Option α) := do
  let result ← select (fun pair : α × δ => pure (price pair.1 pair.2)) (xs.zip values)
  return result.map Prod.fst

private theorem measured_cons {x : α} (known : (x :: xs).mapM observe = .ok values) :
    ∃ v vs, observe x = pure v ∧ xs.mapM observe = .ok vs ∧ values = v :: vs := by
  rw [List.mapM_cons] at known
  cases h : observe x <;> rw [h] at known
  · cases known
  cases ht : xs.mapM observe <;> rw [ht] at known <;> cases known
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem fold_measured (known : xs.mapM observe = .ok values) (price : α → δ → β)
    (start : (α × δ) × β) :
    (do
      let best ← (xs.zip values).foldlM (consider fun p => (pure (price p.1 p.2) : Except ε β)) start
      return some best.1.1) =
    (do
      let best ← xs.foldlM (consider fun x => price x <$> observe x) (start.1.1, start.2)
      return some best.1) := by
  induction xs generalizing values start with
  | nil => cases known; rfl
  | cons x xs ih =>
    obtain ⟨v, vs, first, rest, rfl⟩ := measured_cons known
    rw [List.zip_cons_cons, List.foldlM_cons, List.foldlM_cons]
    have step := ih rest (prefer start ((x, v), price x v))
    by_cases keep : start.2 ≤ price x v <;>
      simpa [consider, first, prefer, keep] using step

theorem selectMeasured_eq (known : xs.mapM observe = .ok values) (price : α → δ → β) :
    selectMeasured known price = select (fun x => price x <$> observe x) xs := by
  cases xs with
  | nil => cases known; rfl
  | cons x xs =>
    obtain ⟨v, vs, first, rest, rfl⟩ := measured_cons known
    unfold selectMeasured select
    rw [List.zip_cons_cons]
    dsimp only
    rw [first]
    simpa using fold_measured rest price ((x, v), price x v)

end RePPL.Choir.Minimum
