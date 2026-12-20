module

public import Init
public import Init.Data.List.FinRange

set_option autoImplicit false

namespace Probability.Discrete.List

public section

/-- A gated fold folds the items its gate lets through. -/
theorem foldr_gate {α β : Type} (gate : α → Prop) [DecidablePred gate] (step : α → β → β)
    (start : β) (items : List α) :
    items.foldr (fun item accumulated => if gate item then step item accumulated else accumulated) start =
      (items.filter fun item => decide (gate item)).foldr step start := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    by_cases inside : gate item <;> simp [inside, ih]

/-- The first `count` items come before item `count`. -/
theorem lt_of_mem_take_finRange {n count : Nat} {item : Fin n} (member : item ∈ (List.finRange n).take count) :
    item.val < count := by
  obtain ⟨index, bound, same⟩ := List.mem_take_iff_getElem.mp member
  subst same
  simp only [List.getElem_finRange, Fin.val_cast] at *
  omega


end

end Probability.Discrete.List
