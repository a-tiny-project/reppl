import RePPL.Ch.HigherOrder.MemoCollapse

set_option autoImplicit false

/-! # Seatings as assignments

A seating lists the label each item sits at, in item order. An assignment of
`n` items holds the same labels as a tensor of keys, one slot per item. The
first `count` slots spell a seating (`seatingOf`), and seating one more item
writes its label at its slot (`seatAt`). Both read as the Lean operations on
the assignment's slots (`keysOf_apply`, `seatAt_apply`).
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

variable {n : Nat}

/-- The keys of the listed items, in order. -/
def keysOf {current : Ctx} (assignment : Val current (Assignment n)) (items : List (Fin n)) :
    Val current (.list .nat) :=
  items.foldr (fun item rest => .listCons (MemoBlock.itemKey assignment item) rest) .listNil

/-- The seating the first `count` items spell. -/
abbrev seatingOf {current : Ctx} (assignment : Val current (Assignment n)) (count : Nat) :
    Val current (.list .nat) :=
  keysOf assignment ((List.finRange n).take count)

/-- The assignment with one item's key replaced. -/
def seatAt {current : Ctx} (assignment : Val current (Assignment n)) (item : Fin n)
    (key : Val current .nat) : Val current (Assignment n) :=
  .tabulate (.ite (.indexEq (.var .head) (.literal (.index [n]) (item, ()))) (key.weaken _)
    (.tensorIndex (assignment.weaken _) (.var .head)))

theorem keysOf_interpretable {current : Ctx} {assignment : Val current (Assignment n)}
    (assignmentI : Interpretable assignment) : ∀ items : List (Fin n), Interpretable (keysOf assignment items)
  | [] => True.intro
  | _ :: items => ⟨⟨assignmentI, True.intro⟩, keysOf_interpretable assignmentI items⟩

theorem seatAt_interpretable {current : Ctx} {assignment : Val current (Assignment n)} {key : Val current .nat}
    (assignmentI : Interpretable assignment) (keyI : Interpretable key) (item : Fin n) :
    Interpretable (seatAt assignment item key) :=
  ⟨⟨True.intro, True.intro⟩, keyI.rename _, assignmentI.rename _, True.intro⟩

/-- The keys of the listed items, read off the assignment. -/
theorem keysOf_apply {current : Ctx} {assignment : Val current (Assignment n)}
    (assignmentI : Interpretable assignment) (input : (environment current).Carrier) :
    ∀ (items : List (Fin n)) (interpretable : Interpretable (keysOf assignment items)),
      interpret (keysOf assignment items) interpretable input =
        items.map fun item => interpret assignment assignmentI input (item, ())
  | [], _ => rfl
  | item :: items, interpretable =>
      congrArg (List.cons _) (keysOf_apply assignmentI input items interpretable.2)

/-- The replaced slot holds the key, and every other slot is unchanged. -/
theorem seatAt_apply {current : Ctx} {assignment : Val current (Assignment n)} {key : Val current .nat}
    (assignmentI : Interpretable assignment) (keyI : Interpretable key) (item : Fin n)
    (interpretable : Interpretable (seatAt assignment item key)) (input : (environment current).Carrier)
    (index : Shape.Index [n]) :
    interpret (seatAt assignment item key) interpretable input index =
      if index = (item, ()) then interpret key keyI input else interpret assignment assignmentI input index := by
  have weakI : Interpretable (assignment.weaken (.index [n])) := assignmentI.rename _
  have keyWeakI : Interpretable (key.weaken (.index [n])) := keyI.rename _
  have bodyI : Interpretable (Phrase.ite (.indexEq (.var .head) (.literal (.index [n]) (item, ())))
      (key.weaken (.index [n])) (.tensorIndex (assignment.weaken (.index [n])) (.var .head))) := by parts
  change interpret _ bodyI (index, input) = _
  rw [MemoBlock.interpret_ite_apply bodyI (by parts) keyWeakI (by parts)]
  change cond (Shape.indexEqual [n] index (item, ())) (interpret (key.weaken _) keyWeakI (index, input))
    (interpret (assignment.weaken (.index [n])) weakI (index, input) index) = _
  rw [show interpret (key.weaken (.index [n])) keyWeakI (index, input) = interpret key keyI input from
      interpret_rename_at key keyI _ keyWeakI _ input (fun _ => rfl),
    show interpret (assignment.weaken (.index [n])) weakI (index, input) = interpret assignment assignmentI input from
      interpret_rename_at assignment assignmentI _ weakI _ input (fun _ => rfl)]
  by_cases same : index = (item, ())
  · rw [ite_eq_left same, (Shape.indexEqual_iff).mpr same]; rfl
  · rw [ite_eq_right same, show Shape.indexEqual [n] index (item, ()) = false from
      Bool.eq_false_iff.mpr fun equal => same (Shape.indexEqual_iff.mp equal)]; rfl

end RePPL.Examples.CollapsedFilter
