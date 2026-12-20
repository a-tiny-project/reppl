module

public import RePPL.Ch.Exact.Core
public import RePPL.Ch.Carrier.Threshold
public import RePPL.Ch.Exact.Rename
public import RePPL.Ch.Exact.Table
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

namespace Exact.Table.Bind

/-! ### Partial binds -/

def bindRows? {α β : Type} (continuation : α → Option (Table β)) :
    List (α × Term.NNTerm) → Option (List (β × Term.NNTerm))
  | [] => some []
  | row :: rest =>
      do
        let inner ← continuation row.1
        let tail ← bindRows? continuation rest
        pure ((inner.scale row.2).weights ++ tail)

private theorem bindRows?_cons {α β : Type} (continuation : α → Option (Table β))
    (row : α × Term.NNTerm) (rest : List (α × Term.NNTerm)) :
    bindRows? continuation (row :: rest) = (continuation row.1).bind fun inner =>
      (bindRows? continuation rest).map fun tail => (inner.scale row.2).weights ++ tail := by
  simp only [bindRows?]
  cases continuation row.1 with
  | none => rfl
  | some inner => cases bindRows? continuation rest <;> rfl

/-- Rows that succeeded each had a table. -/
private theorem bindRows?_mem {α β : Type} (continuation : α → Option (Table β)) :
    (weights : List (α × Term.NNTerm)) →
      (rows : List (β × Term.NNTerm)) →
      bindRows? continuation weights = some rows →
      ∀ row ∈ weights, ∃ inner, continuation row.1 = some inner
  | [], _, _, _, member => by cases member
  | head :: tail, _, found, row, member => by
      rw [bindRows?_cons] at found
      cases headFound : continuation head.1 with
      | none => simp [headFound] at found
      | some inner =>
          cases tailFound : bindRows? continuation tail with
          | none => simp [headFound, tailFound] at found
          | some tailRows =>
              cases member with
              | head => exact ⟨inner, headFound⟩
              | tail _ member => exact bindRows?_mem continuation tail tailRows tailFound row member

/-- Bind over every row of a table, in order; `bindTable?` runs it over the
rows it keeps. -/
def bindAll? {α β : Type} (source : Table α) (continuation : α → Option (Table β)) :
    Option (Table β) := do
  let rows ← bindRows? continuation source.weights
  pure ⟨rows⟩

/-- Demand-sensitive bind over an ordered table: the continuation runs at the
source's rows of nonnull weight (`Table.prune`) and nowhere else, and any such
row it refuses refuses the bind. A row whose weight is the rational literal
zero (`Table.isNull`) adds nothing to the measure, so it is skipped unread; a
row of any other weight, even one that denotes zero, is kept and read. -/
def bindTable? {α β : Type} (source : Table α) (continuation : α → Option (Table β)) :
    Option (Table β) :=
  bindAll? source.prune continuation

private theorem bindRows?_of_rows {α β : Type} (weights : List (α × Term.NNTerm))
    (kernel : α → Table β) (continuation : α → Option (Table β))
    (equal : ∀ row ∈ weights, continuation row.1 = some (kernel row.1)) :
    bindRows? continuation weights = some ((Table.bind ⟨weights⟩ kernel).weights) := by
  induction weights with
  | nil => rfl
  | cons row rest induction =>
      have restEqual : ∀ row ∈ rest, continuation row.1 = some (kernel row.1) := fun row member =>
        equal row (List.mem_cons_of_mem _ member)
      simp only [bindRows?, equal row (by simp), induction restEqual]
      rfl

/-- A bind over every row needs continuation evidence at each row. -/
private theorem bindAll?_of_rows {α β : Type} (source : Table α) (kernel : α → Table β)
    (continuation : α → Option (Table β))
    (equal : ∀ row ∈ source.weights, continuation row.1 = some (kernel row.1)) :
    bindAll? source continuation = some (Table.bind source kernel) := by
  cases source with
  | mk weights =>
      rw [bindAll?, bindRows?_of_rows weights kernel continuation equal]
      rfl

/-- One row off the front of a bind over every row. -/
private theorem bindAll?_cons {α β : Type} (continuation : α → Option (Table β))
    (row : α × Term.NNTerm) (rest : List (α × Term.NNTerm)) :
    bindAll? ⟨row :: rest⟩ continuation = (continuation row.1).bind fun inner =>
      (bindAll? ⟨rest⟩ continuation).map fun tail =>
        ⟨(inner.scale row.2).weights ++ tail.weights⟩ := by
  simp only [bindAll?, bindRows?]
  cases continuation row.1 with
  | none => rfl
  | some inner =>
      cases bindRows? continuation rest with
      | none => rfl
      | some tail => rfl

/-- A defined bind over every row ran its continuation at every row, and is the
bind of the tables those rows gave. -/
private theorem bindAll?_rows {α β : Type} (source : Table α) (continuation : α → Option (Table β))
    {table : Table β} (defined : bindAll? source continuation = some table) :
    ∃ kernel : α → Table β,
      (∀ row ∈ source.weights, continuation row.1 = some (kernel row.1)) ∧
        table = source.bind kernel := by
  have rows : ∀ row ∈ source.weights, ∃ inner, continuation row.1 = some inner := by
    unfold bindAll? at defined
    cases found : bindRows? continuation source.weights with
    | none => simp [found] at defined
    | some rows => exact bindRows?_mem continuation _ rows found
  have found : ∀ row ∈ source.weights,
      continuation row.1 = some ((continuation row.1).getD 0) := by
    intro row member
    obtain ⟨inner, equal⟩ := rows row member
    rw [equal]
    rfl
  refine ⟨fun value => (continuation value).getD 0, found, ?_⟩
  exact Option.some.inj (defined.symm.trans
    (bindAll?_of_rows source (fun value => (continuation value).getD 0) continuation found))

/-- Bind needs continuation evidence only at the source rows of nonnull weight,
and binds those rows. -/
@[trust_claim] theorem bindTable?_of_prune_rows {α β : Type} (source : Table α)
    (kernel : α → Table β) (continuation : α → Option (Table β))
    (equal : ∀ row ∈ source.prune.weights, continuation row.1 = some (kernel row.1)) :
    bindTable? source continuation = some (Table.bind source.prune kernel) :=
  bindAll?_of_rows source.prune kernel continuation equal

/-- A defined bind ran its continuation at every source row of nonnull weight,
and is the bind of the tables those rows gave. -/
@[trust_claim] theorem bindTable?_rows {α β : Type} (source : Table α)
    (continuation : α → Option (Table β)) {table : Table β}
    (defined : bindTable? source continuation = some table) :
    ∃ kernel : α → Table β,
      (∀ row ∈ source.prune.weights, continuation row.1 = some (kernel row.1)) ∧
        table = source.prune.bind kernel :=
  bindAll?_rows source.prune continuation defined

end Exact.Table.Bind

end RePPL.Ch
