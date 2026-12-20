module

public import RePPL.Ch.Exact.Table.Bind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Table.Success

def Defined {α : Type} (result : Option α) : Prop := ∃ value, result = some value

def Succeeds {α : Type} (post : α → Prop) (result : Option (Table α)) : Prop :=
  ∃ table, result = some table ∧ ∀ row ∈ table.prune.weights, post row.1

theorem Succeeds.defined {α : Type} {post : α → Prop} {result : Option (Table α)}
    (ran : Succeeds post result) : Defined result := by
  obtain ⟨table, found, _⟩ := ran
  exact ⟨table, found⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.bind_keeps {α β : Type} (source : Table α)
    (kernel : α → Table β) (post : β → Prop)
    (each : ∀ outer ∈ source.prune.weights, ∀ inner ∈ (kernel outer.1).prune.weights,
      post inner.1) : ∀ row ∈ (source.prune.bind kernel).prune.weights, post row.1 := by
  rw [Table.prune_bind_prune]
  have all (weights : List (α × Term.NNTerm)) (held :
    ∀ outer ∈ weights, ∀ inner ∈ (kernel outer.1).prune.weights, post inner.1) :
      ∀ row ∈ (Table.bind ⟨weights⟩ fun value => (kernel value).prune).weights,
        post row.1 := by
    induction weights with
    | nil => intro row member; cases member
    | cons head tail induction =>
        intro row member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨inner, inside, same⟩ := List.mem_map.mp member
          cases same
          exact held head (List.mem_cons_self ..) inner inside
        · exact induction (fun outer member => held outer (List.mem_cons_of_mem _ member)) row
            member
  exact all source.prune.weights each

theorem bind_mem_row {α β : Type} {source : Table α} (kernel : α → Table β)
    {outer : α × Term.NNTerm} {inner : β × Term.NNTerm} (member : outer ∈ source.weights)
    (inside : inner ∈ (kernel outer.1).weights) :
    (inner.1, Term.NNTerm.mul outer.2 inner.2) ∈ (source.bind kernel).weights := by
  cases source with
  | mk weights =>
      induction weights with
      | nil => cases member
      | cons head tail induction =>
          cases member with
          | head => exact List.mem_append_left _ (List.mem_map.mpr ⟨inner, inside, rfl⟩)
          | tail _ member => exact List.mem_append_right _ (induction member)

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.bind_mem_prune {α β : Type} {source : Table α}
    (kernel : α → Table β) {outer : α × Term.NNTerm} {inner : β × Term.NNTerm}
    (member : outer ∈ source.prune.weights) (inside : inner ∈ (kernel outer.1).prune.weights) :
    (inner.1, Term.NNTerm.mul outer.2 inner.2) ∈ (source.prune.bind kernel).prune.weights := by
  have kept {γ : Type} {table : Table γ} {row : γ × Term.NNTerm} (present : row ∈
    table.prune.weights) : Table.isNull row.2 = false := by
    have held := (List.mem_filter.mp present).2
    cases null : Table.isNull row.2 <;> simp_all
  exact List.mem_filter.mpr ⟨bind_mem_row kernel member (Table.mem_of_mem_prune inside),
    by rw [Table.isNull_mul, kept member, kept inside]; rfl⟩

@[trust_claim] theorem bindTable?_defined {α β : Type} (source : Table α)
    (continuation : α → Option (Table β))
    (each : ∀ row ∈ source.prune.weights, Defined (continuation row.1)) :
    Defined (Bind.bindTable? source continuation) := by
  let kernel := fun value => (continuation value).getD 0
  refine ⟨source.prune.bind kernel, Bind.bindTable?_of_prune_rows source kernel continuation ?_⟩
  intro row member
  obtain ⟨table, ran⟩ := each row member
  simp only [kernel, ran, Option.getD_some]

@[trust_claim] theorem bindTable?_continue {α β γ : Type} (source : Table α)
    (first : α → Option (Table β)) (last : β → Option (Table γ)) (composed : α → Option (Table γ))
    (post : γ → Prop) {middle : Table β} (ran : Bind.bindTable? source first = some middle)
    (continued : ∀ row ∈ middle.prune.weights, Succeeds post (last row.1))
    (step : ∀ value table,
      first value = some table →
        (∀ row ∈ table.prune.weights, Succeeds post (last row.1)) →
        Succeeds post (composed value)) : Succeeds post (Bind.bindTable? source composed) := by
  obtain ⟨kernel, rows, rfl⟩ := Bind.bindTable?_rows source first ran
  have each : ∀ outer ∈ source.prune.weights, Succeeds post (composed outer.1) := by
    intro outer member
    apply step outer.1 (kernel outer.1) (rows outer member)
    intro inner inside
    exact continued (inner.1, Term.NNTerm.mul outer.2 inner.2)
      (Table.bind_mem_prune kernel member inside)
  let answers := fun value => (composed value).getD 0
  have found : ∀ outer ∈ source.prune.weights, composed outer.1 = some (answers outer.1) := by
    intro outer member
    obtain ⟨table, ran, kept⟩ := each outer member
    simp only [answers, ran, Option.getD_some]
  refine ⟨source.prune.bind answers, Bind.bindTable?_of_prune_rows source answers composed found,
    ?_⟩
  apply Table.bind_keeps
  intro outer member
  obtain ⟨table, ran, kept⟩ := each outer member
  simpa only [answers, ran, Option.getD_some] using kept

end RePPL.Ch.Exact.Table.Success
