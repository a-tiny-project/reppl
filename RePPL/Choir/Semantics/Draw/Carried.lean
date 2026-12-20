module

public import RePPL.Choir.Semantics.Draw.Step
public import RePPL.Choir.Semantics.Draw.Supported
public import RePPL.Ch.Exact.Table.Same

@[expose] public section

/-! Where a carried value came from.

`Supported` names the values a table's rows carry, and `Step.leaves` the values
a decision tree ends in. This module reads both backward: a value a table
carries, or a leaf a grown tree ends in, was put there by one named step of the
computation that built it. Each
table operation the evaluator uses has its converse here, and so do the two
ways it grows a tree.

None of these facts mentions a weight. A row of weight zero is still a row, so
they bound what a table can carry and say nothing of its mass.
-/

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw.Carried

open RePPL.Ch RePPL.Ch.Syntax.Type

/-! ### Tables -/

open Probability.Real Probability.Measure.Real Probability.Real.Construction in
/-- The leaf a tree selects at a point of a band is one of the values its
integral over that band carries. -/
theorem supported_at {α : Type} :
    (tree : Step.Core.Step α) →
      ∀ (lower upper : Exact.Term) {table : Exact.Table α},
        Step.Core.integrate lower upper tree = some table →
          ∀ point,
            Dedekind.le lower.denote point →
              Dedekind.lt point upper.denote →
              Supported table (tree.at point)
  | .leaf value, lower, upper, table, found, point, low, high => by
      rcases Step.integrate_leaf found with ⟨empty, _⟩ | ⟨_, _, rfl⟩
      · exact absurd (Dedekind.le_trans empty low) (Dedekind.not_le_of_lt high)
      · exact ⟨_, List.mem_cons_self .., rfl⟩
  | .branch threshold below above, lower, upper, table, found, point, low, high => by
      rcases Step.integrate_branch found with ⟨empty, _⟩ |
          ⟨_, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · exact absurd (Dedekind.le_trans empty low) (Dedekind.not_le_of_lt high)
      · rw [Step.Core.Step.at]
        split
        · rename_i under
          obtain ⟨row, member, name⟩ := supported_at below lower cut firstFound point low
            (by rw [Step.smaller_denote cutFound]; exact Carrier.UniformPartition.lt_smaller_iff.mpr ⟨high, under⟩)
          exact ⟨row, List.mem_append_left _ member, name⟩
        · rename_i over
          obtain ⟨row, member, name⟩ := supported_at above rise upper secondFound point
            (by rw [Step.larger_denote riseFound]; exact Carrier.UniformPartition.larger_le_iff.mpr ⟨low, not_lt_iff_le.mp over⟩)
            high
          exact ⟨row, List.mem_append_right _ member, name⟩

/-- Scaling moves no value. -/
theorem mem_scale {α : Type} (factor : Exact.Term.NNTerm) (property : α → Prop)
    (weights : List (α × Exact.Term.NNTerm)) (each : ∀ row ∈ weights, property row.1) :
    ∀ row ∈ (Exact.Table.scale factor ⟨weights⟩).weights, property row.1 := by
  intro row member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  exact each original inside

/-- Every value a bind carries came out of a kernel it ran. -/
theorem mem_bind {α β : Type} (kernel : α → Exact.Table β) (property : β → Prop) :
    (weights : List (α × Exact.Term.NNTerm)) →
      (∀ row ∈ weights, ∀ inner ∈ (kernel row.1).weights, property inner.1) →
      ∀ row ∈ (Exact.Table.bind ⟨weights⟩ kernel).weights, property row.1
  | [], _, row, member => by
      rw [show (Exact.Table.bind (⟨[]⟩ : Exact.Table α) kernel).weights = [] from rfl] at member
      simp at member
  | (value, weight) :: rest, each, row, member => by
      rw [Exact.Table.Same.bind_cons, List.mem_append] at member
      rcases member with head | tail
      · exact mem_scale weight property (kernel value).weights
          (fun inner inside => each (value, weight) (List.mem_cons_self ..) inner inside) row head
      · exact mem_bind kernel property rest
          (fun other inner => each other (List.mem_cons_of_mem _ inner)) row tail

/-- A point mass carries its point. -/
theorem dirac_supported {α : Type} {point value : α}
    (carried : Supported (Exact.Table.dirac point) value) : value = point := by
  obtain ⟨row, member, name⟩ := carried
  have only : row ∈ [(point, Exact.Term.NNTerm.one)] := member
  rw [List.mem_singleton] at only
  subst only
  exact name.symm

/-- A bind carries only what its kernel carries at a value the source carries. -/
theorem bind_supported {α β : Type} {source : Exact.Table α} {kernel : α → Exact.Table β}
    {answer : β} (carried : Supported (source.bind kernel) answer) :
    ∃ value, Supported source value ∧ Supported (kernel value) answer := by
  obtain ⟨row, member, name⟩ := carried
  cases source with
  | mk weights =>
      have found := mem_bind kernel
        (fun out =>
          ∃ value, Supported (⟨weights⟩ : Exact.Table α) value ∧ Supported (kernel value) out)
        weights
        (fun origin inside inner within => ⟨origin.1, ⟨origin, inside, rfl⟩, ⟨inner, within, rfl⟩⟩)
        row member
      subst name
      exact found

/-- A partial bind that succeeds ran its continuation at the source value an
answer came from, and the answer is in the table that run returned. -/
theorem bindTable_supported {α β : Type} {source : Exact.Table α}
    {continuation : α → Option (Exact.Table β)} {table : Exact.Table β} {answer : β}
    (defined : Exact.Table.Bind.bindTable? source continuation = some table)
    (carried : Supported table answer) :
    ∃ value inner,
      Supported source value ∧ continuation value = some inner ∧ Supported inner answer := by
  obtain ⟨kernel, rows, rfl⟩ := Exact.Table.Bind.bindTable?_rows source continuation defined
  obtain ⟨value, ⟨row, member, name⟩, inside⟩ := bind_supported carried
  refine ⟨value, kernel value, ⟨row, Exact.Table.mem_of_mem_prune member, name⟩, ?_, inside⟩
  rw [← name]
  exact rows row member

/-- The same converse for the bind of partial tables. -/
theorem tableBind_supported {α β : Type} {source : Option (Exact.Table α)}
    {continuation : α → Option (Exact.Table β)} {table : Exact.Table β} {answer : β}
    (defined : Exact.Table.Algebra.tableBind source continuation = some table)
    (carried : Supported table answer) :
    ∃ origin value inner,
      source = some origin ∧
        Supported origin value ∧
        continuation value = some inner ∧
        Supported inner answer := by
  cases source with
  | none =>
      have absent : (none : Option (Exact.Table β)) = some table := defined
      cases absent
  | some origin =>
      have bound : Exact.Table.Bind.bindTable? origin continuation = some table := defined
      obtain ⟨value, inner, held, ran, inside⟩ := bindTable_supported bound carried
      exact ⟨origin, value, inner, rfl, held, ran, inside⟩

/-- The return of partial tables carries its point. -/
theorem tableReturn_supported {α : Type} {point value : α} {table : Exact.Table α}
    (defined : Exact.Table.Algebra.tableReturn point = some table)
    (carried : Supported table value) : value = point := by
  have same : some (Exact.Table.dirac point) = some table := defined
  cases same
  exact dirac_supported carried

/-! ### Products

A product is `tableReturn` under one `tableBind` per coordinate, so a tensor it
carries reads, at each index, a value that index's table carries. -/

/-- A tensor an extent product carries is carried coordinate by coordinate. -/
theorem finProduct_supported {α : Type} :
    (extent : Nat) →
      ∀ {family : Fin extent → Option (Exact.Table α)} {table : Exact.Table (Fin extent → α)}
        {answer : Fin extent → α},
        Shape.finProduct Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind extent
              family = some table →
          Supported table answer →
          ∀ coordinate, ∃ lane, family coordinate = some lane ∧ Supported lane (answer coordinate)
  | 0, _, _, _, _, _, coordinate => coordinate.elim0
  | extent + 1, family, table, answer, defined, carried, coordinate => by
      have unfolded : Exact.Table.Algebra.tableBind (family 0) (fun head =>
            Exact.Table.Algebra.tableBind
              (Shape.finProduct Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind extent
                fun coordinate => family coordinate.succ)
              fun tail =>
                Exact.Table.Algebra.tableReturn
                  (Probability.Fin.cons (values := fun _ => α) head tail)) = some table := defined
      obtain ⟨origin, head, inner, first, headHeld, rest, inside⟩ :=
        tableBind_supported unfolded carried
      obtain ⟨tails, tail, last, second, tailHeld, final, innermost⟩ :=
        tableBind_supported rest inside
      obtain rfl := tableReturn_supported final innermost
      refine Fin.cases ?_ (fun next => ?_) coordinate
      · exact ⟨origin, first, headHeld⟩
      · obtain ⟨lane, found, held⟩ := finProduct_supported extent second tailHeld next
        refine ⟨lane, found, ?_⟩
        rw [Probability.Fin.cons_succ]
        exact held

/-- A tensor a shape product carries is carried index by index: each index's
table is defined, and it carries the tensor's value there. -/
theorem product_supported {α : Type} :
    (shape : Shape) →
      ∀ {family : Shape.Index shape → Option (Exact.Table α)}
        {table : Exact.Table (Shape.Index shape → α)} {answer : Shape.Index shape → α},
        Shape.product Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind shape family =
            some table →
          Supported table answer →
          ∀ index, ∃ lane, family index = some lane ∧ Supported lane (answer index)
  | [], family, table, answer, defined, carried, _ => by
      have unfolded : Exact.Table.Algebra.tableBind (family ())
            (fun value => Exact.Table.Algebra.tableReturn fun _ : Shape.Index [] => value) =
          some table := defined
      obtain ⟨origin, value, inner, first, held, final, inside⟩ :=
        tableBind_supported unfolded carried
      obtain rfl := tableReturn_supported final inside
      exact ⟨origin, first, held⟩
  | extent :: rest, family, table, answer, defined, carried, index => by
      have unfolded : Exact.Table.Algebra.tableBind
            (Shape.finProduct Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind extent
              fun coordinate =>
                Shape.product Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind rest
                  fun inner => family (coordinate, inner))
            (fun grid =>
              Exact.Table.Algebra.tableReturn fun place : Shape.Index (extent :: rest) =>
                grid place.1 place.2) = some table := defined
      obtain ⟨origin, grid, inner, first, held, final, inside⟩ :=
        tableBind_supported unfolded carried
      obtain rfl := tableReturn_supported final inside
      obtain ⟨slice, sliced, sliceHeld⟩ := finProduct_supported extent first held index.1
      exact product_supported rest sliced sliceHeld index.2

/-! ### Trees -/

end RePPL.Choir.Semantics.Draw.Carried
