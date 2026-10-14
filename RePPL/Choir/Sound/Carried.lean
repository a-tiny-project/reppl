import RePPL.Choir.Sound.Tree

/-! Where a carried value came from.

`Supported` names the values a table's rows carry, and `Step.leaves` the values
a decision tree ends in. `supported_bind` and `bindM_exists` build both forward.
This module reads them backward: a value a table carries, or a leaf a grown tree
ends in, was put there by one named step of the computation that built it. Each
table operation the evaluator uses has its converse here, and so do the two
ways it grows a tree.

None of these facts mentions a weight. A row of weight zero is still a row, so
they bound what a table can carry and say nothing of its mass.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

/-! ### Tables -/

/-- The empty table carries nothing. -/
theorem zero_supported {α : Type} {value : α}
    (carried : Supported (0 : Finite.Table α) value) : False := by
  obtain ⟨row, member, _⟩ := carried
  have absent : row ∈ ([] : List (α × Finite.NNTerm)) := member
  cases absent

/-- A point mass carries its point. -/
theorem dirac_supported {α : Type} {point value : α}
    (carried : Supported (Finite.Table.dirac point) value) : value = point := by
  obtain ⟨row, member, name⟩ := carried
  have only : row ∈ [(point, Finite.NNTerm.one)] := member
  rw [List.mem_singleton] at only
  subst only
  exact name.symm

/-- Scaling carries no new value. -/
theorem scale_supported {α : Type} {factor : Finite.NNTerm} {table : Finite.Table α}
    {value : α} (carried : Supported (table.scale factor) value) : Supported table value := by
  obtain ⟨row, member, name⟩ := carried
  have mapped : row ∈ table.weights.map fun entry =>
      (entry.1, Finite.NNTerm.mul factor entry.2) := member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp mapped
  exact ⟨original, inside, name⟩

/-- A sum carries what one of its summands carries. -/
theorem add_supported {α : Type} {left right : Finite.Table α} {value : α}
    (carried : Supported (left + right) value) :
    Supported left value ∨ Supported right value := by
  obtain ⟨row, member, name⟩ := carried
  have joined : row ∈ left.weights ++ right.weights := member
  rcases List.mem_append.mp joined with inside | inside
  · exact .inl ⟨row, inside, name⟩
  · exact .inr ⟨row, inside, name⟩

/-- A bind carries only what its kernel carries at a value the source carries. -/
theorem bind_supported {α β : Type} {source : Finite.Table α}
    {kernel : α → Finite.Table β} {answer : β}
    (carried : Supported (source.bind kernel) answer) :
    ∃ value, Supported source value ∧ Supported (kernel value) answer := by
  obtain ⟨row, member, name⟩ := carried
  cases source with
  | mk weights =>
      have found := mem_bind kernel
        (fun out => ∃ value, Supported (⟨weights⟩ : Finite.Table α) value ∧
          Supported (kernel value) out)
        weights
        (fun origin inside inner within =>
          ⟨origin.1, ⟨origin, inside, rfl⟩, ⟨inner, within, rfl⟩⟩)
        row member
      subst name
      exact found

/-- A partial bind that succeeds ran its continuation at the source value an
answer came from, and the answer is in the table that run returned. -/
theorem bindTable_supported {α β : Type} {source : Finite.Table α}
    {continuation : α → Option (Finite.Table β)} {table : Finite.Table β} {answer : β}
    (defined : Finite.bindTable? source continuation = some table)
    (carried : Supported table answer) :
    ∃ value inner, Supported source value ∧ continuation value = some inner ∧
      Supported inner answer := by
  obtain ⟨kernel, rows, rfl⟩ := Finite.bindTable?_rows source continuation defined
  obtain ⟨value, ⟨row, member, name⟩, inside⟩ := bind_supported carried
  refine ⟨value, kernel value, ⟨row, member, name⟩, ?_, inside⟩
  rw [← name]
  exact rows row member

/-- The same converse for the bind of partial tables. -/
theorem tableBind_supported {α β : Type} {source : Option (Finite.Table α)}
    {continuation : α → Option (Finite.Table β)} {table : Finite.Table β} {answer : β}
    (defined : Finite.tableBind source continuation = some table)
    (carried : Supported table answer) :
    ∃ origin value inner, source = some origin ∧ Supported origin value ∧
      continuation value = some inner ∧ Supported inner answer := by
  cases source with
  | none =>
      have absent : (none : Option (Finite.Table β)) = some table := defined
      cases absent
  | some origin =>
      have bound : Finite.bindTable? origin continuation = some table := defined
      obtain ⟨value, inner, held, ran, inside⟩ := bindTable_supported bound carried
      exact ⟨origin, value, inner, rfl, held, ran, inside⟩

/-- The return of partial tables carries its point. -/
theorem tableReturn_supported {α : Type} {point value : α} {table : Finite.Table α}
    (defined : Finite.tableReturn point = some table) (carried : Supported table value) :
    value = point := by
  have same : some (Finite.Table.dirac point) = some table := defined
  cases same
  exact dirac_supported carried

/-- The accepted part of a retry carries only payloads its attempt accepts. -/
theorem accepted_supported {rejected accepted : Type}
    {outcomes : Finite.Table (Sum rejected accepted)} :
    (count : Nat) → ∀ {value : accepted},
      Supported (Finite.Table.acceptedWithin outcomes count) value →
      Supported outcomes (.inr value)
  | 0, _, carried => (zero_supported carried).elim
  | count + 1, value, carried => by
      rw [Finite.Table.acceptedWithin] at carried
      obtain ⟨outcome, source, inner⟩ := bind_supported carried
      cases outcome with
      | inl _ => exact accepted_supported count inner
      | inr payload =>
          obtain rfl : value = payload := dirac_supported inner
          exact source

/-! ### Products

A product is `tableReturn` under one `tableBind` per coordinate, so a tensor it
carries reads, at each index, a value that index's table carries. -/

/-- A tensor an extent product carries is carried coordinate by coordinate. -/
theorem finProduct_supported {α : Type} : (extent : Nat) →
    ∀ {family : Fin extent → Option (Finite.Table α)}
      {table : Finite.Table (Fin extent → α)} {answer : Fin extent → α},
      Shape.finProduct Finite.tableReturn Finite.tableBind extent family = some table →
      Supported table answer →
      ∀ coordinate, ∃ lane, family coordinate = some lane ∧
        Supported lane (answer coordinate)
  | 0, _, _, _, _, _, coordinate => coordinate.elim0
  | extent + 1, family, table, answer, defined, carried, coordinate => by
      have unfolded :
          Finite.tableBind (family 0) (fun head =>
            Finite.tableBind
              (Shape.finProduct Finite.tableReturn Finite.tableBind extent
                fun coordinate => family coordinate.succ)
              fun tail => Finite.tableReturn (Fin.cases (motive := fun _ => α) head tail))
            = some table := defined
      obtain ⟨origin, head, inner, first, headHeld, rest, inside⟩ :=
        tableBind_supported unfolded carried
      obtain ⟨tails, tail, last, second, tailHeld, final, innermost⟩ :=
        tableBind_supported rest inside
      obtain rfl := tableReturn_supported final innermost
      refine Fin.cases ?_ (fun next => ?_) coordinate
      · exact ⟨origin, first, headHeld⟩
      · obtain ⟨lane, found, held⟩ := finProduct_supported extent second tailHeld next
        refine ⟨lane, found, ?_⟩
        rw [Fin.cases_succ]
        exact held

/-- A tensor a shape product carries is carried index by index: each index's
table is defined, and it carries the tensor's value there. -/
theorem product_supported {α : Type} : (shape : Shape) →
    ∀ {family : Shape.Index shape → Option (Finite.Table α)}
      {table : Finite.Table (Shape.Index shape → α)} {answer : Shape.Index shape → α},
      Shape.product Finite.tableReturn Finite.tableBind shape family = some table →
      Supported table answer →
      ∀ index, ∃ lane, family index = some lane ∧ Supported lane (answer index)
  | [], family, table, answer, defined, carried, _ => by
      have unfolded :
          Finite.tableBind (family ()) (fun value =>
            Finite.tableReturn fun _ : Shape.Index [] => value) = some table := defined
      obtain ⟨origin, value, inner, first, held, final, inside⟩ :=
        tableBind_supported unfolded carried
      obtain rfl := tableReturn_supported final inside
      exact ⟨origin, first, held⟩
  | extent :: rest, family, table, answer, defined, carried, index => by
      have unfolded :
          Finite.tableBind
            (Shape.finProduct Finite.tableReturn Finite.tableBind extent fun coordinate =>
              Shape.product Finite.tableReturn Finite.tableBind rest fun inner =>
                family (coordinate, inner))
            (fun grid => Finite.tableReturn
              fun place : Shape.Index (extent :: rest) => grid place.1 place.2)
            = some table := defined
      obtain ⟨origin, grid, inner, first, held, final, inside⟩ :=
        tableBind_supported unfolded carried
      obtain rfl := tableReturn_supported final inside
      obtain ⟨slice, sliced, sliceHeld⟩ := finProduct_supported extent first held index.1
      exact product_supported rest sliced sliceHeld index.2

/-! ### Trees -/

/-- A value an integral carries is one of the tree's leaves. -/
theorem integrate_supported {α : Type} {tree : Step α} {lower upper : Finite.Term}
    {table : Finite.Table α} {value : α}
    (found : integrate lower upper tree = some table) (carried : Supported table value) :
    value ∈ tree.leaves := by
  obtain ⟨row, member, rfl⟩ := carried
  exact mem_integrate tree lower upper found row member

/-- A leaf of a grown tree is a leaf of the graft at one of the old leaves. -/
theorem bindM_leaves {α β : Type} (continuation : α → Option (Step β)) :
    (tree : Step α) → ∀ {grown : Step β}, tree.bindM continuation = some grown →
      ∀ out ∈ grown.leaves, ∃ source ∈ tree.leaves, ∃ sub,
        continuation source = some sub ∧ out ∈ sub.leaves
  | .leaf value, grown, ran, out, member => by
      rw [bindM_leaf] at ran
      exact ⟨value, by simp [Step.leaves], grown, ran, member⟩
  | .branch threshold below above, grown, ran, out, member => by
      rw [bindM_branch] at ran
      obtain ⟨first, firstRan, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases secondRan : Step.bindM above continuation with
      | none =>
          rw [secondRan] at ran
          exact absurd ran (by simp)
      | some second =>
          rw [secondRan] at ran
          obtain rfl : Step.branch threshold first second = grown := Option.some.inj ran
          have joined : out ∈ first.leaves ++ second.leaves := member
          rcases List.mem_append.mp joined with inside | inside
          · obtain ⟨source, place, sub, defined, within⟩ :=
              bindM_leaves continuation below firstRan out inside
            refine ⟨source, ?_, sub, defined, within⟩
            simp only [Step.leaves]
            exact List.mem_append_left _ place
          · obtain ⟨source, place, sub, defined, within⟩ :=
              bindM_leaves continuation above secondRan out inside
            refine ⟨source, ?_, sub, defined, within⟩
            simp only [Step.leaves]
            exact List.mem_append_right _ place

/-- A leaf of a mapped tree is the image of one of the old leaves. -/
theorem mapM_leaves {α β : Type} (transform : α → Option β) (tree : Step α)
    {mapped : Step β} (ran : tree.mapM transform = some mapped) :
    ∀ out ∈ mapped.leaves, ∃ source ∈ tree.leaves, transform source = some out := by
  intro out member
  rw [mapM_eq_bindM] at ran
  obtain ⟨source, place, sub, defined, within⟩ := bindM_leaves _ tree ran out member
  have defined : (transform source).map Step.leaf = some sub := defined
  cases image : transform source with
  | none =>
      rw [image] at defined
      exact absurd defined (by simp)
  | some value =>
      rw [image] at defined
      obtain rfl : Step.leaf value = sub := Option.some.inj defined
      have only : out ∈ [value] := within
      rw [List.mem_singleton] at only
      exact ⟨source, place, by rw [only]; exact image⟩

end RePPL.Choir
