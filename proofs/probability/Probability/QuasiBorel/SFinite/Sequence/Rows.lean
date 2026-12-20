module

public import Probability.QuasiBorel.SFinite.Sequence.Overwrite

/-!
# Finite independent products split into blocks and rows

A product of `first + second` laws is the independent pair of the product of
the first `first` laws and the product of the remaining `second`, joined into
one tuple. Applied once per row, a product of `columns * rows` laws is the
product of `rows` row products, read in row-major order: position
`row * columns + column` holds the entry at that row and column.

Counts are written so that the recursion of `sequence` unfolds without casts:
the block taken first is the one at the start of the tuple, and is written
last in the sum, as in `Fin (second + first)`; a further row is the sum
`columns * rows + columns`, which is `columns * (rows + 1)`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space

variable {domain space : Space realSource}

/-- Join a tuple over `Fin first` and a tuple over `Fin second` into one over
`Fin (second + first)`, the first tuple at the start. -/
@[expose] def append (space : Space realSource) (first second : Nat) :
    Hom (Space.product (Space.pi fun _ : Fin first => space) (Space.pi fun _ : Fin second => space))
      (Space.pi fun _ : Fin (second + first) => space) where
  toFun := fun pair index =>
    if early : index.val < first then pair.1 ⟨index.val, early⟩
    else pair.2 ⟨index.val - first, by have := index.isLt; omega⟩
  map_random := by
    intro random accepted index
    by_cases early : index.val < first
    · simp only [early, ↓reduceDIte]
      exact accepted.1 _
    · simp only [early, ↓reduceDIte]
      exact accepted.2 _

/-- Split a tuple over `Fin (count + 1)` into its first entry and the rest. -/
@[expose] def uncons (space : Space realSource) (count : Nat) :
    Hom (Space.pi fun _ : Fin (count + 1) => space)
      (Space.product space (Space.pi fun _ : Fin count => space)) :=
  Space.pair (Space.project _ 0) (Space.tuple fun index => Space.project _ index.succ)

/-- Read a tuple of `rows` rows of `columns` entries as one tuple of
`columns * rows` entries, row after row. -/
@[expose] def flatten (space : Space realSource) (columns : Nat) :
    (rows : Nat) → Hom (Space.pi fun _ : Fin rows => Space.pi fun _ : Fin columns => space)
      (Space.pi fun _ : Fin (columns * rows) => space)
  | 0 => Hom.constant _ _ fun index => Fin.elim0 (index : Fin 0)
  | rows + 1 =>
      Hom.comp (append space columns (columns * rows))
        (Hom.comp (Space.productMap (Hom.identity _) (flatten space columns rows)) (uncons _ rows))

/-- The row-major position of an entry lies within the flattened tuple. -/
theorem position_lt {rows columns : Nat} (row : Fin rows) (column : Fin columns) :
    row.val * columns + column.val < columns * rows := by
  have below : row.val * columns + column.val < (row.val + 1) * columns := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left column.isLt _
  exact Nat.lt_of_lt_of_le below
    (by rw [Nat.mul_comm columns]; exact Nat.mul_le_mul_right _ row.isLt)

private theorem append_zero (second : Nat) :
    Hom.comp (append space 0 second)
        (Space.pairLeft (Space.pi fun _ : Fin 0 => space) (Space.pi fun _ : Fin second => space)
          fun index => index.elim0) =
      Hom.identity (Space.pi fun _ : Fin second => space) := by
  apply Hom.ext
  intro point
  funext index
  change (append space 0 second).toFun ((fun index => index.elim0), point) index = point index
  dsimp only [append]
  split
  · next early => exact absurd early (Nat.not_lt_zero _)
  · rfl

private theorem append_succ (first second : Nat) :
    Hom.comp (append space (first + 1) second)
        (Space.productMap (cons space first) (Hom.identity _)) =
      Hom.comp (cons space (second + first))
        (Hom.comp (Space.productMap (Hom.identity space) (append space first second))
          (Space.associate space _ _)) := by
  apply Hom.ext
  intro point
  funext index
  refine Fin.cases ?_ (fun inner => ?_) index
  · change (append space (first + 1) second).toFun ((cons space first).toFun point.1, point.2) 0 =
      point.1.1
    dsimp only [append]
    split
    · rfl
    · next late => exact absurd (Nat.succ_pos first) late
  · change (append space (first + 1) second).toFun ((cons space first).toFun point.1, point.2)
        inner.succ = (append space first second).toFun (point.1.2, point.2) inner
    dsimp only [append]
    split
    · next outer =>
      split
      · rfl
      · next inside => exact absurd (Nat.lt_of_succ_lt_succ outer) inside
    · next outer =>
      split
      · next inside => exact absurd (Nat.succ_lt_succ inside) outer
      · exact congrArg point.2 (Fin.ext (Nat.add_sub_add_right _ _ _))

/-- A product of `second + first` laws is the independent pair of the product
of the first `first` laws and the product of the remaining `second`, joined. -/
theorem sequence_append :
    (first second : Nat) → (family : Fin (second + first) → Hom domain (object space)) →
      (point : domain.Carrier) →
      sequence (second + first) family point =
        map (append space first second)
          (product _ _
            (sequence first (fun index => family ⟨index.val, by have := index.isLt; omega⟩) point,
              sequence second (fun index => family ⟨index.val + first, by have := index.isLt; omega⟩)
                point))
  | 0, second, family, point => by
      erw [sequence_zero, product_pure_left]
      change _ = map (append space 0 second)
        (map (Space.pairLeft (Space.pi fun _ : Fin 0 => space) (Space.pi fun _ : Fin second => space)
          fun index => index.elim0) _)
      rw [map_comp_apply, append_zero, map_id_apply]
      rfl
  | first + 1, second, family, point => by
      change sequence (second + first + 1) family point = _
      rw [sequence_succ, sequence_append first second (fun index => family index.succ) point,
        sequence_succ]
      have left := product_natural (Hom.identity space) (append space first second) (family 0 point)
        (product _ _
          (sequence first (fun index => family (⟨index.val, by have := index.isLt; omega⟩ : Fin (second + first)).succ)
            point,
            sequence second
              (fun index => family (⟨index.val + first, by have := index.isLt; omega⟩ : Fin (second + first)).succ)
              point))
      rw [map_id_apply] at left
      have right : ∀ (pairs : Law (Space.product space (Space.pi fun _ : Fin first => space)))
          (rest : Law (Space.pi fun _ : Fin second => space)),
          product _ _ (map (cons space first) pairs, rest) =
            map (Space.productMap (cons space first) (Hom.identity _)) (product _ _ (pairs, rest)) :=
        fun pairs rest => by rw [product_natural, map_id_apply]
      rw [← left, ← product_associate, map_comp_apply, map_comp_apply, right, map_comp_apply,
        append_succ]
      rfl

/-- The flattened tuple holds the entry at row `row` and column `column` at
position `row * columns + column`. -/
theorem flatten_apply (columns : Nat) :
    (rows : Nat) → (table : (Space.pi fun _ : Fin rows => Space.pi fun _ : Fin columns => space).Carrier) →
      (row : Fin rows) → (column : Fin columns) → (index : Fin (columns * rows)) →
      index.val = row.val * columns + column.val →
      (flatten space columns rows).apply table index = table row column
  | 0, _, row, _, _, _ => row.elim0
  | rows + 1, table, row, column, index, position => by
      change (append space columns (columns * rows)).toFun
        (table 0, (flatten space columns rows).apply fun inner => table inner.succ) index = _
      dsimp only [append]
      split
      · next early =>
        refine Fin.cases (motive := fun row : Fin (rows + 1) =>
          index.val = row.val * columns + column.val → table 0 ⟨index.val, early⟩ = table row column)
          (fun position => ?_) (fun inner position => ?_) row position
        · exact congrArg (table 0) (Fin.ext (by
            rw [position]; show 0 * columns + column.val = column.val; rw [Nat.zero_mul, Nat.zero_add]))
        · exfalso
          rw [position] at early
          show False
          have : columns ≤ (inner.val + 1) * columns := by
            rw [Nat.succ_mul]; exact Nat.le_add_left _ _
          change (inner.val + 1) * columns + column.val < columns at early
          omega
      · next late =>
        refine Fin.cases (motive := fun row : Fin (rows + 1) =>
          index.val = row.val * columns + column.val →
            (flatten space columns rows).apply (fun inner => table inner.succ)
              ⟨index.val - columns, by
                have := index.isLt
                change index.val < columns * rows + columns at this
                omega⟩ =
              table row column)
          (fun position => ?_) (fun inner position => ?_) row position
        · exfalso
          apply late
          rw [position]
          show 0 * columns + column.val < columns
          rw [Nat.zero_mul, Nat.zero_add]
          exact column.isLt
        · refine flatten_apply columns rows (fun inner => table inner.succ) inner column _ ?_
          show index.val - columns = inner.val * columns + column.val
          rw [position]
          show (inner.val + 1) * columns + column.val - columns = _
          rw [Nat.succ_mul]
          omega

private theorem flatten_succ (columns rows : Nat) :
    Hom.comp (flatten space columns (rows + 1)) (cons _ rows) =
      Hom.comp (append space columns (columns * rows))
        (Space.productMap (Hom.identity _) (flatten space columns rows)) :=
  Hom.ext fun _ => rfl

/-- Push every coordinate of a tuple forward along one morphism. -/
@[expose] def mapEach {target : Space realSource} (count : Nat) (function : Hom space target) :
    Hom (Space.pi fun _ : Fin count => space) (Space.pi fun _ : Fin count => target) :=
  Space.tuple fun index => Hom.comp function (Space.project _ index)

/-- Pushing every factor of a product forward along one morphism pushes the
product forward coordinatewise. -/
theorem sequence_map {target : Space realSource} (function : Hom space target) :
    (count : Nat) → (family : Fin count → Hom domain (object space)) →
      (point : domain.Carrier) →
      sequence count (fun index => Hom.comp (map function) (family index)) point =
        map (mapEach count function) (sequence count family point)
  | 0, family, point => by
      rw [sequence_zero, sequence_zero]
      erw [map_pure]
      congr 1
      funext index
      exact Fin.elim0 index
  | count + 1, family, point => by
      rw [sequence_succ, sequence_succ, sequence_map function count]
      have natural := product_natural function (mapEach count function) (family 0 point)
        (sequence count (fun index => family index.succ) point)
      erw [← natural]
      rw [map_comp_apply, map_comp_apply]
      exact congrArg (fun morphism => map morphism
        (product _ _ (family 0 point, sequence count (fun index => family index.succ) point)))
        (Hom.ext fun pair => funext fun index => Fin.cases rfl (fun _ => rfl) index)

/-- A product of one law is that law, read as a tuple of one entry. -/
theorem sequence_one (family : Fin 1 → Hom domain (object space)) (point : domain.Carrier) :
    sequence 1 family point =
      map (Space.tuple fun _ : Fin 1 => Hom.identity space) (family 0 point) := by
  change sequence (0 + 1) family point = _
  rw [sequence_succ, sequence_zero]
  erw [product_pure_right]
  rw [map_comp_apply]
  exact congrArg (fun morphism => map morphism (family 0 point))
    (Hom.ext fun _ => funext fun index => Fin.cases rfl (fun index => index.elim0) index)

/-- A product of `columns * rows` laws is the product of `rows` row products,
read in row-major order: the law at `row * columns + column` is the entry at
that row and column. -/
theorem sequence_rows (columns : Nat) :
    (rows : Nat) → (family : Fin (columns * rows) → Hom domain (object space)) →
      (point : domain.Carrier) →
      sequence (columns * rows) family point =
        map (flatten space columns rows)
          (sequence rows
            (fun row => sequence columns fun column => family ⟨_, position_lt row column⟩) point)
  | 0, family, point => by
      change sequence 0 family point = _
      rw [sequence_zero, sequence_zero]
      erw [map_pure]
      congr 1
  | rows + 1, family, point => by
      change sequence (columns * rows + columns) family point = _
      rw [sequence_append columns (columns * rows),
        sequence_rows columns rows (fun index => family ⟨index.val + columns, by
          have := index.isLt; show _ < columns * rows + columns; omega⟩) point, sequence_succ]
      have head : sequence columns
          (fun column => family ⟨(0 : Fin (rows + 1)).val * columns + column.val,
            position_lt 0 column⟩) point =
          sequence columns (fun index => family ⟨index.val, by have := index.isLt; show _ < columns * rows + columns; omega⟩) point :=
        sequence_congr_at columns _ _ fun column =>
          congrArg (fun index => (family index).apply point)
            (Fin.ext (by show 0 * columns + column.val = column.val; rw [Nat.zero_mul, Nat.zero_add]))
      have tail : sequence rows
          (fun row => sequence columns fun column => family ⟨row.succ.val * columns + column.val,
            position_lt row.succ column⟩) point =
          sequence rows
            (fun row => sequence columns fun column =>
              family ⟨(row.val * columns + column.val) + columns, by
                have := position_lt row column; show _ < columns * rows + columns; omega⟩) point :=
        sequence_congr_at rows _ _ fun row =>
          sequence_congr_at columns _ _ fun column =>
            congrArg (fun index => (family index).apply point)
              (Fin.ext (by
                show (row.val + 1) * columns + column.val = row.val * columns + column.val + columns
                rw [Nat.succ_mul]
                omega))
      rw [head, tail]
      have natural := product_natural (Hom.identity (Space.pi fun _ : Fin columns => space))
        (flatten space columns rows)
        (sequence columns (fun index => family ⟨index.val, by have := index.isLt; show _ < columns * rows + columns; omega⟩) point)
        (sequence rows
          (fun row => sequence columns fun column =>
            family ⟨(row.val * columns + column.val) + columns, by
              have := position_lt row column; show _ < columns * rows + columns; omega⟩) point)
      rw [map_id_apply] at natural
      rw [← natural, map_comp_apply, map_comp_apply, flatten_succ]

end

end Probability.QuasiBorel.SFinite

namespace Probability.QuasiBorel.Probability

public section

variable {domain space : Space SFinite.realSource}

/-- For probability laws: a product of `second + first` laws is the independent
pair of the product of the first `first` laws and the product of the rest. -/
theorem sequence_append (first second : Nat)
    (family : Fin (second + first) → Hom domain (object space)) (point : domain.Carrier) :
    sequence (second + first) family point =
      map (SFinite.append space first second)
        (product _ _
          (sequence first (fun index => family ⟨index.val, by have := index.isLt; omega⟩) point,
            sequence second (fun index => family ⟨index.val + first, by have := index.isLt; omega⟩)
              point)) := by
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, ofProbability_product, ofProbability_sequence, ofProbability_sequence,
    ofProbability_sequence]
  exact SFinite.sequence_append first second _ point

/-- For probability laws: a product of one law is that law, read as a tuple of
one entry. -/
theorem sequence_one (family : Fin 1 → Hom domain (object space)) (point : domain.Carrier) :
    sequence 1 family point =
      map (Space.tuple fun _ : Fin 1 => Hom.identity space) (family 0 point) := by
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, ofProbability_sequence]
  exact SFinite.sequence_one _ point

/-- For probability laws: pushing every factor forward along one morphism
pushes the product forward coordinatewise. -/
theorem sequence_map {target : Space SFinite.realSource} (function : Hom space target) (count : Nat)
    (family : Fin count → Hom domain (object space)) (point : domain.Carrier) :
    sequence count (fun index => Hom.comp (map function) (family index)) point =
      map (SFinite.mapEach count function) (sequence count family point) := by
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, ofProbability_sequence, ofProbability_sequence,
    ← SFinite.sequence_map]
  exact SFinite.sequence_congr_at count _ _ fun index =>
    SFinite.ofProbability_map function (family index point)

/-- For probability laws: a product of `columns * rows` laws is the product of
`rows` row products, read row after row. -/
theorem sequence_rows (columns rows : Nat)
    (family : Fin (columns * rows) → Hom domain (object space)) (point : domain.Carrier) :
    sequence (columns * rows) family point =
      map (SFinite.flatten space columns rows)
        (sequence rows
          (fun row => sequence columns fun column => family ⟨_, SFinite.position_lt row column⟩)
          point) := by
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, ofProbability_sequence, ofProbability_sequence,
    SFinite.sequence_rows columns rows _ point]
  exact congrArg (SFinite.map (SFinite.flatten space columns rows))
    (SFinite.sequence_congr_at rows _ _ fun row => (ofProbability_sequence columns _ point).symm)

end

end Probability.QuasiBorel.Probability
