module

public import RePPL.Ch.Syntax.Type
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Row-major positions of a shape's indices

`size shape` counts a shape's indices, and `position` and `unposition` number
them in row-major order, the order `enumerate` lists them in
(`enumerate_positions`). A product over a shape's indices is a product over
`Fin (size shape)` read through them. A shape of one extent has exactly that
many indices, so its positions are its indices' coordinates by definition.
-/

namespace RePPL.Ch.Syntax.Type.Shape

/-- The row-major position of an entry lies within its rows. -/
theorem position_lt {rows columns : Nat} (row : Fin rows) (column : Fin columns) :
    row.val * columns + column.val < columns * rows := by
  have below : row.val * columns + column.val < (row.val + 1) * columns := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left column.isLt _
  exact Nat.lt_of_lt_of_le below
    (by rw [Nat.mul_comm columns]; exact Nat.mul_le_mul_right _ row.isLt)

/-- The number of indices of a shape. A shape of one extent has exactly that
many, so its positions are its indices' coordinates. -/
@[trust_claim] def size : Shape → Nat
  | [] => 1
  | [extent] => extent
  | extent :: next :: rest => size (next :: rest) * extent

/-- The row-major position of an index among the indices of its shape. -/
@[trust_claim] def position :
    (shape : Shape) → Index shape → Fin (size shape)
  | [], _ => ⟨0, Nat.one_pos⟩
  | [_], index => index.1
  | _ :: next :: rest, index =>
      ⟨_, position_lt index.1 (position (next :: rest) index.2)⟩

/-- The index at a row-major position of a shape. -/
@[trust_claim] def unposition :
    (shape : Shape) → Fin (size shape) → Index shape
  | [], _ => ()
  | [_], place => (place, ())
  | _ :: next :: rest, place =>
      (⟨place.val / size (next :: rest), Nat.div_lt_of_lt_mul place.isLt⟩,
        unposition (next :: rest) ⟨place.val % size (next :: rest),
          Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) place.isLt))⟩)

/-- A position is the position of its index. -/
@[trust_claim] theorem position_unposition :
    (shape : Shape) → (place : Fin (size shape)) →
      position shape (unposition shape place) = place
  | [], place => Fin.ext (by
      have below : place.val < 1 := place.isLt
      show 0 = place.val
      omega)
  | [_], _ => rfl
  | _ :: next :: rest, place => Fin.ext (by
      dsimp only [position, unposition]
      rw [position_unposition (next :: rest)]
      exact Nat.div_add_mod' place.val (size (next :: rest)))

/-- An index is the index at its position. -/
@[trust_claim] theorem unposition_position :
    (shape : Shape) → (index : Index shape) →
      unposition shape (position shape index) = index
  | [], () => rfl
  | [_], _ => rfl
  | _ :: next :: rest, index => by
      have below := (position (next :: rest) index.2).isLt
      have positive : 0 < size (next :: rest) := Nat.lt_of_le_of_lt (Nat.zero_le _) below
      have quotient :
          (index.1.val * size (next :: rest) + (position (next :: rest) index.2).val) /
              size (next :: rest) = index.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt below, Nat.zero_add]
      have remainder :
          (index.1.val * size (next :: rest) + (position (next :: rest) index.2).val) %
              size (next :: rest) = (position (next :: rest) index.2).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt below]
      exact Prod.ext (Fin.ext quotient)
        ((congrArg (unposition (next :: rest)) (Fin.ext remainder)).trans
          (unposition_position (next :: rest) index.2))

private theorem ofFn_rows {α : Type} (columns : Nat) :
    (rows : Nat) → (entry : Fin (columns * rows) → α) →
      List.ofFn entry = (List.finRange rows).flatMap fun row =>
        List.ofFn fun column : Fin columns => entry ⟨_, position_lt row column⟩
  | 0, entry => by
      rw [List.finRange_zero, List.flatMap_nil]
      exact List.ofFn_zero
  | rows + 1, entry => by
      rw [show List.ofFn entry = _ from List.ofFn_add (n := columns * rows) (m := columns) (f := entry),
        ofFn_rows columns rows, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton]
      exact congrArg (fun last => _ ++ last) (congrArg List.ofFn (funext fun column =>
        congrArg entry (Fin.ext (by
          show columns * rows + column.val = rows * columns + column.val
          rw [Nat.mul_comm]))))

/-- `enumerate` lists a shape's indices in row-major order. -/
@[trust_claim] theorem enumerate_positions :
    (shape : Shape) →
      enumerate shape = List.ofFn (unposition shape)
  | [] => rfl
  | [extent] =>
      ((List.flatMap_map (fun coordinate => (coordinate, ())) (fun pair => [pair])
          (List.finRange extent)).symm.trans (List.flatMap_singleton' _)).trans List.map_ofFn
  | extent :: next :: rest => by
      rw [enumerate, enumerate_positions (next :: rest)]
      refine Eq.trans ?_ (ofFn_rows (size (next :: rest)) extent (unposition (extent :: next :: rest))).symm
      refine congrArg (fun block => (List.finRange extent).flatMap block) (funext fun row => ?_)
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun column =>
        (unposition_position (extent :: next :: rest) (row, unposition (next :: rest) column)).symm.trans
          (congrArg (unposition (extent :: next :: rest)) (Fin.ext (by
            show row.val * size (next :: rest) + (position (next :: rest) (unposition (next :: rest) column)).val =
              row.val * size (next :: rest) + column.val
            rw [position_unposition]))))

end RePPL.Ch.Syntax.Type.Shape
