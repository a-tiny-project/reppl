module

public import Probability.Measure.Kernel.Pi.Recursive

set_option autoImplicit false

/-!
# Recursive tables whose cells read only their own row

Keys are pairs of a row and a column. A body is row-local when the cell at a key
reads the lower table only through the key's own row (`RowLocal`). Then the rows
of the recursive table are independent: its law, read as a table of rows, is the
product of its row marginals (`piRec_rows_isProduct`). No assumption is made on
the rank: a cell may read any lower cell of its row, and rows may interleave in
rank.

The proof goes through the randomizer. The table does not depend on the
randomizer (`piRec_congr`), so it may be built from one that reads only the
key's row (`rowSelection`). Then each row is a function of the seeds at that
row's keys (`recTable_row`), so of one block of the seeds (`row_eq_rowFrom`),
and functions of disjoint blocks of independent seeds are independent
(`Pi.IsProduct.blocks`, `Pi.IsProduct.map`). Reading the rows needs only that
each row is a measurable set of keys.
-/

namespace Probability.Measure.Kernel
public section
open Probability.Real Probability.Measure.Real

universe u v w x y
variable {α : Type u} {ρ : Type v} {γ : Type y} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space (ρ × γ)} {target : Space β}

attribute [local instance] Classical.propDecidable

/-- A choice between two measurable maps on a measurable region is measurable. -/
theorem measurable_ite {δ : Type x} {domain : Space δ} {region : Set δ}
    (regionMeasurable : domain.Measurable region) {left right : δ → β}
    (leftMeasurable : MeasurableMap domain target left)
    (rightMeasurable : MeasurableMap domain target right) :
    MeasurableMap domain target (fun point => if region point then left point else right point) := by
  intro set measurable
  have same : Set.preimage (fun point => if region point then left point else right point) set =
      Set.union (Set.inter region (Set.preimage left set))
        (Set.inter (Set.complement region) (Set.preimage right set)) := by
    apply Set.ext
    intro point
    by_cases member : region point <;> simp [Set.preimage, Set.union, Set.inter,
      Set.complement, member]
  rw [same]
  exact domain.union (domain.inter regionMeasurable (leftMeasurable measurable))
    (domain.inter (domain.complement regionMeasurable) (rightMeasurable measurable))

/-- A masked table keeping only one row. -/
@[expose] noncomputable def rowMask (row : ρ) (table : Masked (ρ × γ) β) : Masked (ρ × γ) β :=
  fun key => if row = key.1 then table key else Sum.inl ()

/-- A body whose cell at a key reads the lower table only through the key's
row. -/
@[expose] def RowLocal (body : Kernel (RecSource keySpace source target) target) : Prop :=
  ∀ key table input, body (key, rowMask key.1 table, input) = body (key, table, input)

/-- Keeping the key's row of the lower table is measurable when each row is a
measurable set of keys. -/
theorem rowMask_measurable (rows : ∀ row : ρ, keySpace.Measurable fun key => key.1 = row) :
    MeasurableMap (RecSource keySpace source target) (RecSource keySpace source target)
      (fun point => (point.1, rowMask point.1.1 point.2.1, point.2.2)) := by
  have key : MeasurableMap (RecSource keySpace source target) keySpace Prod.fst :=
    Space.first_measurable keySpace (Space.product (maskedSpace (ρ × γ) target) source)
  have rest : MeasurableMap (RecSource keySpace source target)
      (Space.product (maskedSpace (ρ × γ) target) source) Prod.snd :=
    Space.second_measurable keySpace (Space.product (maskedSpace (ρ × γ) target) source)
  have table : MeasurableMap (RecSource keySpace source target) (maskedSpace (ρ × γ) target)
      (fun point => point.2.1) :=
    MeasurableMap.comp (Space.first_measurable (maskedSpace (ρ × γ) target) source) rest
  have mask : MeasurableMap (RecSource keySpace source target) (maskedSpace (ρ × γ) target)
      (fun point => rowMask point.1.1 point.2.1) :=
    Space.pi_measurable fun entry =>
      measurable_ite (key (rows entry.1))
        (MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : ρ × γ => Space.sum (Space.discrete Unit) target)
            entry)
          table)
        (MeasurableMap.constant _ _ (Sum.inl ()))
  have result : MeasurableMap (RecSource keySpace source target)
      (Space.product keySpace (Space.product (maskedSpace (ρ × γ) target) source))
      (fun point => (point.1, rowMask point.1.1 point.2.1, point.2.2)) :=
    Space.pair_measurable key (Space.pair_measurable mask
      (MeasurableMap.comp (Space.second_measurable (maskedSpace (ρ × γ) target) source) rest))
  exact @result

/-- A randomizer of a row-local body that reads only the key's row. -/
@[expose] noncomputable def rowSelection {body : Kernel (RecSource keySpace source target) target}
    (selection : Randomizer body) (local_ : RowLocal body)
    (rows : ∀ row : ρ, keySpace.Measurable fun key => key.1 = row) : Randomizer body where
  function := fun pair =>
    selection.function ((pair.1.1, rowMask pair.1.1.1 pair.1.2.1, pair.1.2.2), pair.2)
  measurable := MeasurableMap.comp selection.measurable
    (Space.pair_measurable
      (MeasurableMap.comp (rowMask_measurable rows)
        (Space.first_measurable (RecSource keySpace source target) unitBorel))
      (Space.second_measurable (RecSource keySpace source target) unitBorel))
  law := fun input => (selection.law _).trans (local_ input.1 input.2.1 input.2.2)

variable {body : Kernel (RecSource keySpace source target) target}
  (order : WellOrder ι) (rank : ρ × γ → ι) (encode : ρ × γ → Nat)
  (selection : Randomizer body) (local_ : RowLocal body)
  (rows : ∀ row : ρ, keySpace.Measurable fun key => key.1 = row)

/-- Built from a row-reading randomizer, a row of the table reads only the
seeds at that row's keys. -/
theorem recTable_row (input : α) {seeds other : Nat → UnitInterval} (row : ρ)
    (agree : ∀ column, seeds (encode (row, column)) = other (encode (row, column))) (column : γ) :
    recTable order rank encode (rowSelection selection local_ rows) (input, seeds) (row, column) =
      recTable order rank encode (rowSelection selection local_ rows) (input, other)
        (row, column) := by
  suffices every : ∀ key : ρ × γ, key.1 = row →
      recTable order rank encode (rowSelection selection local_ rows) (input, seeds) key =
        recTable order rank encode (rowSelection selection local_ rows) (input, other) key from
    every (row, column) rfl
  intro key
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => key.1 = row →
      recTable order rank encode (rowSelection selection local_ rows) (input, seeds) key =
        recTable order rank encode (rowSelection selection local_ rows) (input, other) key) key ?_
  intro key previous inRow
  rw [recTable_unfold, recTable_unfold]
  have masks : rowMask key.1 (lowerTable order rank (rank key)
        (recTable order rank encode (rowSelection selection local_ rows) (input, seeds))) =
      rowMask key.1 (lowerTable order rank (rank key)
        (recTable order rank encode (rowSelection selection local_ rows) (input, other))) := by
    funext entry
    unfold rowMask
    by_cases same : key.1 = entry.1
    · rw [ite_eq_left same, ite_eq_left same]
      by_cases below : order.lt (rank entry) (rank key)
      · rw [lowerTable_below below, lowerTable_below below,
          previous entry below (same.symm.trans inRow)]
      · rw [lowerTable_above below, lowerTable_above below]
    · rw [ite_eq_right same, ite_eq_right same]
  have seed : seeds (encode key) = other (encode key) := by
    obtain ⟨keyRow, keyColumn⟩ := key
    cases inRow
    exact agree keyColumn
  show selection.function ((key, rowMask key.1 (lowerTable order rank (rank key)
        (recTable order rank encode (rowSelection selection local_ rows) (input, seeds))), input),
        seeds (encode key)) =
      selection.function ((key, rowMask key.1 (lowerTable order rank (rank key)
        (recTable order rank encode (rowSelection selection local_ rows) (input, other))), input),
        other (encode key))
  rw [masks, seed]

/-- The seeds that hold a block at one row's keys and `unitZero` elsewhere. -/
@[expose] noncomputable def fillRow (row : ρ) (block : γ → UnitInterval) : Nat → UnitInterval :=
  fun code => if found : ∃ column, encode (row, column) = code
    then block (Classical.choose found) else unitZero

theorem fillRow_measurable (row : ρ) :
    MeasurableMap (Space.pi fun _ : γ => unitBorel) (Space.pi fun _ : Nat => unitBorel)
      (fillRow encode row) := by
  refine Space.pi_measurable fun code => ?_
  by_cases found : ∃ column, encode (row, column) = code
  · have same : (fun block : γ → UnitInterval => fillRow encode row block code) =
        fun block => block (Classical.choose found) :=
      funext fun _ => dite_eq_left found
    rw [same]
    exact Space.coordinate_measurable (fun _ : γ => unitBorel) (Classical.choose found)
  · have same : (fun block : γ → UnitInterval => fillRow encode row block code) =
        fun _ => unitZero :=
      funext fun _ => dite_eq_right found
    rw [same]
    exact MeasurableMap.constant _ _ _

/-- A row of the table, as a function of the seeds at that row's keys. -/
@[expose] noncomputable def rowFrom (input : α) (row : ρ) (block : γ → UnitInterval) : γ → β :=
  fun column => recTable order rank encode (rowSelection selection local_ rows)
    (input, fillRow encode row block) (row, column)

theorem rowFrom_measurable (input : α) (row : ρ) :
    MeasurableMap (Space.pi fun _ : γ => unitBorel) (Space.pi fun _ : γ => target)
      (rowFrom order rank encode selection local_ rows input row) :=
  Space.pi_measurable fun column =>
    MeasurableMap.comp
      (recTable_coordinate_measurable order rank encode (rowSelection selection local_ rows)
        (row, column))
      (Space.pair_measurable (MeasurableMap.constant _ _ input) (fillRow_measurable encode row))

/-- Each row of the table is its row function at the seeds of that row. -/
theorem row_eq_rowFrom (injective : Function.Injective encode) (input : α)
    (seeds : Nat → UnitInterval) (row : ρ) :
    (fun column => recTable order rank encode (rowSelection selection local_ rows) (input, seeds)
        (row, column)) =
      rowFrom order rank encode selection local_ rows input row
        fun column => seeds (encode (row, column)) := by
  funext column
  refine recTable_row order rank encode selection local_ rows input row (fun other => ?_) column
  have found : ∃ column, encode (row, column) = encode (row, other) := ⟨other, rfl⟩
  show seeds (encode (row, other)) = fillRow encode row _ (encode (row, other))
  unfold fillRow
  rw [dite_eq_left found]
  have chosen := (Prod.mk.inj (injective (Classical.choose_spec found))).2
  rw [chosen]

theorem curry_measurable :
    MeasurableMap (Space.pi fun _ : ρ × γ => target)
      (Space.pi fun _ : ρ => Space.pi fun _ : γ => target)
      (fun table row column => table (row, column)) :=
  Space.pi_measurable fun row => Space.pi_measurable fun column =>
    Space.coordinate_measurable (fun _ : ρ × γ => target) (row, column)

theorem row_measurable (row : ρ) :
    MeasurableMap (Space.pi fun _ : ρ × γ => target) (Space.pi fun _ : γ => target)
      (fun table column => table (row, column)) :=
  Space.pi_measurable fun column => Space.coordinate_measurable (fun _ : ρ × γ => target) (row, column)

include local_ rows in
/-- A recursive table over rows and columns whose body is row-local has
independent rows: read as a table of rows, its law is the product of its row
marginals. -/
theorem piRec_rows_isProduct (injective : Function.Injective encode) (input : α) :
    Pi.IsProduct
      ((piRec order rank encode selection input).map _ curry_measurable)
      fun row => (piRec order rank encode selection input).map _ (row_measurable row) := by
  rw [piRec_congr order rank injective injective selection (rowSelection selection local_ rows)
    input]
  have blocks := Memo.uniformSequence_isProduct.blocks (fun row column => encode (row, column))
    fun row column other position same => Prod.mk.inj (injective same)
  have mapped := blocks.map (rowFrom order rank encode selection local_ rows input)
    (rowFrom_measurable order rank encode selection local_ rows input)
  have equal : (piRec order rank encode (rowSelection selection local_ rows) input).map _
      curry_measurable =
      (Memo.uniformSequence.map (fun point row column => point (encode (row, column)))
          (Space.pi_measurable fun row => Space.pi_reindex (fun _ : Nat => unitBorel)
            (fun column => encode (row, column)))).map
        (fun blocks row => rowFrom order rank encode selection local_ rows input row (blocks row))
        (Space.pi_map (rowFrom_measurable order rank encode selection local_ rows input)) := by
    rw [piRec_apply, Measure.map_comp, Measure.map_comp]
    congr 1
    funext seeds row
    exact row_eq_rowFrom order rank encode selection local_ rows injective input seeds row
  rw [equal]
  refine mapped.congr_laws fun row => ?_
  rw [← mapped.coordinate row, ← equal, Measure.map_comp]

end
end Probability.Measure.Kernel
