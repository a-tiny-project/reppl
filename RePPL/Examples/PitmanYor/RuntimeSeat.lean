import RePPL.Examples.PitmanYor
import RePPL.Examples.PitmanYor.Exchange
import RePPL.Distributions.Categorical.Runtime.Call
import Trust.Claim

/-! # The Pitman–Yor seat weights over a runtime seating

`seatWeights` is the Pitman–Yor predictive as a runtime list, one entry per
open table and one for the next table, so its length is `K + 1` for `K` open
tables and no lane bound is fixed in advance. It reads the seating, then the
strength `θ` and the discount `d`, from its context. Entry `k < K` is
`(c_k - d)/(θ + t)` and entry `K` is `(θ + K d)/(θ + t)`, for `t` items, and on
the empty seating the one entry is `1`: each entry is the seat factor
`seatFactor θ d` at its table (`seatWeights_eval`). The weights are what
`Categorical.Runtime.pick` takes, and `choose θ d` draws the next item's table
from them at the strength and discount `θ` and `d`, two runtime values.

The code counts the tables in one pass (`tableCount`) and the items in another
(`denominator`), lists the tables `0, …, K - 1` by a pass that counts down from
`K` (`lanes`), and maps each table to its weight (`weights`). The list of tables
needs `K` items, which every valid seating has (`Valid.tables_le_length`), so
`seatWeights_eval` holds whenever `K ≤ t`.

`appendixWeights` is the weights at `θ = 1`, `d = 1/2` over the seating alone.
Its entries are the rational shares `seatShare` and `newShare`
(`appendixWeights_valid`).
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor.Runtime

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Real Problib.Real.Construction
open scoped Problib.Real.Grind

/-- The seating, then the strength `θ` and the discount `d`. -/
abbrev Seating : Ctx := [.list .nat, .real, .real]

/-- The context once the table count and the denominator are bound. -/
abbrev Counted : Ctx := [.real, .nat, .list .nat, .real, .real]

/-- The table-listing pass's state: the tables listed, then the items passed. -/
abbrev LaneState : Ty := .product (.list .nat) .nat

/-- The number of open tables: one past the largest label. -/
ch def tableCount (d : ℝ) (θ : ℝ) (seating : List ℕ) ⊢ ℕ :=
  foldr (fun (label : ℕ) => fun (frontier : ℕ) =>
    if frontier < label + 1 then label + 1 else frontier) 0 seating

/-- The predictive's denominator `θ + t`: the strength plus the items. -/
ch def denominator (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) ⊢ ℝ :=
  foldr (fun (label : ℕ) => fun (total : ℝ) => total + 1) θ seating

/-- One item of the table-listing pass: while fewer than `K` items have passed,
it lists table `K - 1 - i` in front, for `i` items passed. -/
ch def laneStep (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) (item : ℕ)
    (state : List ℕ × ℕ) ⊢ List ℕ × ℕ :=
  (if state.2 < count then (count - state.2 - 1) :: state.1 else state.1, state.2 + 1)

/-- The table-listing pass. -/
ch def laneFold (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) ⊢ List ℕ × ℕ :=
  foldr (fun (item : ℕ) => fun (state : List ℕ × ℕ) => laneStep) (([] : List ℕ), 0) seating

/-- The open tables `0, …, K - 1`, in order. -/
ch def lanes (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) ⊢ List ℕ :=
  laneFold.1

/-- The items at the table bound beneath the weights built so far. -/
ch def tableItems (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) (table : ℕ)
    (built : List ℝ≥0) ⊢ ℝ :=
  foldr (fun (label : ℕ) => fun (items : ℝ) => if label == table then items + 1 else items) 0 seating

/-- An open table's weight, `(c_k - d)/(θ + t)`. -/
ch def occupiedWeight (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) (table : ℕ)
    (built : List ℝ≥0) ⊢ ℝ≥0 :=
  toNNReal ((tableItems - d) / total)

/-- The next table's weight: `1` on the empty seating, and `(θ + K d)/(θ + t)`
once a table is open. -/
ch def newWeight (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) ⊢ ℝ≥0 :=
  if count == 0 then toNNReal 1 else toNNReal ((θ + toReal count * d) / total)

/-- Each open table's weight, then the next table's. -/
ch def weights (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) ⊢ List ℝ≥0 :=
  foldr (fun (table : ℕ) => fun (built : List ℝ≥0) => occupiedWeight :: built) [newWeight] lanes

/-- The Pitman–Yor predictive, one weight per open table and one for the next,
from the runtime seating, strength and discount. -/
@[trust_claim] ch def seatWeights (d : ℝ) (θ : ℝ) (seating : List ℕ) ⊢ List ℝ≥0 :=
  let count := tableCount
  let total := denominator
  weights

theorem seatWeights_pure : Pure seatWeights := rfl

/-! ### The weights as seat factors -/

private theorem blt_true {left right : Nat} (holds : Nat.blt left right = true) :
    left < right := Nat.blt_eq.mp holds

private theorem blt_false {left right : Nat} (fails : Nat.blt left right = false) :
    ¬left < right := fun below => by rw [Nat.blt_eq.mpr below] at fails; cases fails

/-- The table count read from the right. -/
private theorem foldl_tables (seating : List Nat) : ∀ start : Nat,
    seating.foldl (fun frontier label => max frontier (label + 1)) start =
      max start (seating.foldr (fun label frontier => max frontier (label + 1)) 0) := by
  induction seating with
  | nil => intro start; exact (Nat.max_zero start).symm
  | cons label rest previous =>
      intro start
      rw [List.foldl_cons, previous, List.foldr_cons]
      omega

/-- A seating with an item has an open table. -/
theorem tables_ne_zero {seating : List Nat} (nonempty : seating ≠ []) : tables seating ≠ 0 := by
  obtain ⟨label, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  rw [tables, foldl_tables, Nat.zero_max, List.foldr_cons]
  omega

private theorem natCast_succ (count : Nat) :
    ((count + 1 : Nat) : Dedekind.selection.Carrier) =
      (count : Dedekind.selection.Carrier) + 1 := by
  show Dedekind.selection.ofRat ((count + 1 : Nat) : Rat) =
    Dedekind.add (Dedekind.selection.ofRat (count : Rat))
      (Dedekind.selection.ofRat ((1 : Nat) : Rat))
  rw [Rat.natCast_add, Dedekind.ofRat_add]

theorem tableCount_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    tableCount.eval base rfl (seating, θ, d, ()) = tables seating := by
  rw [tables, foldl_tables, Nat.zero_max]
  simp only [tableCount, Phrase.eval, Var.get, BinaryOp.eval, Nat.add_eq]
  induction seating with
  | nil => rfl
  | cons label rest previous =>
      simp only [List.foldr_cons, previous]
      split
      · next holds => exact (Nat.max_eq_right (Nat.le_of_lt (blt_true holds))).symm
      · next fails => exact (Nat.max_eq_left (Nat.le_of_not_lt (blt_false fails))).symm

theorem denominator_eval (count : Nat) (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    denominator.eval base rfl (count, seating, θ, d, ()) =
      θ + (seating.length : Dedekind.selection.Carrier) := by
  show seating.foldr (fun _ value => base.realAdd value (base.realLiteral 1)) θ = _
  induction seating with
  | nil =>
      show θ = θ + ((0 : Nat) : Dedekind.selection.Carrier)
      have zero : ((0 : Nat) : Dedekind.selection.Carrier) = 0 := rfl
      rw [zero]
      grind
  | cons label rest previous =>
      rw [List.foldr_cons, previous, List.length_cons, natCast_succ]
      show θ + (rest.length : Dedekind.selection.Carrier) + 1 = _
      grind

/-- The table-listing pass after `m` items: the last `min K m` tables of
`0, …, K - 1`, and the count `m`. -/
theorem laneFold_eval (denominator : base.real) (count : Nat) (seating : List Nat)
    (θ d : Dedekind.selection.Carrier) :
    laneFold.eval base rfl (denominator, count, seating, θ, d, ()) =
      (List.range' (count - min count seating.length) (min count seating.length),
        seating.length) := by
  simp only [laneFold, laneStep, Phrase.eval, Var.get, BinaryOp.eval, Nat.add_eq, Nat.sub_eq]
  induction seating with
  | nil => simp
  | cons item rest previous =>
      simp only [List.foldr_cons, previous, List.length_cons]
      split
      · next holds =>
          have below := blt_true holds
          rw [Nat.min_eq_right (Nat.succ_le_of_lt below), Nat.min_eq_right (Nat.le_of_lt below),
            List.range'_succ, Nat.sub_sub,
            show count - (rest.length + 1) + 1 = count - rest.length by omega]
      · next fails =>
          have above := Nat.le_of_not_lt (blt_false fails)
          rw [Nat.min_eq_left (Nat.le_succ_of_le above), Nat.min_eq_left above]

theorem lanes_eval (denominator : base.real) (seating : List Nat)
    (θ d : Dedekind.selection.Carrier) (fits : tables seating ≤ seating.length) :
    lanes.eval base rfl (denominator, tables seating, seating, θ, d, ()) =
      List.range (tables seating) := by
  show (laneFold.eval base rfl (denominator, tables seating, seating, θ, d, ())).1 = _
  rw [laneFold_eval, Nat.min_eq_left fits, Nat.sub_self, List.range_eq_range']

theorem tableItems_eval (built : List NNReal) (table : Nat) (denominator : base.real)
    (count : Nat) (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    tableItems.eval base rfl (built, table, denominator, count, seating, θ, d, ()) =
      base.realLiteral (seating.count table : Rat) := by
  simp only [tableItems, Phrase.eval, Var.get, BinaryOp.eval]
  induction seating with
  | nil => rfl
  | cons item rest previous =>
      simp only [List.foldr_cons, previous]
      split
      · next holds =>
          have same : item = table := Nat.eq_of_beq_eq_true holds
          subst same
          rw [List.count_cons_self]
          show Dedekind.add _ _ = Dedekind.selection.ofRat _
          rw [show ((rest.count item + 1 : Nat) : Rat) = (rest.count item : Rat) + 1 by
            push_cast; rfl]
          exact (Dedekind.ofRat_add _ _).symm
      · next fails =>
          have differs : item ≠ table := Nat.ne_of_beq_eq_false fails
          rw [List.count_cons_of_ne differs]

theorem occupiedWeight_eval (built : List NNReal) (table : Nat) (seating : List Nat)
    (θ d : Dedekind.selection.Carrier) :
    occupiedWeight.eval base rfl (built, table, θ + (seating.length : Dedekind.selection.Carrier),
        tables seating, seating, θ, d, ()) =
      NNReal.ofReal (((seating.count table : Dedekind.selection.Carrier) - d) /
        (θ + (seating.length : Dedekind.selection.Carrier))) := by
  show base.toNNReal (Dedekind.div (Dedekind.sub (tableItems.eval base rfl (built, table,
      θ + (seating.length : Dedekind.selection.Carrier), tables seating, seating, θ, d, ())) d)
      (θ + (seating.length : Dedekind.selection.Carrier))) = _
  rw [tableItems_eval]
  rfl

theorem newWeight_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    newWeight.eval base rfl
        (θ + (seating.length : Dedekind.selection.Carrier), tables seating, seating, θ, d, ()) =
      NNReal.ofReal (seatFactor θ d seating (tables seating)) := by
  simp only [newWeight, Phrase.eval, Var.get, BinaryOp.eval]
  by_cases empty : seating = []
  · subst empty
    have zero : tables ([] : List Nat) = 0 := rfl
    unfold seatFactor
    rw [ite_eq_left rfl, ite_eq_left zero]
    rfl
  · unfold seatFactor
    rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    split
    · next holds => exact absurd (Nat.eq_of_beq_eq_true holds) (tables_ne_zero empty)
    · rfl

private theorem foldr_cons_map {α β : Type} (function : α → β) (last : β) :
    ∀ items : List α, items.foldr (fun item built => function item :: built) [last] =
      items.map function ++ [last]
  | [] => rfl
  | item :: rest => congrArg (function item :: ·) (foldr_cons_map function last rest)

/-- The weights at a seating with at least as many items as tables: the seat
factor at each open table, then at the next. -/
@[trust_claim] theorem seatWeights_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier)
    (fits : tables seating ≤ seating.length) :
    seatWeights.eval base seatWeights_pure (seating, θ, d, ()) =
      (List.range (tables seating + 1)).map fun table =>
        NNReal.ofReal (seatFactor θ d seating table) := by
  show weights.eval base rfl (denominator.eval base rfl
      (tableCount.eval base rfl (seating, θ, d, ()), seating, θ, d, ()),
      tableCount.eval base rfl (seating, θ, d, ()), seating, θ, d, ()) = _
  rw [tableCount_eval, denominator_eval]
  show (lanes.eval base rfl (θ + (seating.length : Dedekind.selection.Carrier), tables seating,
      seating, θ, d, ())).foldr (fun table built => occupiedWeight.eval base rfl (built, table,
        θ + (seating.length : Dedekind.selection.Carrier), tables seating, seating, θ, d, ()) ::
          built)
    [newWeight.eval base rfl
      (θ + (seating.length : Dedekind.selection.Carrier), tables seating, seating, θ, d, ())] = _
  rw [lanes_eval _ _ _ _ fits, newWeight_eval]
  simp only [occupiedWeight_eval]
  rw [foldr_cons_map, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  apply List.map_congr_left
  intro table member
  have below := List.mem_range.mp member
  have nonempty : seating ≠ [] := fun empty => by
    subst empty
    exact Nat.not_lt_zero _ below
  unfold seatFactor
  rw [ite_eq_right nonempty, ite_eq_left below]

/-- On a valid seating, the weights are the seat factor at each open table,
then at the next. -/
@[trust_claim] theorem seatWeights_valid {seating : List Nat} (valid : Valid seating)
    (θ d : Dedekind.selection.Carrier) :
    seatWeights.eval base seatWeights_pure (seating, θ, d, ()) =
      (List.range (tables seating + 1)).map fun table =>
        NNReal.ofReal (seatFactor θ d seating table) :=
  seatWeights_eval seating θ d valid.tables_le_length

/-- The weights have one entry per open table and one for the next. -/
@[trust_claim] theorem seatWeights_length {seating : List Nat} (valid : Valid seating)
    (θ d : Dedekind.selection.Carrier) :
    (seatWeights.eval base seatWeights_pure (seating, θ, d, ())).length =
      tables seating + 1 := by
  rw [seatWeights_valid valid, List.length_map, List.length_range]

/-! ### The seat draw -/

section Choose

variable {context : Ctx}

/-- The seating, the strength and the discount beneath the two binders that
hold the strength and the discount. -/
def parameterScope : Renaming Seating (.real :: .real :: .list .nat :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail .head => .head
  | _, .tail (.tail .head) => .tail .head

/-- The weights at the seating at the head, the strength `θ` and the discount
`d`. -/
def seatParameters (θ d : Val context .real) : Val (.list .nat :: context) (.list .nnreal) :=
  .app (.lam (.app (.lam (seatWeights.rename parameterScope))
      ((θ.rename (Renaming.weaken (.list .nat))).rename (Renaming.weaken .real))))
    (d.rename (Renaming.weaken (.list .nat)))

theorem seatParameters_pure {θ d : Val context .real} (θpure : Pure θ) (dpure : Pure d) :
    Pure (seatParameters θ d) := by
  simp [Ch.Pure, seatParameters, Phrase.admitted, Phrase.admitted_rename, θpure, dpure,
    seatWeights_pure]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The weights read the seating, then the strength and discount at the
environment. -/
theorem seatParameters_eval {θ d : Val context .real} (θpure : Pure θ) (dpure : Pure d)
    (seating : List Nat) (environment : Env base context) :
    (seatParameters θ d).eval base (seatParameters_pure θpure dpure) (seating, environment) =
      seatWeights.eval base seatWeights_pure
        (seating, θ.eval base θpure environment, d.eval base dpure environment, ()) := by
  simp only [seatParameters, Phrase.eval, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  rfl

/-- Draw the next item's table from the weights at the seating, `θ` and `d`, as
a choice with no auxiliary value. -/
def choose (θ d : Val context .real) : Code (.list .nat :: context) .sfin (.product .nat .unit) :=
  .lift (Phrase.bind (left := .prob) (right := .prob)
    (Distributions.Categorical.Runtime.call (seatParameters θ d))
    (.ret (.pair (.var .head) .unit)))

theorem seatCall_interpretable {θ d : Val context .real} (θpure : Pure θ) (dpure : Pure d) :
    HigherOrder.Interpretable (Distributions.Categorical.Runtime.call (seatParameters θ d)) :=
  Distributions.Categorical.Runtime.call_interpretable
    (HigherOrder.Interpretable.of_pure (seatParameters_pure θpure dpure))

theorem choose_interpretable {θ d : Val context .real} (θpure : Pure θ) (dpure : Pure d) :
    HigherOrder.Interpretable (choose θ d) :=
  ⟨seatCall_interpretable θpure dpure, trivial, trivial⟩

end Choose

/-! ### The weights at `θ = 1`, `d = 1/2` -/

/-- The weights at `θ = 1`, `d = 1/2` over the seating alone. -/
@[trust_claim] def appendixWeights : Val [.list .nat] (.list .nnreal) :=
  seatParameters (context := []) (.real 1) (.real (1 / 2))

theorem appendixWeights_pure : Pure appendixWeights := seatParameters_pure rfl rfl

/-- An open table's weight at a seating, `(c_k - 1/2)/(t + 1)`. -/
noncomputable def seatShare (seating : List Nat) (table : Nat) : NNReal :=
  NNReal.ofReal (Dedekind.selection.ofRat
    (((seating.count table : Rat) - 1 / 2) / ((seating.length : Rat) + 1)))

/-- The next table's weight at a seating, `(1 + K/2)/(t + 1)`. -/
noncomputable def newShare (seating : List Nat) : NNReal :=
  NNReal.ofReal (Dedekind.selection.ofRat
    ((1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1)))

/-- An open table's share is the seat factor there at `θ = 1`, `d = 1/2`. -/
theorem seatShare_seatFactor {seating : List Nat} {table : Nat}
    (below : table < tables seating) :
    seatShare seating table = NNReal.ofReal (seatFactor (Dedekind.selection.ofRat 1)
      (Dedekind.selection.ofRat (1 / 2)) seating table) := by
  have nonempty : seating ≠ [] := fun empty => by
    subst empty
    exact Nat.not_lt_zero _ below
  unfold seatFactor seatShare
  rw [ite_eq_right nonempty, ite_eq_left below, Dedekind.ofRat_div, Dedekind.ofRat_sub,
    Dedekind.ofRat_add]
  show NNReal.ofReal (((seating.count table : Dedekind.selection.Carrier) -
      Dedekind.selection.ofRat (1 / 2)) / ((seating.length : Dedekind.selection.Carrier) + 1)) =
    NNReal.ofReal (((seating.count table : Dedekind.selection.Carrier) -
      Dedekind.selection.ofRat (1 / 2)) / (1 + (seating.length : Dedekind.selection.Carrier)))
  congr 1
  grind

/-- The next table's share is the seat factor there at `θ = 1`, `d = 1/2`. -/
theorem newShare_seatFactor (seating : List Nat) :
    newShare seating = NNReal.ofReal (seatFactor (Dedekind.selection.ofRat 1)
      (Dedekind.selection.ofRat (1 / 2)) seating (tables seating)) := by
  by_cases empty : seating = []
  · subst empty
    have zero : tables ([] : List Nat) = 0 := rfl
    unfold seatFactor newShare
    rw [ite_eq_left rfl, ite_eq_left zero]
    show NNReal.ofReal (Dedekind.selection.ofRat
        ((1 + 1 / 2 * ((0 : Nat) : Rat)) / (((0 : Nat) : Rat) + 1))) =
      NNReal.ofReal (Dedekind.selection.ofRat 1)
    rw [show (1 + 1 / 2 * ((0 : Nat) : Rat)) / (((0 : Nat) : Rat) + 1) = 1 by
      simp
      rw [Rat.add_zero, Rat.zero_add, Rat.div_def, Rat.mul_inv_cancel _ (by decide)]]
  · unfold seatFactor newShare
    rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      Dedekind.ofRat_div, Dedekind.ofRat_add, Dedekind.ofRat_add, Dedekind.ofRat_mul]
    show NNReal.ofReal ((1 + Dedekind.selection.ofRat (1 / 2) *
        (tables seating : Dedekind.selection.Carrier)) /
          ((seating.length : Dedekind.selection.Carrier) + 1)) =
      NNReal.ofReal ((1 + (tables seating : Dedekind.selection.Carrier) *
        Dedekind.selection.ofRat (1 / 2)) / (1 + (seating.length : Dedekind.selection.Carrier)))
    congr 1
    grind

/-- On a valid seating, the weights at `θ = 1`, `d = 1/2` are each open table's
share, then the next table's. -/
@[trust_claim] theorem appendixWeights_valid {seating : List Nat} (valid : Valid seating) :
    appendixWeights.eval base appendixWeights_pure (seating, ()) =
      (List.range (tables seating)).map (seatShare seating) ++ [newShare seating] := by
  rw [show appendixWeights.eval base appendixWeights_pure (seating, ()) =
      seatWeights.eval base seatWeights_pure
        (seating, Dedekind.selection.ofRat 1, Dedekind.selection.ofRat (1 / 2), ()) from
    seatParameters_eval (context := []) rfl rfl seating (), seatWeights_valid valid,
    List.range_succ, List.map_append, List.map_singleton, newShare_seatFactor]
  congr 1
  apply List.map_congr_left
  intro table member
  exact (seatShare_seatFactor (List.mem_range.mp member)).symm

/-- The weights at `θ = 1`, `d = 1/2` have one entry per open table and one for
the next. -/
@[trust_claim] theorem appendixWeights_length {seating : List Nat} (valid : Valid seating) :
    (appendixWeights.eval base appendixWeights_pure (seating, ())).length =
      tables seating + 1 := by
  rw [appendixWeights_valid valid, List.length_append, List.length_map, List.length_range]
  rfl

end RePPL.Examples.PitmanYor.Runtime
