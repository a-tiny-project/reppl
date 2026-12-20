module
public meta import RePPL.Ch.Syntax.Type.Glyph
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Distributions.PitmanYor.Labels
public import Probability.Measure.Exchangeable.PitmanYor.Predictive
public import RePPL.Distributions.Categorical.Runtime.Call
public import RePPL.Ch.Carrier.Stock.Real
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Pitman–Yor seat weights over a runtime seating

`seatWeights` is the Pitman–Yor predictive as a runtime list, one entry per
open table and one for the next table, so its length is `K + 1` for `K` open
tables and no lane bound is fixed in advance. It reads the seating, then the
strength `θ` and the discount `d`, from its context. Entry `k < K` is
`(c_k - d)/(θ + t)` and entry `K` is `(θ + K d)/(θ + t)`, for `t` items, and on
the empty seating the one entry is `1`: each entry is the seat factor
`seatFactor θ d` at its table (`seatWeights_eval`). `categorical` draws a position
from such a list, and `choose θ d` draws the next item's table from them at the
strength and discount `θ` and `d`, two runtime values.

The code counts the tables in one pass (`tableCount`) and the items in another
(`denominator`), lists the tables `0, …, K - 1` by a pass that counts down from
`K` (`lanes`), and maps each table to its weight (`weights`). The list of tables
needs `K` items, which every valid seating has (`Valid.tables_le_length`), so
`seatWeights_eval` holds whenever `K ≤ t`.

-/

set_option autoImplicit false

namespace RePPL.Distributions.PitmanYor.Runtime

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open scoped Probability.Real.Grind

/-- The seating, then the strength `θ` and the discount `d`. -/
abbrev Seating : Ctx := [.list .nat, (.real .all), (.real .all)]

/-- The context once the table count and the denominator are bound. -/
abbrev Counted : Ctx := [(.real .all), .nat, .list .nat, (.real .all), (.real .all)]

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

/-- An open table's weight, `(c_k - d)/(θ + t)`, and `0` where `θ + t` is
zero, as `seatFactor` reads its division by zero. -/
ch def occupiedWeight (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) (table : ℕ)
    (built : List ℝ≥0) ⊢ ℝ≥0 :=
  match toNonzero? total with
  | inl _zero => toNNReal 0
  | inr divisor => toNNReal ((tableItems - d) / divisor)

/-- The next table's weight: `1` on the empty seating, and `(θ + K d)/(θ + t)`
once a table is open, `0` where `θ + t` is zero. -/
ch def newWeight (d : ℝ) (θ : ℝ) (seating : List ℕ) (count : ℕ) (total : ℝ) ⊢ ℝ≥0 :=
  if count == 0 then toNNReal 1 else
    match toNonzero? total with
    | inl _zero => toNNReal 0
    | inr divisor => toNNReal ((θ + toReal count * d) / divisor)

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

private theorem blt_true {left right : Nat} (holds : Nat.blt left right = true) : left < right :=
  Nat.blt_eq.mp holds

private theorem blt_false {left right : Nat} (fails : Nat.blt left right = false) : ¬left < right :=
  fun below => by rw [Nat.blt_eq.mpr below] at fails; cases fails

private theorem natCast_succ (count : Nat) :
    ((count + 1 : Nat) : Dedekind.selection.Carrier) =
      (count : Dedekind.selection.Carrier) + 1 := by
  show Dedekind.selection.ofRat ((count + 1 : Nat) : Rat) =
    Dedekind.add (Dedekind.selection.ofRat (count : Rat))
      (Dedekind.selection.ofRat ((1 : Nat) : Rat))
  rw [Rat.natCast_add, Dedekind.ofRat_add]

theorem tableCount_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    tableCount.eval base rfl
        (Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
          Carrier.Stock.Real.realLift d, ()) = tables seating := by
  rw [tables, foldl_tables, Nat.zero_max]
  simp only [tableCount]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, BinaryOp.eval, Nat.add_eq,
    Surface.Derived.ListLaw.denoteDecode_encode]
  induction seating with
  | nil => rfl
  | cons label rest previous =>
      simp only [List.foldr_cons, previous]
      split
      · next holds => exact (Nat.max_eq_right (Nat.le_of_lt (blt_true holds))).symm
      · next fails => exact (Nat.max_eq_left (Nat.le_of_not_lt (blt_false fails))).symm

theorem denominator_eval (count : Nat) (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    (denominator.eval base rfl
        (count, Surface.Derived.ListLaw.denoteEncode base .nat seating,
          Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ())).val =
      θ + (seating.length : Dedekind.selection.Carrier) := by
  simp only [denominator]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode]
  induction seating with
  | nil =>
      show θ = θ + ((0 : Nat) : Dedekind.selection.Carrier)
      have zero : ((0 : Nat) : Dedekind.selection.Carrier) = 0 := rfl
      rw [zero]
      grind
  | cons label rest previous =>
      rw [List.foldr_cons]
      change base.add _ (base.rat 1) = _
      rw [previous, List.length_cons, natCast_succ]
      show θ + (rest.length : Dedekind.selection.Carrier) + 1 = _
      grind

private theorem laneStep_eval (listed : List Nat) (passed item : Nat)
    (denominator : base.Refined .all) (count : Nat) (encoded : (Ty.list .nat).denote base)
    (θ d : base.Refined .all) :
    laneStep.eval base rfl
        ((Surface.Derived.ListLaw.denoteEncode base .nat listed, passed), item, denominator, count,
          encoded, θ, d, ()) =
      (Surface.Derived.ListLaw.denoteEncode base .nat
          (if passed < count then (count - passed - 1) :: listed else listed),
        passed + 1) := by
  simp only [laneStep, phrase_eval, Var.get, BinaryOp.eval, Nat.add_eq]
  split
  · next holds =>
      rw [ite_eq_left (blt_true holds), Surface.Derived.ListLaw.eval_consValue base _ _]
      simp only [phrase_eval, Var.get, BinaryOp.eval, Surface.Derived.ListLaw.denoteDecode_encode]
      rfl
  · next fails =>
      rw [ite_eq_right (blt_false fails)]
      rfl

private theorem laneFold_items (denominator : base.Refined .all) (count : Nat)
    (encoded : (Ty.list .nat).denote base) (θ d : base.Refined .all) :
    ∀ items : List Nat,
      items.foldr
          (fun item state =>
            laneStep.eval base rfl (state, item, denominator, count, encoded, θ, d, ()))
          (Surface.Derived.ListLaw.denoteEncode base .nat [], (0 : Nat)) =
        (Surface.Derived.ListLaw.denoteEncode base .nat
            (List.range' (count - min count items.length) (min count items.length)),
          items.length)
  | [] => by simp
  | item :: rest => by
      rw [List.foldr_cons, laneFold_items denominator count encoded θ d rest, laneStep_eval,
        List.length_cons]
      by_cases below : rest.length < count
      · rw [ite_eq_left below, Nat.min_eq_right (Nat.succ_le_of_lt below),
          Nat.min_eq_right (Nat.le_of_lt below), List.range'_succ, Nat.sub_sub,
          show count - (rest.length + 1) + 1 = count - rest.length by omega]
      · have above := Nat.le_of_not_lt below
        rw [ite_eq_right below, Nat.min_eq_left (Nat.le_succ_of_le above), Nat.min_eq_left above]

/-- The table-listing pass after `m` items: the last `min K m` tables of
`0, …, K - 1`, and the count `m`. -/
theorem laneFold_eval (denominator : base.Refined .all) (count : Nat) (seating : List Nat)
    (θ d : base.Refined .all) :
    laneFold.eval base rfl
        (denominator, count, Surface.Derived.ListLaw.denoteEncode base .nat seating, θ, d, ()) =
      (Surface.Derived.ListLaw.denoteEncode base .nat
          (List.range' (count - min count seating.length) (min count seating.length)),
        seating.length) := by
  simp only [laneFold]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl,
    ← laneFold_items denominator count (Surface.Derived.ListLaw.denoteEncode base .nat seating) θ d
      seating]
  simp only [phrase_eval, Ty.share, Var.get, Val.listNil, Phrase.listNil,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.denoteDecode_encode]
  rfl

theorem lanes_eval (denominator : base.Refined .all) (seating : List Nat) (θ d : base.Refined .all)
    (fits : tables seating ≤ seating.length) :
    lanes.eval base rfl
        (denominator, tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating, θ, d,
          ()) = Surface.Derived.ListLaw.denoteEncode base .nat (List.range (tables seating)) := by
  simp only [lanes, phrase_eval]
  show (laneFold.eval base rfl
      (denominator, tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating, θ, d,
        ())).1 = _
  rw [laneFold_eval, Nat.min_eq_left fits, Nat.sub_self, List.range_eq_range']

private theorem countFold (label : Nat) (step : Nat → base.Refined .all → base.Refined .all)
    (initial : base.Refined .all)
    (stepVal : ∀ item value,
      (step item value).val = if item = label then base.add value.val (base.rat 1) else value.val)
    (initialVal : initial.val = base.rat 0) :
    ∀ seating : List Nat, (seating.foldr step initial).val = base.rat (seating.count label : Rat)
  | [] => initialVal
  | item :: rest => by
      rw [List.foldr_cons, stepVal, List.count_cons]
      by_cases same : item = label
      · subst same
        rw [ite_eq_left rfl, countFold item step initial stepVal initialVal rest,
          ite_eq_left (beq_self_eq_true item)]
        show Dedekind.add _ _ = Dedekind.selection.ofRat _
        rw [show ((rest.count item + 1 : Nat) : Rat) = (rest.count item : Rat) + 1 by
            push_cast; rfl]
        exact (Dedekind.ofRat_add _ _).symm
      · rw [ite_eq_right same, countFold label step initial stepVal initialVal rest,
          ite_eq_right (by simpa using same)]
        rfl

theorem tableItems_eval (built : (Ty.list (.real .nonneg)).denote base) (table : Nat)
    (denominator : base.Refined .all) (count : Nat) (seating : List Nat) (θ d : base.Refined .all) :
    (tableItems.eval base rfl
        (built, table, denominator, count, Surface.Derived.ListLaw.denoteEncode base .nat seating,
          θ, d, ())).val = base.rat (seating.count table : Rat) := by
  simp only [tableItems]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, BinaryOp.eval, Surface.Derived.ListLaw.denoteDecode_encode]
  refine countFold table _ _ (fun item value => ?_) rfl seating
  split
  next equal =>
    rw [ite_eq_left (Nat.eq_of_beq_eq_true equal)]
    rfl
  next differs =>
    rw [ite_eq_right (Nat.ne_of_beq_eq_false differs)]

private theorem classifyNonzero_zero : base.classify .nonzero Dedekind.zero = .inl () :=
  classify_of_not_holds (holds := Domain.Holds .nonzero) fun away => away rfl

private theorem classifyNonzero_away {value : Dedekind.selection.Carrier}
    (away : value ≠ Dedekind.zero) : base.classify .nonzero value = .inr ⟨value, away⟩ :=
  classify_of_holds (holds := Domain.Holds .nonzero) away

theorem occupiedWeight_eval (built : (Ty.list (.real .nonneg)).denote base) (table : Nat)
    (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    occupiedWeight.eval base rfl
        (built, table,
          Carrier.Stock.Real.realLift (θ + (seating.length : Dedekind.selection.Carrier)),
          tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating,
          Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()) =
      NNReal.ofReal (((seating.count table : Dedekind.selection.Carrier) - d) /
        (θ + (seating.length : Dedekind.selection.Carrier))) := by
  simp only [occupiedWeight, phrase_eval, Var.get, UnaryOp.eval, Carrier.Stock.Real.realLift]
  by_cases vanishes : θ + (seating.length : Dedekind.selection.Carrier) = Dedekind.zero
  · rw [vanishes, classifyNonzero_zero]
    exact congrArg NNReal.ofReal (Dedekind.ofRat_zero.trans (Dedekind.div_zero _).symm)
  · rw [classifyNonzero_away vanishes]
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken, tableItems_eval]
    rfl

theorem newWeight_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    newWeight.eval base rfl
        (Carrier.Stock.Real.realLift (θ + (seating.length : Dedekind.selection.Carrier)),
          tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating,
          Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()) =
      NNReal.ofReal (seatFactor θ d seating (tables seating)) := by
  simp only [newWeight, phrase_eval, Var.get, BinaryOp.eval, Carrier.Stock.Real.realLift]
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
    · simp only [UnaryOp.eval]
      by_cases vanishes : θ + (seating.length : Dedekind.selection.Carrier) = Dedekind.zero
      · rw [vanishes, classifyNonzero_zero]
        exact congrArg NNReal.ofReal (Dedekind.ofRat_zero.trans (Dedekind.div_zero _).symm)
      · rw [classifyNonzero_away vanishes]
        rfl

private theorem weights_fold (seating : List Nat) (θ d : Dedekind.selection.Carrier) :
    ∀ listed : List Nat,
      Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
          (listed.foldr
            (Phrase.eval base (occupiedWeight.listCons (Val.var Var.head)).lam.lam rfl
              (Carrier.Stock.Real.realLift (θ + (seating.length : Dedekind.selection.Carrier)),
                tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating,
                Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()))
            (Phrase.eval base (newWeight.listCons Val.listNil) rfl
              (Carrier.Stock.Real.realLift (θ + (seating.length : Dedekind.selection.Carrier)),
                tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating,
                Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()))) =
        listed.map (fun table =>
            NNReal.ofReal (((seating.count table : Dedekind.selection.Carrier) - d) /
              (θ + (seating.length : Dedekind.selection.Carrier)))) ++
          [NNReal.ofReal (seatFactor θ d seating (tables seating))]
  | [] => by
      rw [List.foldr_nil]
      rw [Surface.Derived.ListLaw.eval_consValue (head := newWeight)
          (tail := Surface.Derived.List.nilValue) base rfl,
        Surface.Derived.ListLaw.denoteDecode_encode, newWeight_eval,
        Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.denoteDecode_encode]
      rfl
  | table :: rest => by
      have previous := weights_fold seating θ d rest
      simp only [List.foldr_cons, phrase_eval, Ty.share, Val.listCons, Phrase.listCons, Val.listNil,
        Phrase.listNil, Surface.Derived.ListLaw.eval_consValue,
        Surface.Derived.ListLaw.denoteDecode_encode, occupiedWeight_eval, Var.get] at previous ⊢
      rw [previous]
      rfl

/-- The weights at a seating with at least as many items as tables: the seat
factor at each open table, then at the next. -/
@[trust_claim] theorem seatWeights_eval (seating : List Nat) (θ d : Dedekind.selection.Carrier)
    (fits : tables seating ≤ seating.length) :
    Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
        (seatWeights.eval base seatWeights_pure
          (Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
            Carrier.Stock.Real.realLift d, ())) =
      (List.range (tables seating + 1)).map fun table =>
        NNReal.ofReal (seatFactor θ d seating table) := by
  have total : denominator.eval base rfl
        (tables seating, Surface.Derived.ListLaw.denoteEncode base .nat seating,
          Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()) =
      Carrier.Stock.Real.realLift (θ + (seating.length : Dedekind.selection.Carrier)) :=
    Subtype.ext (denominator_eval (tables seating) seating θ d)
  simp only [seatWeights, phrase_eval]
  show Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
      (weights.eval base rfl
        (denominator.eval base rfl
            (tableCount.eval base rfl
                (Surface.Derived.ListLaw.denoteEncode base .nat seating,
                  Carrier.Stock.Real.realLift θ, Carrier.Stock.Real.realLift d, ()),
              Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
              Carrier.Stock.Real.realLift d, ()),
          tableCount.eval base rfl
            (Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
              Carrier.Stock.Real.realLift d, ()),
          Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
          Carrier.Stock.Real.realLift d, ())) = _
  rw [tableCount_eval, total]
  simp only [weights]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl, lanes_eval _ _ _ _ fits,
    Surface.Derived.ListLaw.denoteDecode_encode, weights_fold, List.range_succ, List.map_append,
    List.map_singleton]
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
    Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
        (seatWeights.eval base seatWeights_pure
          (Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
            Carrier.Stock.Real.realLift d, ())) =
      (List.range (tables seating + 1)).map fun table =>
        NNReal.ofReal (seatFactor θ d seating table) :=
  seatWeights_eval seating θ d valid.tables_le_length

/-- The weights have one entry per open table and one for the next. -/
@[trust_claim] theorem seatWeights_length {seating : List Nat} (valid : Valid seating)
    (θ d : Dedekind.selection.Carrier) :
    (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
        (seatWeights.eval base seatWeights_pure
          (Surface.Derived.ListLaw.denoteEncode base .nat seating, Carrier.Stock.Real.realLift θ,
            Carrier.Stock.Real.realLift d, ()))).length = tables seating + 1 := by
  rw [seatWeights_valid valid, List.length_map, List.length_range]

/-! ### The seat draw -/

section Choose

variable {context : Ctx}

/-- The seating, the strength and the discount beneath the two binders that
hold the strength and the discount. -/
def parameterScope : Renaming Seating ((.real .all) :: (.real .all) :: .list .nat :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail .head => .head
  | _, .tail (.tail .head) => .tail .head

/-- The weights at the seating at the head, the strength `θ` and the discount
`d`. -/
def seatParameters (θ d : Val context (.real .all)) :
    Val (.list .nat :: context) (.list (.real .nonneg)) :=
  ch% seating ⊢
    let discount := d.rename (Renaming.weaken (.list .nat))
    let strength := (θ.rename (Renaming.weaken (.list .nat))).rename (Renaming.weaken (.real .all))
    seatWeights.rename parameterScope

theorem seatParameters_pure {θ d : Val context (.real .all)} (θpure : Pure θ) (dpure : Pure d) :
    Pure (seatParameters θ d) := by
  simp [Syntax.Core.Pure, seatParameters, Phrase.admitted, Phrase.admitted_rename, θpure, dpure,
    seatWeights_pure]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The weights read the seating, then the strength and discount at the
environment. -/
theorem seatParameters_eval {θ d : Val context (.real .all)} (θpure : Pure θ) (dpure : Pure d)
    (seating : List Nat) (environment : Env base context) :
    (seatParameters θ d).eval base (seatParameters_pure θpure dpure)
        (Surface.Derived.ListLaw.denoteEncode base .nat seating, environment) =
      seatWeights.eval base seatWeights_pure
        (Surface.Derived.ListLaw.denoteEncode base .nat seating, θ.eval base θpure environment,
          d.eval base dpure environment, ()) := by
  simp only [seatParameters, phrase_eval, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  rfl

/-- Draw the next item's table from the weights at the seating, `θ` and `d`, as
a choice with no auxiliary value. -/
def choose (θ d : Val context (.real .all)) :
    Code (.list .nat :: context) .sfin (.product .nat .unit) :=
  ch% seating ⊢ lift do
    let label ← categorical (seatParameters θ d)
    return (label, ())

theorem seatCall_safe {θ d : Val context (.real .all)} (θpure : Pure θ) (dpure : Pure d) :
    Meaning.Safe (Categorical.Runtime.Call.call (seatParameters θ d))
      Probability.Measure.Set.univ :=
  Categorical.Runtime.Call.call_safe
    (Meaning.Safe.of_pure (seatParameters_pure θpure dpure) (region := _))

theorem choose_safe {θ d : Val context (.real .all)} (θpure : Pure θ) (dpure : Pure d) :
    Meaning.Safe (choose θ d) Probability.Measure.Set.univ :=
  Meaning.Safe.lift
    (Meaning.Safe.bind (seatCall_safe θpure dpure) (Meaning.Safe.ret (Meaning.Safe.of_pure rfl _)))

end Choose

end RePPL.Distributions.PitmanYor.Runtime

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
