module
public import RePPL.Distributions.Functions.List.Reverse
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation
public import Probability.Analysis.Gaussian.Network.Reverse
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # List functions

Closed λCh function values over lists, each with its `eval` equation. A
helper is a `Val` at any context, so a program places it wherever it needs it,
and a caller rewrites with the equation instead of unfolding the code. Every
list is a runtime value, and every function walks it with `listFold`.

- `lengthFn`, `tailOf`, `headOr`, `reverseFn`, `snocFn` are the list shape, and
  `headOf` is `headOr` at the real zero.
- `entryAlongFn before values` reads `values` at `before.length`, so a fold
  over rows can read the column it has reached.
- `appendFn` is `++`. `takeAlongFn budget values` and `dropAlongFn budget values`
  keep and drop one entry of `values` per entry of `budget`, and
  `zipAlongFn rows values` pairs each row with the value at its position.
- `dotFn` and `combineFn` are Probability's `dot` and `combine` over the shorter
  list, and `entryAlongFn` is its `entry`.
- `realEq` decides equality of reals by the two strict comparisons
  (`realEqual_iff`).

A list value is declared data, so each equation reads its lists through
`denoteEncode`. A list of reals is `realList`, the encoding of Probability's
carrier list lifted entrywise by `Stock.realLift`.

The real arithmetic is the continuous base's, so every equation is stated at
`base`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)
open Carrier.Stock.Real (realLift)
open Probability Probability.Real
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub lt zero)
open Probability.Analysis.Gaussian (entry dot combine)

section Helpers

variable {c : Ctx}

/-- One more than a natural. -/
def next (count : Val c .nat) : Val c .nat := ch% count + 1

theorem next_eval (count : Val c .nat) (pure : Pure (next count)) (countPure : Pure count)
    (env : Env base c) :
    (next count).eval base pure env = Nat.succ (count.eval base countPure env) := by
  simp only [next, phrase_eval] <;> rfl

/-- The list without its head, empty at the empty list. -/
def tailOf {α : Ty} (values : Val c (.list α)) : Val c (.list α) :=
  ch% match listView values with
  | inl empty => []
  | inr pair => pair.2

/-- The head of a list, the fallback at the empty list. -/
def headOrFn {α : Ty} : Val c (.arrow α (.arrow (.list α) α)) :=
  ch% fun fallback values =>
    match listView values with
    | inl empty => fallback
    | inr pair => pair.1

/-- `values.headD fallback`. -/
def headOr {α : Ty} (fallback : Val c α) (values : Val c (.list α)) : Val c α :=
  ch% headOrFn fallback values

/-- The head of a real list, zero at the empty list. -/
def headOf (values : Val c (.list (.real .all))) : Val c (.real .all) := headOr (ch% 0) values

/-- Whether two reals are equal: neither is below the other. -/
def realEq (left right : Val c (.real .all)) : Val c .bool :=
  ch% if left < right then false else if right < left then false else true

/-- The length of a list. -/
def lengthFn {α : Ty} : Val c (.arrow (.list α) .nat) :=
  ch% fun values => foldr (fun element count => count + 1) 0 values

/-- `entryAlongFn pre values` is the entry of `values` at `pre.length`. It drops
one entry of `values` per element of `pre` and reads the head. -/
def entryAlongFn {α : Ty} : Val c (.arrow (.list α) (.arrow (.list (.real .all)) (.real .all))) :=
  let dropTail : Val (.list (.real .all) :: α :: .list (.real .all) :: .list α :: c)
      (.list (.real .all)) := tailOf (ch% rest ⊢ rest)
  let dropped : Val (.list (.real .all) :: .list α :: c) (.list (.real .all)) :=
    ch% before, values ⊢ foldr (fun element rest => dropTail) values before
  let entry := headOf dropped
  ch% fun before values => entry

/-- `front ++ back`. -/
ch def appendFn over c {α : Ty} ⊢ List α → List α → List α :=
  fun front back => foldr (fun value rest => value :: rest) back front

/-- `fill`, once per entry of the budget. -/
ch def fillAlongFn over c {α β : Ty} ⊢ α → List β → List α :=
  fun fill budget => foldr (fun spent rest => fill :: rest) [] budget

/-- `values.take budget.length`: one entry kept per entry of the budget. -/
ch def takeAlongFn over c {α β : Ty} ⊢ List β → List α → List α :=
  fun budget values =>
    (foldr
      (fun value rest left =>
        match listView left with
        | inl _ => []
        | inr spent => value :: rest spent.2)
      (fun left => [])
      values : List β → List α) budget

/-- `values.drop budget.length`: one entry dropped per entry of the budget. -/
ch def dropAlongFn over c {α β : Ty} ⊢ List β → List α → List α :=
  fun budget values =>
    foldr
      (fun spent remaining => tailOf remaining)
      values
      budget

/-- `rows.zip values`: each row paired with the value at its position, stopping
at the shorter list. -/
ch def zipAlongFn over c {α β : Ty} ⊢ List β → List α → List (β × α) :=
  fun rows values =>
    (foldr
      (fun row rest left =>
        match listView left with
        | inl _ => []
        | inr cell => (row, cell.1) :: rest cell.2)
      (fun left => [])
      rows : List α → List (β × α)) values

ch def takeAtFn over c {α : Ty} ⊢ ℕ → List α → List α :=
  fun count values =>
    (foldr
      (fun value rest position =>
        if position < count then value :: rest (position + 1) else rest (position + 1))
      (fun position => [])
      values : ℕ → List α) 0

ch def dropAtFn over c {α : Ty} ⊢ ℕ → List α → List α :=
  fun count values =>
    (foldr
      (fun value rest position =>
        if count < position + 1 then value :: rest (position + 1) else rest (position + 1))
      (fun position => [])
      values : ℕ → List α) 0

ch def indicesFn over c {α : Ty} ⊢ List α → List ℕ :=
  fun values =>
    (foldr
      (fun value rest position => position :: rest (position + 1))
      (fun position => [])
      values : ℕ → List ℕ) 0

/-- `Σ bⱼ xⱼ` over the shorter list. -/
def dotFn : Val c (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.real .all))) :=
  ch% fun coefficients =>
    foldr (fun coefficient rest values =>
      match listView values with
      | inl empty => 0
      | inr pair => coefficient * pair.1 + rest pair.2)
      (fun values => 0) coefficients

/-- `left + s · right` entrywise over the shorter list. -/
def combineFn :
    Val c
      (.arrow (.real .all)
        (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all))))) :=
  ch% fun scalar left =>
    foldr (fun first rest right =>
      match listView right with
      | inl empty => []
      | inr pair => (first + scalar * pair.1) :: rest pair.2)
      (fun right => []) left

/-- `values ++ [last]`. -/
def snocFn : Val c (.arrow (.list (.real .all)) (.arrow (.real .all) (.list (.real .all)))) :=
  ch% fun values last => foldr (fun value rest => value :: rest) [last] values

end Helpers

/-- A carrier list as a real-list value: each entry lifted onto the real line's
refined carrier, then encoded as declared list data. -/
noncomputable def realList (values : List Carrier) : (Ty.list (.real .all)).denote base :=
  denoteEncode base (.real .all) (values.map realLift)

section Evaluation

variable {c : Ctx} (env : Env base c)

theorem next_head_eval (pure : Pure (next (.var .head : Val (.nat :: c) .nat)))
    (input : Env base (.nat :: c)) :
    (next (.var .head : Val (.nat :: c) .nat)).eval base pure input = Nat.succ input.1 := by
  rw [next_eval (.var .head) pure rfl input]
  simp only [phrase_eval, Var.get]

theorem foldr_succ {β : Type} :
    ∀ values : List β, values.foldr (fun _ count => Nat.succ count) 0 = values.length
  | [] => rfl
  | _ :: values => congrArg Nat.succ (foldr_succ values)

theorem lengthFn_eval {α : Ty} (pure : Pure (lengthFn (c := c) (α := α)))
    (values : List (α.denote base)) :
    (lengthFn (c := c) (α := α)).eval base pure env (denoteEncode base α values) =
      values.length := by
  revert pure
  unfold lengthFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode]
  exact foldr_succ values

theorem base_sub : base.sub = sub := rfl

theorem rat_zero : base.rat 0 = zero := Construction.Dedekind.ofRat_zero

theorem decode_realList (values : List Carrier) :
    denoteDecode base (.real .all) (realList values) = values.map realLift :=
  denoteDecode_encode base (.real .all) _

theorem tailOf_eval {α : Ty} (values : Val c (.list α)) (pure : Pure (tailOf values)) :
    (tailOf values).eval base pure env =
      denoteEncode base α
        (denoteDecode base α (values.eval base (Pure.right (Pure.left pure)) env)).tail := by
  revert pure
  unfold tailOf
  intro pure
  simp only [phrase_eval, Surface.Derived.ListLaw.eval_viewValue]
  cases denoteDecode base α (values.eval base _ env) with
  | nil => simp only [List.tail_nil, Surface.Derived.ListLaw.eval_nilValue]
  | cons head tail => simp only [phrase_eval, Var.get, List.tail_cons]

theorem headOr_eval {α : Ty} (fallback : Val c α) (values : Val c (.list α))
    (pure : Pure (headOr fallback values)) :
    (headOr fallback values).eval base pure env =
      (denoteDecode base α (values.eval base (Pure.right pure) env)).headD
        (fallback.eval base (Pure.right (Pure.left pure)) env) := by
  revert pure
  unfold headOr headOrFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_viewValue]
  cases denoteDecode base α (values.eval base _ env) <;> rfl

theorem headOf_eval (values : Val c (.list (.real .all))) (pure : Pure (headOf values)) :
    ((headOf values).eval base pure env).val =
      ((denoteDecode base (.real .all) (values.eval base (Pure.right pure) env)).map
          Subtype.val).headD
        zero := by
  revert pure
  unfold headOf
  intro pure
  rw [headOr_eval]
  simp only [phrase_eval, LiteralForm.denote]
  cases denoteDecode base (.real .all) (values.eval base _ env) with
  | nil => exact rat_zero
  | cons head tail => rfl

theorem foldr_tail {β γ : Type} (values : List γ) :
    ∀ before : List β, before.foldr (fun _ rest => rest.tail) values = values.drop before.length
  | [] => rfl
  | _ :: before => by
      rw [List.foldr_cons, foldr_tail values before, List.length_cons, ← List.drop_one,
        List.drop_drop, Nat.add_comm]

theorem entry_eq_headD (values : List Carrier) (index : Nat) :
    entry values index = (values.drop index).headD zero := by
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

theorem entryAlongFn_eval {α : Ty} (pure : Pure (entryAlongFn (c := c) (α := α)))
    (before : List (α.denote base)) (values : List Carrier) :
    ((entryAlongFn (c := c) (α := α)).eval base pure env (denoteEncode base α before)
        (realList values)).val = entry values before.length := by
  revert pure
  unfold entryAlongFn
  intro pure
  simp only [phrase_eval, Ty.share]
  rw [headOf_eval]
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode, tailOf_eval]
  have dropped : ∀ (rows : List (α.denote base)) (list : List ((Ty.real .all).denote base)),
      denoteDecode base (.real .all)
          (rows.foldr
            (fun _ rest =>
              denoteEncode base (.real .all) (denoteDecode base (.real .all) rest).tail)
            (denoteEncode base (.real .all) list)) = list.drop rows.length := by
    intro rows list
    induction rows with
    | nil => exact denoteDecode_encode base _ _
    | cons row rows held =>
        rw [List.foldr_cons, denoteDecode_encode, held, List.length_cons, ← List.drop_one,
          List.drop_drop, Nat.add_comm]
  rw [show realList values = denoteEncode base (.real .all) (values.map realLift) from rfl, dropped,
    ← List.map_drop, List.map_map]
  rw [show (Subtype.val ∘ realLift : Carrier → Carrier) = id from rfl, List.map_id]
  exact (entry_eq_headD values before.length).symm

theorem appendFn_eval {α : Ty} (pure : Pure (appendFn (c := c) (α := α)))
    (front back : (Ty.list α).denote base) :
    denoteDecode base α ((appendFn (c := c) (α := α)).eval base pure env front back) =
      denoteDecode base α front ++ denoteDecode base α back := by
  revert pure
  unfold appendFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue]
  induction denoteDecode base α front with
  | nil => rfl
  | cons first front held =>
      rw [List.foldr_cons, denoteDecode_encode, held]
      rfl

theorem fillAlongFn_eval {α β : Ty} (pure : Pure (fillAlongFn (c := c) (α := α) (β := β)))
    (fill : α.denote base) (budget : (Ty.list β).denote base) :
    denoteDecode base α ((fillAlongFn (c := c) (α := α) (β := β)).eval base pure env fill budget) =
      List.replicate (denoteDecode base β budget).length fill := by
  revert pure
  unfold fillAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base β budget with
  | nil => exact denoteDecode_encode base _ _
  | cons first budget held =>
      rw [List.foldr_cons, denoteDecode_encode, held]
      rfl

theorem takeAlongFn_eval {α β : Ty} (pure : Pure (takeAlongFn (c := c) (α := α) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base α
        ((takeAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values) =
      (denoteDecode base α values).take (denoteDecode base β budget).length := by
  revert pure
  unfold takeAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  generalize denoteDecode base α values = list
  revert budget
  induction list with
  | nil =>
      intro budget
      cases denoteDecode base β budget <;>
        simp only [List.foldr_nil, denoteDecode_encode, List.take_nil]
  | cons value list held =>
      intro budget
      cases spent : denoteDecode base β budget with
      | nil =>
          simp only [List.foldr_cons, spent, denoteDecode_encode, List.length_nil, List.take_zero]
      | cons first budget' =>
          simp only [List.foldr_cons, spent, denoteDecode_encode, List.length_cons,
            List.take_succ_cons]
          have next := held (denoteEncode base β budget')
          rw [denoteDecode_encode] at next
          rw [next]

theorem dropAlongFn_eval {α β : Ty} (pure : Pure (dropAlongFn (c := c) (α := α) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base α
        ((dropAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values) =
      (denoteDecode base α values).drop (denoteDecode base β budget).length := by
  revert pure
  unfold dropAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, tailOf_eval]
  induction denoteDecode base β budget with
  | nil => rfl
  | cons spent budget held =>
      rw [List.foldr_cons, denoteDecode_encode, held, List.length_cons, ← List.drop_one,
        List.drop_drop, Nat.add_comm]

theorem zipAlongFn_eval {α β : Ty} (pure : Pure (zipAlongFn (c := c) (α := α) (β := β)))
    (rows : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base (.product β α)
        ((zipAlongFn (c := c) (α := α) (β := β)).eval base pure env rows values) =
      (denoteDecode base β rows).zip (denoteDecode base α values) := by
  revert pure
  unfold zipAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  generalize denoteDecode base β rows = list
  revert values
  induction list with
  | nil =>
      intro values
      cases denoteDecode base α values <;>
        simp only [List.foldr_nil, denoteDecode_encode, List.zip_nil_left]
  | cons row list held =>
      intro values
      cases cell : denoteDecode base α values with
      | nil =>
          simp only [List.foldr_cons, cell, denoteDecode_encode, List.zip_nil_right]
      | cons first values' =>
          simp only [List.foldr_cons, cell, denoteDecode_encode, List.zip_cons_cons]
          have next := held (denoteEncode base α values')
          rw [denoteDecode_encode] at next
          rw [next]

theorem encode_realLift (values : List Carrier) :
    denoteEncode base (.real .all) (values.map realLift) = realList values :=
  rfl

theorem dotFn_eval (pure : Pure (dotFn (c := c))) (coefficients values : List Carrier) :
    ((dotFn (c := c)).eval base pure env (realList coefficients) (realList values)).val =
      dot coefficients values := by
  revert pure
  unfold dotFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realList,
    Surface.Derived.ListLaw.eval_viewValue, BinaryOp.eval]
  induction coefficients generalizing values with
  | nil => exact rat_zero
  | cons coefficient coefficients held =>
      cases values with
      | nil =>
          simp only [List.map_cons, List.foldr_cons, decode_realList, List.map_nil]
          exact rat_zero
      | cons value values =>
          simp only [List.map_cons, List.foldr_cons, decode_realList, encode_realLift]
          exact congrArg (add (mul coefficient value)) (held values)

theorem combineFn_eval (pure : Pure (combineFn (c := c))) (scalar : Carrier)
    (left right : List Carrier) :
    (combineFn (c := c)).eval base pure env (realLift scalar) (realList left) (realList right) =
      realList (combine scalar left right) := by
  revert pure
  unfold combineFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realList,
    Surface.Derived.ListLaw.eval_viewValue, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, BinaryOp.eval]
  induction left generalizing right with
  | nil => rfl
  | cons first left held =>
      cases right with
      | nil =>
          simp only [List.map_cons, List.foldr_cons, decode_realList, List.map_nil]
          rfl
      | cons second right =>
          simp only [List.map_cons, List.foldr_cons, decode_realList, encode_realLift, held right]
          rfl

theorem snocFn_eval (pure : Pure (snocFn (c := c))) (values : List Carrier) (last : Carrier) :
    (snocFn (c := c)).eval base pure env (realList values) (realLift last) =
      realList (values ++ [last]) := by
  revert pure
  unfold snocFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realList,
    Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.eval_nilValue,
    denoteDecode_encode]
  induction values with
  | nil => rfl
  | cons first values held =>
      simp only [List.map_cons, List.foldr_cons]
      rw [held, decode_realList]
      rfl

theorem foldr_reverse {β : Type} :
    ∀ (values after : List β),
      values.foldr (fun value rest after => rest (value :: after)) (fun after => after) after =
        values.reverse ++ after
  | [], _ => rfl
  | value :: values, after => by
      rw [List.foldr_cons, foldr_reverse values (value :: after), List.reverse_cons,
        List.append_assoc]
      rfl

theorem natBeq_of_eq {left right : Nat} (equal : left = right) : Nat.beq left right = true :=
  Nat.beq_eq ▸ equal

theorem natBeq_of_ne {left right : Nat} (different : left ≠ right) :
    Nat.beq left right = false := by
  cases same : Nat.beq left right
  · rfl
  · exact absurd (Nat.beq_eq ▸ same) different

/-- Equality of reals as the program decides it. -/
noncomputable def realEqual (left right : Carrier) : Bool :=
  match base.lt left right with
  | true => false
  | false =>
      match base.lt right left with
      | true => false
      | false => true

theorem realEq_eval (left right : Val c (.real .all)) (pure : Pure (realEq left right)) :
    (realEq left right).eval base pure env =
      realEqual (left.eval base (Pure.left (Pure.left pure)) env).val
        (right.eval base (Pure.right (Pure.left pure)) env).val := by
  revert pure
  unfold realEq
  intro pure
  simp only [phrase_eval, BinaryOp.eval]
  unfold realEqual
  generalize base.lt (left.eval base _ env).val (right.eval base _ env).val = forward
  generalize base.lt (right.eval base _ env).val (left.eval base _ env).val = backward
  cases forward <;> cases backward <;> rfl

theorem realLt_true {left right : Carrier} : base.lt left right = true ↔ lt left right := by
  change Probability.Measure.boolIndicator (fun value => lt value right) left = true ↔ _
  simp only [Probability.Measure.boolIndicator, decide_eq_true_eq]

theorem realEqual_iff (left right : Carrier) : realEqual left right = true ↔ left = right := by
  unfold realEqual
  cases forward : base.lt left right with
  | true =>
      have less := realLt_true.mp forward
      refine ⟨fun wrong => Bool.noConfusion wrong, fun equal => ?_⟩
      rw [equal] at less
      exact absurd less (Construction.Dedekind.lt_irrefl _)
  | false =>
      cases backward : base.lt right left with
      | true =>
          have less := realLt_true.mp backward
          refine ⟨fun wrong => Bool.noConfusion wrong, fun equal => ?_⟩
          rw [equal] at less
          exact absurd less (Construction.Dedekind.lt_irrefl _)
      | false =>
          refine ⟨fun _ => ?_, fun _ => rfl⟩
          rcases Construction.Dedekind.lt_trichotomy left right with less | equal | greater
          · exact absurd (realLt_true.mpr less) (by rw [forward]; exact Bool.false_ne_true)
          · exact equal
          · exact absurd (realLt_true.mpr greater) (by rw [backward]; exact Bool.false_ne_true)

/-- A right fold of continuations is a left fold. -/
theorem foldr_continue {β γ δ : Type} (step : γ → β → γ) (finish : γ → δ) :
    ∀ (rows : List β) (state : γ),
      rows.foldr (fun row rest state => rest (step state row)) finish state =
        finish (rows.foldl step state)
  | [], _ => rfl
  | row :: rows, state => foldr_continue step finish rows (step state row)

/-- A list value of reals, read as Probability's list of reals. -/
noncomputable def reals (values : (Ty.list (.real .all)).denote base) : List Carrier :=
  (denoteDecode base (.real .all) values).map Subtype.val

theorem reals_realList (values : List Carrier) : reals (realList values) = values := by
  unfold reals
  rw [decode_realList, List.map_map,
    show (Subtype.val ∘ realLift : Carrier → Carrier) = id from rfl, List.map_id]

theorem realList_reals (values : (Ty.list (.real .all)).denote base) :
    realList (reals values) = values := by
  unfold reals realList
  rw [List.map_map, show (realLift ∘ Subtype.val : (Ty.real .all).denote base → _) = id from rfl,
    List.map_id]
  exact denoteEncode_decode base (.real .all) values

theorem reals_length (values : (Ty.list (.real .all)).denote base) :
    (reals values).length = (denoteDecode base (.real .all) values).length :=
  List.length_map ..

theorem dotFn_reals {c : Ctx} (env : Env base c) (pure : Pure (dotFn (c := c)))
    (coefficients values : (Ty.list (.real .all)).denote base) :
    ((dotFn (c := c)).eval base pure env coefficients values).val =
      Probability.Analysis.Gaussian.dot (reals coefficients) (reals values) := by
  obtain ⟨first, rfl⟩ : ∃ list, coefficients = realList list :=
    ⟨_, (realList_reals coefficients).symm⟩
  obtain ⟨second, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
  rw [reals_realList, reals_realList]
  exact dotFn_eval env pure first second

theorem snocFn_reals {c : Ctx} (env : Env base c) (pure : Pure (snocFn (c := c)))
    (values : (Ty.list (.real .all)).denote base) (last : (Ty.real .all).denote base) :
    reals ((snocFn (c := c)).eval base pure env values last) =
      reals values ++ ([last.val] : List Carrier) := by
  obtain ⟨list, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
  obtain ⟨point, rfl⟩ : ∃ point, last = realLift point := ⟨last.val, rfl⟩
  rw [snocFn_eval, reals_realList, reals_realList]
  rfl

/-- A list value of coefficient rows, read as Probability's rows. -/
noncomputable def rowsReals (coefficients : (Ty.list (.list (.real .all))).denote base) :
    List (List Carrier) :=
  (denoteDecode base (.list (.real .all)) coefficients).map reals

/-- A list value of positive variances, read as Probability's reals. -/
noncomputable def variances (variance : (Ty.list (.real .positive)).denote base) : List Carrier :=
  (denoteDecode base (.real .positive) variance).map Subtype.val

theorem variances_length (variance : (Ty.list (.real .positive)).denote base) :
    (variances variance).length = (denoteDecode base (.real .positive) variance).length :=
  List.length_map ..

theorem combineFn_reals {c : Ctx} (env : Env base c) (pure : Pure (combineFn (c := c)))
    (scalar : (Ty.real .all).denote base) (left right : (Ty.list (.real .all)).denote base) :
    reals ((combineFn (c := c)).eval base pure env scalar left right) =
      combine scalar.val (reals left) (reals right) := by
  obtain ⟨first, rfl⟩ : ∃ list, left = realList list := ⟨_, (realList_reals left).symm⟩
  obtain ⟨second, rfl⟩ : ∃ list, right = realList list := ⟨_, (realList_reals right).symm⟩
  obtain ⟨point, rfl⟩ : ∃ point, scalar = realLift point := ⟨scalar.val, rfl⟩
  rw [combineFn_eval, reals_realList, reals_realList, reals_realList]
  rfl

theorem entryAlongFn_reals {α : Ty} {c : Ctx} (env : Env base c)
    (pure : Pure (entryAlongFn (c := c) (α := α))) (before : (Ty.list α).denote base)
    (values : (Ty.list (.real .all)).denote base) :
    ((entryAlongFn (c := c) (α := α)).eval base pure env before values).val =
      entry (reals values) (denoteDecode base α before).length := by
  obtain ⟨list, rfl⟩ : ∃ list, before = denoteEncode base α list :=
    ⟨_, (denoteEncode_decode base α before).symm⟩
  obtain ⟨second, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
  rw [entryAlongFn_eval, reals_realList, denoteDecode_encode]

/-- Probability's rows as a list value of real lists. -/
noncomputable def realRows (rows : List (List Carrier)) :
    (Ty.list (.list (.real .all))).denote base :=
  denoteEncode base (.list (.real .all)) (rows.map realList)

theorem realRows_rowsReals (rows : (Ty.list (.list (.real .all))).denote base) :
    realRows (rowsReals rows) = rows := by
  unfold rowsReals realRows
  rw [List.map_map, show (realList ∘ reals) = id from funext realList_reals, List.map_id]
  exact denoteEncode_decode base _ rows

theorem decode_realRows (rows : List (List Carrier)) :
    denoteDecode base (.list (.real .all)) (realRows rows) = rows.map realList :=
  denoteDecode_encode base _ _

theorem lengthFn_decode {α : Ty} (pure : Pure (lengthFn (c := c) (α := α)))
    (values : (Ty.list α).denote base) :
    (lengthFn (c := c) (α := α)).eval base pure env values =
      (denoteDecode base α values).length := by
  obtain ⟨list, rfl⟩ : ∃ list, values = denoteEncode base α list :=
    ⟨_, (denoteEncode_decode base α values).symm⟩
  rw [lengthFn_eval, denoteDecode_encode]

end Evaluation

end RePPL.Distributions.Functions.List

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
