import RePPL.Ch.Semantics.Uniform
import Problib.Analysis.Gaussian.Network.Reverse

/-! # List functions

Closed λCh function values over lists, each with its `eval` equation. A
helper is a `Val` at any context, so a program places it wherever it needs it,
and a caller rewrites with the equation instead of unfolding the code. Every
list is a runtime value, and every function walks it with `listFold`.

- `lengthFn`, `tailOf`, `headOr`, `reverseFn`, `snocFn` are the list shape, and
  `headOf` is `headOr` at the real zero.
- `entryAlongFn before values` reads `values` at `before.length`, so a fold
  over rows can read the column it has reached.
- `dotFn` and `combineFn` are Problib's `dot` and `combine` over the shorter
  list, and `entryAlongFn` is its `entry`.
- `realEq` decides equality of reals by the two strict comparisons
  (`realEqual_iff`).

The real arithmetic is the continuous base's, so every equation is stated at
`base`.
-/

set_option autoImplicit false

namespace RePPL.Functions

open RePPL.Ch RePPL.Ch.Semantics
open Problib Problib.Real
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul sub lt zero)
open Problib.Analysis.Gaussian (entry dot combine)

section Helpers

variable {c : Ctx}

/-- One more than a natural. -/
def next (count : Val c .nat) : Val c .nat := .natAdd count (.nat 1)

theorem next_eval (count : Val c .nat) (pure : Pure (next count)) (countPure : Pure count)
    (env : Env base c) : (next count).eval base pure env = Nat.succ (count.eval base countPure env) :=
  rfl

/-- The list without its head, empty at the empty list. -/
def tailOf {α : Ty} (values : Val c (.list α)) : Val c (.list α) :=
  .valueSumCases (.listView values) .listNil (.projectSecond (.var .head))

/-- The head of a list, the fallback at the empty list. -/
def headOrFn {α : Ty} : Val c (.arrow α (.arrow (.list α) α)) :=
  .lam (.lam (.valueSumCases (.listView (.var .head)) (.var (.tail (.tail .head)))
    (.projectFirst (.var .head))))

/-- `values.headD fallback`. -/
def headOr {α : Ty} (fallback : Val c α) (values : Val c (.list α)) : Val c α :=
  .app (.app headOrFn fallback) values

/-- The head of a real list, zero at the empty list. -/
def headOf (values : Val c (.list .real)) : Val c .real :=
  headOr (.real 0) values

/-- Whether two reals are equal: neither is below the other. -/
def realEq (left right : Val c .real) : Val c .bool :=
  .ite (.realLt left right) (.bool false) (.ite (.realLt right left) (.bool false) (.bool true))

/-- The length of a list. -/
def lengthFn {α : Ty} : Val c (.arrow (.list α) .nat) :=
  .lam (.listFold (.lam (.lam (next (.var .head)))) (.nat 0) (.var .head))

/-- `entryAlongFn pre values` is the entry of `values` at `pre.length`. It drops
one entry of `values` per element of `pre` and reads the head. -/
def entryAlongFn {α : Ty} : Val c (.arrow (.list α) (.arrow (.list .real) .real)) :=
  .lam (.lam (headOf (.listFold (.lam (.lam (tailOf (.var .head)))) (.var .head)
    (.var (.tail .head)))))

/-- `Σ bⱼ xⱼ` over the shorter list. -/
def dotFn : Val c (.arrow (.list .real) (.arrow (.list .real) .real)) :=
  .lam (.listFold
    (.lam (.lam (.lam (.valueSumCases (.listView (.var .head)) (.real 0)
      (.realAdd (.realMul (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head)))
        (.app (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))))
    (.lam (.real 0)) (.var .head))

/-- `left + s · right` entrywise over the shorter list. -/
def combineFn : Val c (.arrow .real (.arrow (.list .real) (.arrow (.list .real) (.list .real)))) :=
  .lam (.lam (.listFold
    (.lam (.lam (.lam (.valueSumCases (.listView (.var .head)) .listNil
      (.listCons (.realAdd (.var (.tail (.tail (.tail .head))))
          (.realMul (.var (.tail (.tail (.tail (.tail (.tail .head)))))) (.projectFirst (.var .head))))
        (.app (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))))
    (.lam .listNil) (.var .head)))

/-- `values ++ [last]`. -/
def snocFn : Val c (.arrow (.list .real) (.arrow .real (.list .real))) :=
  .lam (.lam (.listFold (.lam (.lam (.listCons (.var (.tail .head)) (.var .head))))
    (.listCons (.var .head) .listNil) (.var (.tail .head))))

/-- The reversed list. -/
def reverseFn {α : Ty} : Val c (.arrow (.list α) (.list α)) :=
  .lam (.app (.listFold
    (.lam (.lam (.lam (.app (.var (.tail .head)) (.listCons (.var (.tail (.tail .head)))
      (.var .head))))))
    (.lam (.var .head)) (.var .head)) .listNil)

end Helpers

section Evaluation

variable {c : Ctx} (env : Env base c)

theorem next_head_eval (pure : Pure (next (.var .head : Val (.nat :: c) .nat)))
    (input : Env base (.nat :: c)) :
    (next (.var .head : Val (.nat :: c) .nat)).eval base pure input = Nat.succ input.1 :=
  next_eval (.var .head) pure rfl input

theorem foldr_succ {β : Type} : ∀ values : List β, values.foldr (fun _ count => Nat.succ count) 0 = values.length
  | [] => rfl
  | _ :: values => congrArg Nat.succ (foldr_succ values)

theorem lengthFn_eval {α : Ty} (pure : Pure (lengthFn (c := c) (α := α)))
    (values : List (α.denote base)) :
    (lengthFn (c := c) (α := α)).eval base pure env values = values.length := by
  revert pure
  unfold lengthFn
  intro pure
  simp only [Phrase.eval, Var.get, next_head_eval]
  exact foldr_succ values

theorem base_realSub : base.realSub = sub := rfl

theorem realLiteral_zero : base.realLiteral 0 = zero := Construction.Dedekind.ofRat_zero

theorem tailOf_eval {α : Ty} (values : Val c (.list α)) (pure : Pure (tailOf values)) :
    (tailOf values).eval base pure env = (values.eval base (Pure.left pure) env).tail := by
  revert pure
  unfold tailOf
  intro pure
  simp only [Phrase.eval]
  cases values.eval base _ env <;> rfl

theorem headOr_eval {α : Ty} (fallback : Val c α) (values : Val c (.list α))
    (pure : Pure (headOr fallback values)) :
    (headOr fallback values).eval base pure env =
      (values.eval base (Pure.right pure) env).headD
        (fallback.eval base (Pure.right (Pure.left pure)) env) := by
  revert pure
  unfold headOr headOrFn
  intro pure
  simp only [Phrase.eval, Var.get]
  cases values.eval base _ env <;> rfl

theorem headOf_eval (values : Val c (.list .real)) (pure : Pure (headOf values)) :
    (headOf values).eval base pure env = (values.eval base (Pure.right pure) env).headD zero := by
  revert pure
  unfold headOf
  intro pure
  rw [headOr_eval]
  exact congrArg _ realLiteral_zero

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
    (entryAlongFn (c := c) (α := α)).eval base pure env before values = entry values before.length := by
  revert pure
  unfold entryAlongFn
  intro pure
  simp only [Phrase.eval, Var.get, headOf_eval, tailOf_eval]
  exact (congrArg (List.headD · zero) (foldr_tail values before)).trans
    (entry_eq_headD values before.length).symm

theorem dotFn_eval (pure : Pure (dotFn (c := c))) (coefficients values : List Carrier) :
    (dotFn (c := c)).eval base pure env coefficients values = dot coefficients values := by
  revert pure
  unfold dotFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction coefficients generalizing values with
  | nil => exact realLiteral_zero
  | cons coefficient coefficients held =>
      cases values with
      | nil => exact realLiteral_zero
      | cons value values => exact congrArg (add (mul coefficient value)) (held values)

theorem combineFn_eval (pure : Pure (combineFn (c := c))) (scalar : Carrier)
    (left right : List Carrier) :
    (combineFn (c := c)).eval base pure env scalar left right = combine scalar left right := by
  revert pure
  unfold combineFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction left generalizing right with
  | nil => rfl
  | cons first left held =>
      cases right with
      | nil => rfl
      | cons second right => exact congrArg (List.cons _) (held right)

theorem snocFn_eval (pure : Pure (snocFn (c := c))) (values : List Carrier) (last : Carrier) :
    (snocFn (c := c)).eval base pure env values last = values ++ [last] := by
  revert pure
  unfold snocFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction values with
  | nil => rfl
  | cons first values held => exact congrArg (List.cons first) held

theorem foldr_reverse {β : Type} :
    ∀ (values after : List β), values.foldr (fun value rest after => rest (value :: after))
      (fun after => after) after = values.reverse ++ after
  | [], _ => rfl
  | value :: values, after => by
      rw [List.foldr_cons, foldr_reverse values (value :: after), List.reverse_cons,
        List.append_assoc]
      rfl

theorem reverseFn_eval {α : Ty} (pure : Pure (reverseFn (c := c) (α := α)))
    (values : List (α.denote base)) :
    (reverseFn (c := c) (α := α)).eval base pure env values = values.reverse := by
  revert pure
  unfold reverseFn
  intro pure
  simp only [Phrase.eval, Var.get]
  exact (foldr_reverse values []).trans (List.append_nil _)

theorem natBeq_of_eq {left right : Nat} (equal : left = right) : Nat.beq left right = true :=
  Nat.beq_eq ▸ equal

theorem natBeq_of_ne {left right : Nat} (different : left ≠ right) : Nat.beq left right = false := by
  cases same : Nat.beq left right
  · rfl
  · exact absurd (Nat.beq_eq ▸ same) different

/-- Equality of reals as the program decides it. -/
noncomputable def realEqual (left right : Carrier) : Bool :=
  match base.realLt left right with
  | true => false
  | false =>
      match base.realLt right left with
      | true => false
      | false => true

theorem realEq_eval (left right : Val c .real) (pure : Pure (realEq left right)) :
    (realEq left right).eval base pure env =
      realEqual (left.eval base (Pure.left (Pure.left pure)) env)
        (right.eval base (Pure.right (Pure.left pure)) env) := by
  revert pure
  unfold realEq
  intro pure
  simp only [Phrase.eval, BinaryOp.eval]
  unfold realEqual
  generalize base.realLt (left.eval base _ env) (right.eval base _ env) = forward
  generalize base.realLt (right.eval base _ env) (left.eval base _ env) = backward
  cases forward <;> cases backward <;> rfl

theorem realLt_true {left right : Carrier} : base.realLt left right = true ↔ lt left right := by
  change Problib.Measure.boolIndicator (fun value => lt value right) left = true ↔ _
  simp only [Problib.Measure.boolIndicator, decide_eq_true_eq]

theorem realEqual_iff (left right : Carrier) : realEqual left right = true ↔ left = right := by
  unfold realEqual
  cases forward : base.realLt left right with
  | true =>
      have less := realLt_true.mp forward
      refine ⟨fun wrong => Bool.noConfusion wrong, fun equal => ?_⟩
      rw [equal] at less
      exact absurd less (Construction.Dedekind.lt_irrefl _)
  | false =>
      cases backward : base.realLt right left with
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

end Evaluation

end RePPL.Functions
