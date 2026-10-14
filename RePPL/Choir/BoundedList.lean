import RePPL.Choir.Semantics
import Trust.Claim

/-! Finite list records and length transfers for the actual `church` operations.

A record pays for its capacity once. Its active prefix determines its value:
writing a new prefix preserves the previous contents of every inactive slot.
Length transfer reads operands and ignores operation attributes. Attributes
therefore cannot forge the bound of a constructed list.

The direct-operation checker is a building block for module admission. It
refuses folds and calls until their bodies have independently checked transfer
evidence. These lemmas alone do not establish admission for an entire module.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList

open RePPL.Ch

/-- An owned record: one length and a fixed number of element slots. -/
structure Buffer (capacity : Nat) (α : Type) where
  length : Nat
  fits : length ≤ capacity
  slots : Fin capacity → α

namespace Buffer

/-- Only active slots are observable, in source order. -/
def decode {capacity : Nat} {α : Type} (record : Buffer capacity α) : List α :=
  List.ofFn fun i : Fin record.length => record.slots ⟨i.val, Nat.lt_of_lt_of_le i.isLt record.fits⟩

@[simp] theorem length_decode {capacity : Nat} {α : Type} (record : Buffer capacity α) :
    record.decode.length = record.length := List.length_ofFn

/-- Replace an active prefix, leaving inactive destination slots untouched.
The source list is the abstract sequence of loads, not a runtime allocation. -/
def write {capacity : Nat} {α : Type} (values : List α) (fits : values.length ≤ capacity)
    (previous : Fin capacity → α) : Buffer capacity α :=
  ⟨values.length, fits, fun i => if active : i.val < values.length then values[i.val] else previous i⟩

@[trust_claim, simp] theorem decode_write {capacity : Nat} {α : Type} (values : List α)
    (fits : values.length ≤ capacity) (previous : Fin capacity → α) :
    (write values fits previous).decode = values := by
  simp only [decode, write, Fin.isLt, dite_eq_left]
  exact List.ofFn_getElem

/-- The empty record changes only its length. It also exists at capacity zero. -/
def nil {capacity : Nat} {α : Type} (previous : Fin capacity → α) : Buffer capacity α :=
  write [] (Nat.zero_le capacity) previous

@[simp] theorem decode_nil {capacity : Nat} {α : Type} (previous : Fin capacity → α) :
    (nil previous).decode = [] := decode_write _ _ _

/-- A cons loads the active source prefix and writes a distinct destination.
The capacity proof comes from checked transfer, before execution. -/
def cons {capacity : Nat} {α : Type} (head : α) (tail : Buffer capacity α)
    (fits : tail.length + 1 ≤ capacity) (destination : Fin capacity → α) : Buffer capacity α :=
  write (head :: tail.decode) (by simpa using fits) destination

@[trust_claim] theorem cons_correct {capacity : Nat} {α : Type} (head : α)
    (tail : Buffer capacity α) (fits : tail.length + 1 ≤ capacity)
    (destination : Fin capacity → α) :
    (cons head tail fits destination).decode = head :: tail.decode := decode_write _ _ _

/-- Materialize an escaping tail in its destination. A borrowed tail remains
read-only while its source is live; this copy establishes a new owner. -/
def tail {capacity : Nat} {α : Type} (source : Buffer capacity α)
    (destination : Fin capacity → α) : Buffer capacity α :=
  write (source.decode.drop 1)
    (by
      simp only [List.length_drop, length_decode]
      exact Nat.le_trans (Nat.sub_le _ _) source.fits) destination

@[trust_claim] theorem tail_correct {capacity : Nat} {α : Type} (source : Buffer capacity α)
    (destination : Fin capacity → α) :
    (tail source destination).decode = source.decode.drop 1 := decode_write _ _ _

/-- Resampling establishes a new record by copying values, including length. -/
def copy {capacity : Nat} {α : Type} (source : Buffer capacity α)
    (destination : Fin capacity → α) : Buffer capacity α :=
  write source.decode (by simpa using source.fits) destination

@[trust_claim] theorem copy_correct {capacity : Nat} {α : Type} (source : Buffer capacity α)
    (destination : Fin capacity → α) :
    (copy source destination).decode = source.decode := decode_write _ _ _

/-- An inactive slot survives every prefix write. -/
theorem write_inactive {capacity : Nat} {α : Type} (values : List α)
    (fits : values.length ≤ capacity) (previous : Fin capacity → α) (i : Fin capacity)
    (inactive : values.length ≤ i.val) :
    (write values fits previous).slots i = previous i := by
  simp [write, Nat.not_lt.mpr inactive]

end Buffer

/-- Bounds belong to operand levels and types, not user-supplied attributes. -/
def Bounds : Type := Nat → Ty → Option Nat

/-- One invariant relates the abstract environment to successful typed reads.
It imposes no condition on keys, seating validity or probability mass. -/
def Related (store : Store) (bounds : Bounds) : Prop :=
  ∀ (level : Nat) (element : Ty) (values : List (Value element)) (bound : Nat),
    bounds level element = some bound →
    store.read level (.list element) = some values → values.length ≤ bound

/-- A list result's length. Other result types carry no direct list length. -/
def listLength : Entry → Nat
  | ⟨.list _, values⟩ => values.length
  | _ => 0

/-- Infer the direct list transfers from operation syntax. Unknown producers,
including arbitrary folds, are refused. All attributes are ignored. -/
def infer (bounds : Bounds) : Op → Option Nat
  | .mk .listNil [] (.list _) _ [] => some 0
  | .mk .listCons [_, tail] (.list element) _ [] => (bounds tail element).map (· + 1)
  | .mk .select [_, left, right] (.list element) _ [] => do
      let first ← bounds left element
      let second ← bounds right element
      pure (max first second)
  | .mk .ret [child] (.list element) _ [] => bounds child element
  | _ => none

/-- Capacity is a policy. Successful admission still needs an inferred bound. -/
def admit (capacity : Nat) (bounds : Bounds) (op : Op) : Bool :=
  match infer bounds op with
  | none => false
  | some bound => bound ≤ capacity

/-- The nil transfer follows the dialect evaluator, without an assumed bound. -/
@[trust_claim] theorem nil_sound (store : Store) (next : Nat) (element : Ty)
    (attributes : List (String × Attr)) :
    evalOp store next (.mk .listNil [] (.list element) attributes []) =
      some ⟨.list element, []⟩ := by
  simp only [evalOp]

/-- The cons transfer uses the related operand environment. -/
@[trust_claim] theorem cons_sound (store : Store) (bounds : Bounds) (related : Related store bounds)
    (next head tail bound : Nat) (element : Ty) (attributes : List (String × Attr))
    (inferred : bounds tail element = some bound) (answer : Entry)
    (executed : evalOp store next (.mk .listCons [head, tail] (.list element) attributes []) =
      some answer) : listLength answer ≤ bound + 1 := by
  simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at executed
  obtain ⟨first, _, rest, read, rfl⟩ := executed
  exact Nat.succ_le_succ (related tail element rest bound inferred read)

/-- A join must bound either possible branch, regardless of its guard. -/
@[trust_claim] theorem select_sound (store : Store) (bounds : Bounds) (related : Related store bounds)
    (next condition left right first second : Nat) (element : Ty)
    (attributes : List (String × Attr))
    (leftBound : bounds left element = some first) (rightBound : bounds right element = some second)
    (answer : Entry)
    (executed : evalOp store next (.mk .select [condition, left, right] (.list element) attributes []) =
      some answer) : listLength answer ≤ max first second := by
  simp only [evalOp, Option.bind_eq_some_iff] at executed
  obtain ⟨flag, _, executed⟩ := executed
  cases flag <;> simp only [Option.map_eq_some_iff] at executed
  · obtain ⟨values, read, rfl⟩ := executed
    exact Nat.le_trans (related right element values second rightBound read) (Nat.le_max_right _ _)
  · obtain ⟨values, read, rfl⟩ := executed
    exact Nat.le_trans (related left element values first leftBound read) (Nat.le_max_left _ _)

/-- Returning an existing list preserves its bound. -/
@[trust_claim] theorem ret_sound (store : Store) (bounds : Bounds) (related : Related store bounds)
    (next child bound : Nat) (element : Ty) (attributes : List (String × Attr))
    (inferred : bounds child element = some bound) (answer : Entry)
    (executed : evalOp store next (.mk .ret [child] (.list element) attributes []) = some answer) :
    listLength answer ≤ bound := by
  simp only [evalOp, Option.map_eq_some_iff] at executed
  obtain ⟨values, read, rfl⟩ := executed
  exact related child element values bound inferred read

/-- The nonempty view branch shortens its tail by one. This equation is the
actual evaluator's view operation, including source order. -/
@[trust_claim] theorem view_nonempty (store : Store) (next child bound : Nat) (element : Ty)
    (attributes : List (String × Attr)) (head : Value element) (tail : List (Value element))
    (read : store.read child (.list element) = some (head :: tail))
    (fits : (head :: tail).length ≤ bound) :
    evalOp store next (.mk .listView [child] (.sum .unit (.product element (.list element)))
      attributes []) = some ⟨.sum .unit (.product element (.list element)), .inr (head, tail)⟩ ∧
      tail.length ≤ bound - 1 := by
  constructor
  · simp [evalOp, read]
  · simp only [List.length_cons] at fits
    omega

/-- Canonical constructor folds preserve foldr order, including a nonempty
initial tail. The syntax checker must establish exactly this accumulator use. -/
@[trust_claim] theorem constructor_fold {α : Type} (values initial : List α) :
    values.foldr List.cons initial = values ++ initial := List.foldr_cons_eq_append'

/-- A constructor fold's intermediate suffixes all fit the same computed bound. -/
@[trust_claim] theorem constructor_suffix_bound {α : Type} (values initial : List α) (visited : Nat) :
    ((values.drop visited).foldr List.cons initial).length ≤ values.length + initial.length := by
  rw [constructor_fold, List.length_append, List.length_drop]
  omega

/-- The fixed chain transfers zero to t and then at most t+1. This arithmetic
is reusable after the lowering's hit/miss and append transfers are checked. -/
theorem step_bound (t horizon previous : Nat) (before : previous ≤ t) (step : t < horizon) :
    max previous (previous + 1) ≤ horizon := by omega

/-- The pinned z/cache schema reserves two length words, one nat word per z
entry and two words per keyed cache entry. Compiler scratch is separate. -/
def particleBytes (capacity : Nat) : Nat := 8 * (1 + capacity) + 8 * (1 + 2 * capacity)

@[trust_claim] theorem particle_bytes (capacity : Nat) : particleBytes capacity = 16 + 24 * capacity := by
  simp [particleBytes]
  omega

end RePPL.Choir.BoundedList
