module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Surface.Derived.Bool
import RePPL.Ch.Syntax.EvalSimp
public import Probability.Algebra.Sum
meta import Trust.Claim

@[expose] public section

/-! # Finite universes and dense tables

A first-order type whose inhabitants a program can list, bool, a one-axis index,
and products and sums of them, has a finite universe. A function from such a
type to weights is then a value a Church program can hold whole: a *dense
table*, one entry per inhabitant, laid out as nested tensors and pairs that
follow the type. A dense table of nonnegative weights over the outcome type is
the finite measure an enumeration computes at run time.

`Universe τ` is the evidence. `Universe.Dense u e` is the table's type, with
entries of type `e`. The Church operations read an entry (`lookup`), build a
table from a function (`tabulate`), and sum a weight table (`total`). Each has
one evaluation law, stated through `read`, the table's meaning as a Lean
function, and through `elements`, the universe in the order every reduction
combines. Equality of inhabitants is `Discrete`'s, through `Universe.discrete`.

The emitted code is linear in its arguments for any arguments. An operation
that reads an argument more than once binds it first (`letIn`) and reads the
variable, and `tabulate` binds its body once as a function and applies it at
each inhabitant.

A bool is laid out as the index `[2]`, false at 0 and true at 1, so every
table's leaves are tensors and its reductions are `reduce`. Multi-axis index
shapes have no universe here: the language has no operation that pairs two
indices into one. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type Probability.Algebra

/-- Evidence that a type's inhabitants form a finite universe that a dense
table can index. -/
inductive Universe : Ty → Type where
  | unit : Universe .unit
  | bool : Universe .bool
  /-- An index of positive extent: an empty index has no draw. -/
  | index (extent : Nat) {nonzero : NeZero extent} : Universe (.index [extent])
  | product {left right : Ty} : Universe left → Universe right → Universe (.product left right)
  | sum {left right : Ty} : Universe left → Universe right → Universe (.sum left right)

namespace Universe

/-- The universe's size. -/
def size : {ty : Ty} → Universe ty → Nat
  | _, .unit => 1
  | _, .bool => 2
  | _, .index extent => extent
  | _, .product left right => left.size * right.size
  | _, .sum left right => left.size + right.size

/-- The type of a dense table over the universe, with entries of type `entry`. -/
@[implicit_reducible] def Dense : {ty : Ty} → Universe ty → Ty → Ty
  | _, .unit, entry => entry
  | _, .bool, entry => .tensor [2] entry
  | _, .index extent, entry => .tensor [extent] entry
  | _, .product left right, entry => left.Dense (right.Dense entry)
  | _, .sum left right, entry => .product (left.Dense entry) (right.Dense entry)

/-! ### Booleans as indices -/

/-- The index a boolean is laid out at: false at 0, true at 1. -/
def boolCell (value : Bool) : Shape.Index [2] := (if value then 1 else 0, ())

/-- The index literal at a boolean. -/
def boolLiteral {context : Ctx} (value : Bool) : Val context (.index [2]) :=
  let index : Fin 2 := (boolCell value).1
  ch% index

/-- A boolean's index. -/
def boolIndex {context : Ctx} (value : Val context .bool) : Val context (.index [2]) :=
  ch% if value then boolLiteral true else boolLiteral false

/-- The boolean an index of `[2]` stands for. -/
def indexBool {context : Ctx} (index : Val context (.index [2])) : Val context .bool :=
  ch% index == boolLiteral true

/-! ### Reading and building tables -/

/-- `body` with `value` computed once and bound at its head. -/
abbrev letIn {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Val (bound :: context) result) : Val context result :=
  ch% let current := value; body

/-- The entry of `table` at `point`. -/
def lookup {context : Ctx} {entry : Ty} :
    {ty : Ty} →
      (space : Universe ty) →
      Val context (space.Dense entry) →
      Val context ty →
      Val context entry
  | _, .unit, table, _ => table
  | _, .bool, table, point =>
      let entries : Val context (.tensor [2] entry) := table
      ch% entries[boolIndex point]
  | _, .index extent, table, point =>
      let entries : Val context (.tensor [extent] entry) := table
      ch% entries[point]
  | .product first second, .product left right, table, point =>
      let selected := right.lookup
        (left.lookup (Phrase.weaken (.product first second) table) (ch% pair ⊢ pair.1))
        (ch% pair ⊢ pair.2)
      ch% let pair := point; selected
  | .sum first second, .sum left right, table, point =>
      let onLeft : Val (first :: .product (left.Dense entry) (right.Dense entry) :: context)
          entry := left.lookup (ch% table, point ⊢ table.1) (ch% table, point ⊢ point)
      let onRight : Val (second :: .product (left.Dense entry) (right.Dense entry) :: context)
          entry := right.lookup (ch% table, point ⊢ table.2) (ch% table, point ⊢ point)
      ch% let held := table
          match Phrase.weaken _ point with
          | inl point => onLeft
          | inr point => onRight

/-- `function` at a pair, as a function of the second component beneath a
binder that holds the first. -/
def curried {context : Ctx} {left right entry : Ty}
    (function : Val context (.arrow (.product left right) entry)) :
    Val (left :: context) (.arrow right entry) :=
  ch% first ⊢ fun second =>
    ((Phrase.weaken right (Phrase.weaken left function)) : (left × right) → entry) (first, second)

/-- `function` on a sum's left injections. -/
def throughInl {context : Ctx} {left right entry : Ty}
    (function : Val context (.arrow (.sum left right) entry)) : Val context (.arrow left entry) :=
  ch% fun value => ((Phrase.weaken left function) : (left ⊕ right) → entry) (inl value)

/-- `function` on a sum's right injections. -/
def throughInr {context : Ctx} {left right entry : Ty}
    (function : Val context (.arrow (.sum left right) entry)) : Val context (.arrow right entry) :=
  ch% fun value => ((Phrase.weaken right function) : (left ⊕ right) → entry) (inr value)

/-- The table whose entry at each inhabitant is `function` applied there. -/
def tabulateWith {context : Ctx} {entry : Ty} :
    {ty : Ty} →
      (space : Universe ty) →
      Val context (.arrow ty entry) →
      Val context (space.Dense entry)
  | _, .unit, function => ch% function ()
  | _, .bool, function =>
      let point : Val (.index [2] :: context) .bool := indexBool (ch% index ⊢ index)
      (ch% tabulate fun lane => ((Phrase.weaken (.index [2]) function) : 𝔹 → entry) point : Val
        context (.tensor [2] entry))
  | _, .index extent, function =>
      (ch% tabulate fun lane => ((Phrase.weaken (.index [extent]) function) : Fin [extent] → entry) lane :
        Val context (.tensor [extent] entry))
  | _, .product left right, function =>
      left.tabulateWith (ch% fun first => right.tabulateWith (curried function))
  | .sum first second, .sum left right, function =>
      let current : Val (.arrow (.sum first second) entry :: context)
          (.arrow (.sum first second) entry) := ch% function ⊢ function
      let leftTable := left.tabulateWith (throughInl current)
      let rightTable := right.tabulateWith (throughInr current)
      ch% let held := function; (leftTable, rightTable)

/-- The table whose entry at each inhabitant `x` is `body` at `x`. The body is
bound once, as a function. -/
def tabulate {context : Ctx} {entry ty : Ty} (space : Universe ty)
    (body : Val (ty :: context) entry) : Val context (space.Dense entry) :=
  let values : Val (.arrow ty entry :: context) (space.Dense entry) :=
    space.tabulateWith (ch% function ⊢ function)
  ch% let function := fun (point : ty) => body; values

/-- The sum of a weight table's entries. -/
def total {context : Ctx} :
    {ty : Ty} →
      (space : Universe ty) →
      Val context (space.Dense (.real .nonneg)) →
      Val context (.real .nonneg)
  | _, .unit, table => table
  | _, .bool, table =>
      let entries : Val context (.tensor [2] (.real .nonneg)) := table
      ch% sum entries
  | _, .index extent, table =>
      let entries : Val context (.tensor [extent] (.real .nonneg)) := table
      ch% sum entries
  | .product first _, .product left right, table =>
      let point : Val (first :: context) first := ch% point ⊢ point
      left.total (left.tabulate (right.total (left.lookup (Phrase.weaken first table) point)))
  | _, .sum left right, table =>
      let leftTotal : Val
          (.product (left.Dense (.real .nonneg)) (right.Dense (.real .nonneg)) :: context)
          (.real .nonneg) := left.total (ch% table ⊢ table.1)
      let rightTotal : Val
          (.product (left.Dense (.real .nonneg)) (right.Dense (.real .nonneg)) :: context)
          (.real .nonneg) := right.total (ch% table ⊢ table.2)
      ch% let held := table; leftTotal + rightTotal

/-! ### Meanings -/

variable (base : Base)

/-- Every inhabitant, once each, in the order the table's reductions combine
them. -/
def elements : {ty : Ty} → Universe ty → List (ty.denote base)
  | _, .unit => [()]
  | _, .bool => [false, true]
  | _, .index extent => Shape.enumerate [extent]
  | _, .product left right =>
      (left.elements).flatMap fun first => (right.elements).map fun second => (first, second)
  | _, .sum left right => (left.elements).map Sum.inl ++ (right.elements).map Sum.inr

/-- A table's meaning: its entry at each inhabitant. -/
def read {entry : Ty} :
    {ty : Ty} →
      (space : Universe ty) →
      (space.Dense entry).denote base →
      ty.denote base →
      entry.denote base
  | _, .unit, table, _ => table
  | _, .bool, table, point => table (boolCell point)
  | _, .index _, table, point => table point
  | _, .product left right, table, point => right.read (left.read table point.1) point.2
  | _, .sum left right, table, point =>
      match point with
      | .inl first => left.read table.1 first
      | .inr second => right.read table.2 second

/-- Every inhabitant is listed. -/
theorem mem_elements :
    {ty : Ty} → (space : Universe ty) → (point : ty.denote base) → point ∈ space.elements base
  | _, .unit, () => List.mem_singleton_self _
  | _, .bool, point => by cases point <;> simp [elements]
  | _, .index extent, point => Shape.mem_enumerate [extent] point
  | _, .product left right, point =>
      List.mem_flatMap.mpr ⟨point.1, left.mem_elements point.1,
        List.mem_map.mpr ⟨point.2, right.mem_elements point.2, rfl⟩⟩
  | _, .sum left right, .inl point =>
      List.mem_append_left _ (List.mem_map_of_mem (left.mem_elements point))
  | _, .sum left right, .inr point =>
      List.mem_append_right _ (List.mem_map_of_mem (right.mem_elements point))

/-- Pairs of distinct rows and distinct columns are distinct. -/
theorem pairs_nodup {α β : Type} :
    (rows : List α) →
      (columns : List β) →
      rows.Nodup →
      columns.Nodup →
      (rows.flatMap fun first => columns.map fun second => (first, second)).Nodup
  | [], _, _, _ => List.nodup_nil
  | first :: rest, columns, rowsNodup, columnsNodup => by
      have split := List.nodup_cons.mp rowsNodup
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.Pairwise.map _ (fun _ _ different same => different (Prod.mk.inj same).2)
          columnsNodup,
        pairs_nodup rest columns split.2 columnsNodup, ?_⟩
      intro outcome listed other later same
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
      obtain ⟨row, member, inner⟩ := List.mem_flatMap.mp later
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inner
      exact split.1 ((Prod.mk.inj same).1 ▸ member)

/-- No inhabitant is listed twice. -/
theorem elements_nodup : {ty : Ty} → (space : Universe ty) → (space.elements base).Nodup
  | _, .unit => by simp [elements]
  | _, .bool => by simp [elements]
  | _, .index extent => Syntax.Shape.enumerate_nodup [extent]
  | _, .product left right => pairs_nodup _ _ left.elements_nodup right.elements_nodup
  | _, .sum left right => by
      simp only [elements]
      rw [List.nodup_append]
      refine ⟨List.Pairwise.map _ (fun _ _ different same => different (Sum.inl.inj same))
          left.elements_nodup,
        List.Pairwise.map _ (fun _ _ different same => different (Sum.inr.inj same))
          right.elements_nodup,
        ?_⟩
      intro first onLeft second onRight same
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp onLeft
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp onRight
      exact Sum.inl_ne_inr same

/-! ### Purity -/

/-- A universe's inhabitants are total values. -/
theorem ty_total : {ty : Ty} → Universe ty → ty.total = true
  | _, .unit | _, .bool | _, .index _ => rfl
  | _, .product left right | _, .sum left right => by
      show (_ && _) = true
      rw [left.ty_total, right.ty_total]
      rfl

local notation "nnreal_total" => (rfl : Ty.total (Ty.real Domain.nonneg) = true)

theorem letIn_pure {context : Ctx} {bound result : Ty} {value : Val context bound}
    {body : Val (bound :: context) result} (boundTotal : bound.total = true)
    (resultTotal : result.total = true) (valuePure : Syntax.Core.Pure value)
    (bodyPure : Syntax.Core.Pure body) : Syntax.Core.Pure (letIn value body) := by
  simp only [Syntax.Core.Pure] at valuePure bodyPure
  simp [Syntax.Core.Pure, Phrase.admitted, boundTotal, resultTotal, valuePure, bodyPure]

/-- A table of total entries is total. -/
theorem dense_total {entry : Ty} (entryTotal : entry.total = true) :
    {ty : Ty} → (space : Universe ty) → (space.Dense entry).total = true
  | _, .unit => entryTotal
  | _, .bool | _, .index _ => entryTotal
  | _, .product left right => left.dense_total (right.dense_total entryTotal)
  | _, .sum left right => by
      simp only [Dense, total_reads, left.dense_total entryTotal, right.dense_total entryTotal,
        Bool.and_self]

theorem curried_pure {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.product left right) entry)} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (entryTotal : entry.total = true)
    (functionPure : Syntax.Core.Pure function) : Syntax.Core.Pure (curried function) := by
  simp [curried, Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
    leftTotal, rightTotal, entryTotal, functionPure]

theorem throughInl_pure {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.sum left right) entry)} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (entryTotal : entry.total = true)
    (functionPure : Syntax.Core.Pure function) : Syntax.Core.Pure (throughInl function) := by
  simp [throughInl, Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
    leftTotal, rightTotal, entryTotal, functionPure]

theorem throughInr_pure {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.sum left right) entry)} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (entryTotal : entry.total = true)
    (functionPure : Syntax.Core.Pure function) : Syntax.Core.Pure (throughInr function) := by
  simp [throughInr, Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
    leftTotal, rightTotal, entryTotal, functionPure]

theorem lookup_pure {context : Ctx} {entry : Ty} (entryTotal : entry.total = true) :
    {ty : Ty} →
      (space : Universe ty) →
      {table : Val context (space.Dense entry)} →
      {point : Val context ty} →
      Syntax.Core.Pure table →
      Syntax.Core.Pure point →
      Syntax.Core.Pure (space.lookup table point)
  | _, .unit, _, _, tablePure, _ => tablePure
  | _, .bool, _, _, tablePure, pointPure => by
      show Syntax.Core.Pure (Phrase.tensorIndex _ (boolIndex _))
      simp [boolIndex, boolLiteral, Syntax.Core.Pure, Phrase.admitted, tablePure, pointPure]
  | _, .index _, _, _, tablePure, pointPure => by
      show Syntax.Core.Pure (Phrase.tensorIndex _ _)
      simp [Syntax.Core.Pure, Phrase.admitted, tablePure, pointPure]
  | .product leftType rightType, .product left right, table, point, tablePure, pointPure => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.product leftType rightType) table) :=
        (Phrase.admitted_rename _ _).trans tablePure
      have first : Syntax.Core.Pure (Phrase.projectFirst (.var .head : Val
        (.product leftType rightType :: context) (.product leftType rightType))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total]
      have second : Syntax.Core.Pure (Phrase.projectSecond (.var .head : Val
        (.product leftType rightType :: context) (.product leftType rightType))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total]
      exact letIn_pure (Universe.product left right).ty_total entryTotal pointPure
        (right.lookup_pure entryTotal
          (left.lookup_pure (right.dense_total entryTotal) weakened first) second)
  | .sum leftType rightType, .sum left right, table, point, tablePure, pointPure => by
      have weakened : Syntax.Core.Pure
          (Phrase.weaken ((Universe.sum left right).Dense entry) point) :=
        (Phrase.admitted_rename _ _).trans pointPure
      have leftTable : Syntax.Core.Pure (Phrase.projectFirst (.var (.tail .head) : Val
        (leftType :: (Universe.sum left right).Dense entry :: context)
        ((Universe.sum left right).Dense entry))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total entryTotal,
          right.dense_total entryTotal]
      have rightTable : Syntax.Core.Pure (Phrase.projectSecond (.var (.tail .head) : Val
        (rightType :: (Universe.sum left right).Dense entry :: context)
        ((Universe.sum left right).Dense entry))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total entryTotal,
          right.dense_total entryTotal]
      have leftVar : Syntax.Core.Pure (.var .head : Val
        (leftType :: (Universe.sum left right).Dense entry :: context) leftType) := left.ty_total
      have rightVar : Syntax.Core.Pure (.var .head : Val
        (rightType :: (Universe.sum left right).Dense entry :: context) rightType) := right.ty_total
      have onLeft := left.lookup_pure entryTotal leftTable leftVar
      have onRight := right.lookup_pure entryTotal rightTable rightVar
      refine letIn_pure ((Universe.sum left right).dense_total entryTotal) entryTotal tablePure ?_
      simp only [Syntax.Core.Pure] at weakened onLeft onRight
      simp [Syntax.Core.Pure, Phrase.admitted, weakened, onLeft, onRight]

theorem tabulateWith_pure {context : Ctx} {entry : Ty} (entryTotal : entry.total = true) :
    {ty : Ty} →
      (space : Universe ty) →
      {function : Val context (.arrow ty entry)} →
      Syntax.Core.Pure function →
      Syntax.Core.Pure (space.tabulateWith function)
  | _, .unit, _, functionPure => by
      show Syntax.Core.Pure (Phrase.app _ .unit)
      simp [Syntax.Core.Pure, Phrase.admitted, functionPure]
  | _, .bool, _, functionPure => by
      show Syntax.Core.Pure (Phrase.tabulate (.app (Phrase.weaken _ _) (indexBool (.var .head))))
      simp [indexBool, boolLiteral, Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
        Phrase.admitted_rename, total_reads, functionPure]
  | _, .index _, _, functionPure => by
      show Syntax.Core.Pure (Phrase.tabulate (.app (Phrase.weaken _ _) (.var .head)))
      simp [Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, total_reads,
        functionPure]
  | _, .product left right, _, functionPure => by
      have rows := right.tabulateWith_pure entryTotal
        (curried_pure left.ty_total right.ty_total entryTotal functionPure)
      simp only [Syntax.Core.Pure] at rows
      exact left.tabulateWith_pure (right.dense_total entryTotal)
        (by
          simp [Syntax.Core.Pure, Phrase.admitted, left.ty_total, right.dense_total entryTotal,
            rows])
  | .sum leftType rightType, .sum left right, _, functionPure => by
      have functionVar : Syntax.Core.Pure (.var .head : Val
        (.arrow (.sum leftType rightType) entry :: context)
        (.arrow (.sum leftType rightType) entry)) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total,
          entryTotal]
      have first := left.tabulateWith_pure entryTotal
        (throughInl_pure left.ty_total right.ty_total entryTotal functionVar)
      have second := right.tabulateWith_pure entryTotal
        (throughInr_pure left.ty_total right.ty_total entryTotal functionVar)
      refine letIn_pure
        (by simp [total_reads, left.ty_total, right.ty_total, entryTotal])
        ((Universe.sum left right).dense_total entryTotal) functionPure ?_
      simp only [Syntax.Core.Pure] at first second
      simp [Syntax.Core.Pure, Phrase.admitted, first, second]

theorem tabulate_pure {context : Ctx} {entry ty : Ty} (entryTotal : entry.total = true)
    (space : Universe ty) {body : Val (ty :: context) entry} (bodyPure : Syntax.Core.Pure body) :
    Syntax.Core.Pure (space.tabulate body) := by
  have function : Syntax.Core.Pure
      (.var .head : Val (.arrow ty entry :: context) (.arrow ty entry)) := by
    simp [Syntax.Core.Pure, Phrase.admitted, total_reads, space.ty_total, entryTotal]
  have table := space.tabulateWith_pure entryTotal function
  simp only [Syntax.Core.Pure] at table bodyPure
  simp [tabulate, Syntax.Core.Pure, Phrase.admitted, total_reads, table, bodyPure, space.ty_total,
    entryTotal, space.dense_total entryTotal]

theorem total_pure {context : Ctx} :
    {ty : Ty} →
      (space : Universe ty) →
      {table : Val context (space.Dense (.real .nonneg))} →
      Syntax.Core.Pure table →
      Syntax.Core.Pure (space.total table)
  | _, .unit, _, tablePure => tablePure
  | _, .bool, _, tablePure | _, .index _, _, tablePure => by
      simp [total, Syntax.Core.Pure, Phrase.admitted, tablePure]
  | .product leftType _, .product left right, table, tablePure => by
      have weakened : Syntax.Core.Pure (Phrase.weaken leftType table) :=
        (Phrase.admitted_rename _ _).trans tablePure
      have point : Syntax.Core.Pure (.var .head : Val (leftType :: context) leftType) :=
        left.ty_total
      exact left.total_pure (left.tabulate_pure nnreal_total
        (right.total_pure (left.lookup_pure (right.dense_total nnreal_total) weakened point)))
  | .sum leftType rightType, .sum left right, _, tablePure => by
      have first : Syntax.Core.Pure (Phrase.projectFirst (.var .head : Val
        ((Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total nnreal_total,
          right.dense_total nnreal_total]
      have second : Syntax.Core.Pure (Phrase.projectSecond (.var .head : Val
        ((Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total nnreal_total,
          right.dense_total nnreal_total]
      have onFirst := left.total_pure first
      have onSecond := right.total_pure second
      refine letIn_pure ((Universe.sum left right).dense_total nnreal_total) nnreal_total tablePure
        ?_
      simp only [Syntax.Core.Pure] at onFirst onSecond
      simp [Syntax.Core.Pure, Phrase.admitted, onFirst, onSecond]

/-! ### Evaluation -/

/-- Weakening reads the original value beneath the added binder. -/
theorem eval_weaken {context : Ctx} {ty bound : Ty} (value : Val context ty)
    (pure : Syntax.Core.Pure (Phrase.weaken bound value)) (extra : bound.denote base)
    (input : Env base context) :
    (Phrase.weaken bound value).eval base pure (extra, input) =
      value.eval base ((Phrase.admitted_rename value (Renaming.weaken bound)).symm.trans pure)
        input := by
  have reads := congrFun (Phrase.eval_rename base value (Renaming.weaken bound) pure) (extra, input)
  change (Phrase.weaken bound value).eval base pure (extra, input) =
    value.eval base _ (Renaming.eval base (Renaming.weaken bound) (extra, input)) at reads
  rw [Renaming.eval_weaken] at reads
  exact reads

theorem eval_letIn {context : Ctx} {bound result : Ty} {value : Val context bound}
    {body : Val (bound :: context) result} (pure : Syntax.Core.Pure (letIn value body))
    (valuePure : Syntax.Core.Pure value) (bodyPure : Syntax.Core.Pure body)
    (input : Env base context) :
    (letIn value body).eval base pure input =
      body.eval base bodyPure (value.eval base valuePure input, input) := by
  simp only [letIn, phrase_eval, Ty.share]

theorem eval_curried {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.product left right) entry)}
    (pure : Syntax.Core.Pure (curried function)) (functionPure : Syntax.Core.Pure function)
    (input : Env base context) (first : left.denote base) (second : right.denote base) :
    (curried function).eval base pure (first, input) second =
      function.eval base functionPure input (first, second) := by
  simp only [curried, phrase_eval, eval_weaken, Var.get, Ty.share]

theorem eval_throughInl {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.sum left right) entry)}
    (pure : Syntax.Core.Pure (throughInl function)) (functionPure : Syntax.Core.Pure function)
    (input : Env base context) (value : left.denote base) :
    (throughInl function).eval base pure input value =
      function.eval base functionPure input (.inl value) := by
  simp only [throughInl, phrase_eval, eval_weaken, Var.get, Ty.share]

theorem eval_throughInr {context : Ctx} {left right entry : Ty}
    {function : Val context (.arrow (.sum left right) entry)}
    (pure : Syntax.Core.Pure (throughInr function)) (functionPure : Syntax.Core.Pure function)
    (input : Env base context) (value : right.denote base) :
    (throughInr function).eval base pure input value =
      function.eval base functionPure input (.inr value) := by
  simp only [throughInr, phrase_eval, eval_weaken, Var.get, Ty.share]

/-- Reading a table at a point is the table's meaning at the point's value. -/
theorem eval_lookup {context : Ctx} {entry : Ty} (entryTotal : entry.total = true) :
    {ty : Ty} →
      (space : Universe ty) →
      {table : Val context (space.Dense entry)} →
      {point : Val context ty} →
      (tablePure : Syntax.Core.Pure table) →
      (pointPure : Syntax.Core.Pure point) →
      (input : Env base context) →
      (space.lookup table point).eval base (space.lookup_pure entryTotal tablePure pointPure)
          input =
        space.read base (table.eval base tablePure input) (point.eval base pointPure input)
  | _, .unit, _, _, _, _, _ => rfl
  | _, .bool, _, point, _, pointPure, input => by
      show (Phrase.tensorIndex _ (boolIndex _)).eval base _ input = _
      simp only [boolIndex, boolLiteral, phrase_eval]
      cases point.eval base pointPure input <;> rfl
  | _, .index _, _, _, _, _, _ => by
      show (Phrase.tensorIndex _ _).eval base _ _ = _
      simp only [phrase_eval]
      rfl
  | .product leftType rightType, .product left right, table, point, tablePure, pointPure,
      input => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.product leftType rightType) table) :=
        (Phrase.admitted_rename _ _).trans tablePure
      have first : Syntax.Core.Pure (Phrase.projectFirst (.var .head : Val
        (.product leftType rightType :: context) (.product leftType rightType))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total]
      have second : Syntax.Core.Pure (Phrase.projectSecond (.var .head : Val
        (.product leftType rightType :: context) (.product leftType rightType))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total]
      have inner := left.lookup_pure (right.dense_total entryTotal) weakened first
      refine (eval_letIn base _ pointPure (right.lookup_pure entryTotal inner second) input).trans
        ?_
      refine (right.eval_lookup entryTotal inner second _).trans ?_
      rw [left.eval_lookup (right.dense_total entryTotal) weakened first, eval_weaken]
      simp only [phrase_eval, Var.get] <;> rfl
  | .sum leftType rightType, .sum left right, table, point, tablePure, pointPure, input => by
      have weakened : Syntax.Core.Pure
          (Phrase.weaken ((Universe.sum left right).Dense entry) point) :=
        (Phrase.admitted_rename _ _).trans pointPure
      have leftTable : Syntax.Core.Pure (Phrase.projectFirst (.var (.tail .head) : Val
        (leftType :: (Universe.sum left right).Dense entry :: context)
        ((Universe.sum left right).Dense entry))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total entryTotal,
          right.dense_total entryTotal]
      have rightTable : Syntax.Core.Pure (Phrase.projectSecond (.var (.tail .head) : Val
        (rightType :: (Universe.sum left right).Dense entry :: context)
        ((Universe.sum left right).Dense entry))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total entryTotal,
          right.dense_total entryTotal]
      have leftVar : Syntax.Core.Pure (.var .head : Val
        (leftType :: (Universe.sum left right).Dense entry :: context) leftType) := left.ty_total
      have rightVar : Syntax.Core.Pure (.var .head : Val
        (rightType :: (Universe.sum left right).Dense entry :: context) rightType) := right.ty_total
      have onLeft := left.lookup_pure entryTotal leftTable leftVar
      have onRight := right.lookup_pure entryTotal rightTable rightVar
      have body : Syntax.Core.Pure (Phrase.valueSumCases
        (Phrase.weaken ((Universe.sum left right).Dense entry) point)
        (left.lookup (.projectFirst (.var (.tail .head))) (.var .head))
        (right.lookup (.projectSecond (.var (.tail .head))) (.var .head)) :
        Val ((Universe.sum left right).Dense entry :: context) entry) := by
        have reads := weakened
        simp only [Syntax.Core.Pure] at reads onLeft onRight
        simp [Syntax.Core.Pure, Phrase.admitted, reads, onLeft, onRight]
      refine (eval_letIn base _ tablePure body input).trans ?_
      simp only [phrase_eval, eval_weaken]
      cases point.eval base pointPure input with
      | inl first =>
          simp only
          rw [left.eval_lookup entryTotal leftTable leftVar]
          simp only [phrase_eval, Var.get] <;> rfl
      | inr second =>
          simp only
          rw [right.eval_lookup entryTotal rightTable rightVar]
          simp only [phrase_eval, Var.get] <;> rfl

/-- A table built from a function reads the function. -/
theorem eval_tabulateWith {context : Ctx} {entry : Ty} (entryTotal : entry.total = true) :
    {ty : Ty} →
      (space : Universe ty) →
      {function : Val context (.arrow ty entry)} →
      (functionPure : Syntax.Core.Pure function) →
      (input : Env base context) →
      (point : ty.denote base) →
      space.read base
          ((space.tabulateWith function).eval base (space.tabulateWith_pure entryTotal functionPure)
            input)
          point = function.eval base functionPure input point
  | _, .unit, _, _, _, _ => by
      show (Phrase.app _ .unit).eval base _ _ = _
      simp only [phrase_eval]
      rfl
  | _, .bool, _, _, input, point => by
      show read base .bool
          ((Phrase.tabulate (.app (Phrase.weaken _ _) (indexBool (.var .head)))).eval base _ _) _ =
        _
      simp only [indexBool, boolLiteral, phrase_eval, eval_weaken, Var.get]
      cases point <;> rfl
  | _, .index _, _, _, _, _ => by
      show (Phrase.tabulate (.app (Phrase.weaken _ _) (.var .head))).eval base _ _ _ = _
      simp only [phrase_eval, eval_weaken, Var.get]
  | _, .product left right, function, functionPure, input, point => by
      have rowPure := curried_pure left.ty_total right.ty_total entryTotal functionPure
      have rowsPure := right.tabulateWith_pure entryTotal rowPure
      have outerPure : Syntax.Core.Pure (Phrase.lam (right.tabulateWith (curried function))) := by
        simp only [Syntax.Core.Pure] at rowsPure
        simp [Syntax.Core.Pure, Phrase.admitted, left.ty_total, right.dense_total entryTotal,
          rowsPure]
      refine (congrArg (fun table => right.read base table point.2)
          (left.eval_tabulateWith (right.dense_total entryTotal) outerPure input point.1)).trans
        ?_
      simp only [phrase_eval, Ty.share]
      refine (right.eval_tabulateWith entryTotal rowPure _ point.2).trans ?_
      exact eval_curried base rowPure functionPure input point.1 point.2
  | .sum leftType rightType, .sum left right, function, functionPure, input, point => by
      have functionVar : Syntax.Core.Pure (.var .head : Val
        (.arrow (.sum leftType rightType) entry :: context)
        (.arrow (.sum leftType rightType) entry)) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, left.ty_total, right.ty_total,
          entryTotal]
      have onLeft := throughInl_pure left.ty_total right.ty_total entryTotal functionVar
      have onRight := throughInr_pure left.ty_total right.ty_total entryTotal functionVar
      have first := left.tabulateWith_pure entryTotal onLeft
      have second := right.tabulateWith_pure entryTotal onRight
      have body : Syntax.Core.Pure (Phrase.pair (left.tabulateWith (throughInl (.var .head)))
        (right.tabulateWith (throughInr (.var .head))) :
        Val (.arrow (.sum leftType rightType) entry :: context)
          ((Universe.sum left right).Dense entry)) := by
        have both := And.intro first second
        simp only [Syntax.Core.Pure] at both
        simp [Syntax.Core.Pure, Phrase.admitted, both]
      have reads := eval_letIn base
        ((Universe.sum left right).tabulateWith_pure entryTotal functionPure) functionPure body
        input
      cases point with
      | inl value =>
          refine (congrArg (fun table => read base (Universe.sum left right) table (.inl value))
              reads).trans
            ?_
          change left.read base _ value = _
          simp only [phrase_eval]
          refine (left.eval_tabulateWith entryTotal onLeft _ value).trans ?_
          refine (eval_throughInl base onLeft functionVar _ value).trans ?_
          simp only [phrase_eval, Var.get]
      | inr value =>
          refine (congrArg (fun table => read base (Universe.sum left right) table (.inr value))
              reads).trans
            ?_
          change right.read base _ value = _
          simp only [phrase_eval]
          refine (right.eval_tabulateWith entryTotal onRight _ value).trans ?_
          refine (eval_throughInr base onRight functionVar _ value).trans ?_
          simp only [phrase_eval, Var.get]

/-- A table built from a body reads the body at each point. -/
theorem eval_tabulate {context : Ctx} {entry ty : Ty} (entryTotal : entry.total = true)
    (space : Universe ty) {body : Val (ty :: context) entry} (bodyPure : Syntax.Core.Pure body)
    (input : Env base context) (point : ty.denote base) :
    space.read base
        ((space.tabulate body).eval base (space.tabulate_pure entryTotal bodyPure) input) point =
      body.eval base bodyPure (point, input) := by
  have pure : Syntax.Core.Pure (Phrase.app (.lam (space.tabulateWith (.var .head))) (.lam body) :
    Val context (space.Dense entry)) := space.tabulate_pure entryTotal bodyPure
  show space.read base
      ((Phrase.app (.lam (space.tabulateWith (.var .head))) (.lam body)).eval base pure input)
      point = _
  have function : Syntax.Core.Pure
      (.var .head : Val (.arrow ty entry :: context) (.arrow ty entry)) := by
    simp [Syntax.Core.Pure, Phrase.admitted, total_reads, space.ty_total, entryTotal]
  simp only [phrase_eval, Ty.share]
  rw [space.eval_tabulateWith base entryTotal function]
  simp only [phrase_eval, Var.get]

/-- A weight table's total is the sum of its entries over the universe, under
any additive laws that agree with the base's addition and zero. -/
theorem eval_total (laws : AdditiveCommutativeMonoidLaws (base.Refined .nonneg))
    (add : laws.add = BinaryOp.eval base (.add (d := .nonneg) (e := .nonneg) rfl))
    (zero : laws.zero =
      LiteralForm.denote base (place := .top) (.real .nonneg) (⟨0, rfl⟩ : RatIn .nonneg))
    {context : Ctx} :
    {ty : Ty} →
      (space : Universe ty) →
      {table : Val context (space.Dense (.real .nonneg))} →
      (tablePure : Syntax.Core.Pure table) →
      (input : Env base context) →
      (space.total table).eval base (space.total_pure tablePure) input =
        laws.listSum ((space.elements base).map (space.read base (table.eval base tablePure input)))
  | _, .unit, _, _, _ => (laws.add_zero _).symm
  | _, .bool, _, _, _ => by
      simp only [total, phrase_eval, Base.reduce, Base.reduceAt, Reduction.apply, Shape.fold,
        elements]
      rw [laws.listSum_map_eq_foldr, add, zero]
      rfl
  | _, .index _, _, _, _ => by
      simp only [total, phrase_eval, Base.reduce, Base.reduceAt, Reduction.apply, Shape.fold,
        elements]
      rw [laws.listSum_map_eq_foldr, add, zero]
      rfl
  | .product leftType _, .product left right, table, tablePure, input => by
      have weakened : Syntax.Core.Pure (Phrase.weaken leftType table) :=
        (Phrase.admitted_rename _ _).trans tablePure
      have point : Syntax.Core.Pure (.var .head : Val (leftType :: context) leftType) :=
        left.ty_total
      have rowPure := left.lookup_pure (right.dense_total nnreal_total) weakened point
      have rowTotal := right.total_pure rowPure
      refine (left.eval_total laws add zero (left.tabulate_pure nnreal_total rowTotal) input).trans
        ?_
      have reads (cells : ((Universe.product left right).Dense (.real .nonneg)).denote base) point :
          read base (.product left right) cells point =
              right.read base (left.read base cells point.1) point.2 := rfl
      simp only [elements, reads, List.map_flatMap, List.map_map, Function.comp_def]
      rw [laws.listSum_flatMap]
      refine congrArg laws.listSum (List.map_congr_left fun first _ => ?_)
      rw [left.eval_tabulate base nnreal_total rowTotal, right.eval_total laws add zero rowPure,
        left.eval_lookup base (right.dense_total nnreal_total) weakened point]
      simp only [phrase_eval, Var.get, eval_weaken]
  | .sum leftType rightType, .sum left right, table, tablePure, input => by
      have first : Syntax.Core.Pure (Phrase.projectFirst (.var .head : Val
        ((Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total nnreal_total,
          right.dense_total nnreal_total]
      have second : Syntax.Core.Pure (Phrase.projectSecond (.var .head : Val
        ((Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, Dense, left.dense_total nnreal_total,
          right.dense_total nnreal_total]
      have body : Syntax.Core.Pure (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
        (left.total (.projectFirst (.var .head))) (right.total (.projectSecond (.var .head))) :
        Val ((Universe.sum left right).Dense (.real .nonneg) :: context) (.real .nonneg)) := by
        have both := And.intro (left.total_pure first) (right.total_pure second)
        simp only [Syntax.Core.Pure] at both
        simp [Syntax.Core.Pure, Phrase.admitted, both]
      refine (eval_letIn base _ tablePure body input).trans ?_
      have readsLeft (cells : ((Universe.sum left right).Dense (.real .nonneg)).denote
        base) (point : leftType.denote base) : read base (.sum left right) cells (.inl point) =
            left.read base cells.1 point := rfl
      have readsRight (cells : ((Universe.sum left right).Dense (.real .nonneg)).denote
        base) (point : rightType.denote base) : read base (.sum left right) cells (.inr point) =
            right.read base cells.2 point := rfl
      simp only [phrase_eval, BinaryOp.eval, elements, readsLeft, readsRight, List.map_append,
        List.map_map, Function.comp_def]
      rw [left.eval_total laws add zero first, right.eval_total laws add zero second,
        laws.listSum_append, add]
      simp only [phrase_eval, Var.get] <;> rfl

end Universe

end RePPL.Inference.Exact.Enumerate
