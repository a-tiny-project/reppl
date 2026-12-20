module

public import Probability.Discrete.Finite.Interpretation
public import RePPL.Ch.Exact.Term
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Finite tables with exact weights

A table is a finite measure the evaluator computes: a list of values, each
weighted by a nonnegative term. It is Probability's `FiniteMeasure` with exact
real weights in place of nonnegative rationals, and its operations are the
same list operations. A table whose weights are rational literals therefore
computes the weights `FiniteMeasure` computes, and `ofFinite` reads a rational
table as a table of terms without changing its measure.

`toMeasure` reads a table as the sum of its weighted Dirac measures, each
weight read as the nonnegative real it names. Addition, scaling, division,
pushforward and bind commute with that reading by the proofs Probability gives
for rational tables.

`normalize?` divides every weight by the total. It answers only when `lt?`
decides that the total is positive, and refuses otherwise, so a total of zero
and a total whose sign the representation cannot decide both refuse.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact

open Probability.Measure Probability.Real Probability.Discrete

universe u v

/-- A finite measure with exact nonnegative weights. -/
structure Table (α : Type u) where
  weights : List (α × Term.NNTerm)
deriving DecidableEq

namespace Table

variable {α : Type u} {β : Type v}

/-- The empty table. -/
def zero : Table α := ⟨[]⟩

instance : Zero (Table α) := ⟨zero⟩

/-- The unit mass at a value. -/
def dirac (value : α) : Table α := ⟨[(value, Term.NNTerm.one)]⟩

/-- The sum of two tables. -/
def add (left right : Table α) : Table α := ⟨left.weights ++ right.weights⟩

instance : Add (Table α) := ⟨add⟩

/-- Multiply every weight by a factor on the left. -/
def scale (factor : Term.NNTerm) (table : Table α) : Table α :=
  ⟨table.weights.map fun entry => (entry.1, Term.NNTerm.mul factor entry.2)⟩

/-- Divide every weight by a positive divisor. -/
def divide (table : Table α) (divisor : Term.PosTerm) : Table α :=
  ⟨table.weights.map fun entry => (entry.1, Term.NNTerm.div entry.2 divisor)⟩

/-- Push a table forward along a function. -/
def map (function : α → β) (table : Table α) : Table β :=
  ⟨table.weights.map fun entry => (function entry.1, entry.2)⟩

/-- Bind a table through a kernel of tables: each value's table, scaled by the
value's weight, in the order of the source rows. -/
def bind (table : Table α) (kernel : α → Table β) : Table β :=
  ⟨table.weights.foldr (fun entry rest => ((kernel entry.1).scale entry.2).weights ++ rest) []⟩

/-- The product of two tables. -/
def product (left : Table α) (right : Table β) : Table (α × β) :=
  left.bind fun leftValue => right.map fun rightValue => (leftValue, rightValue)

/-- The total weight. -/
def total (table : Table α) : Term.NNTerm :=
  table.weights.foldr (fun entry rest => Term.NNTerm.add entry.2 rest) Term.NNTerm.zero

/-- Divide by the total when the total is decided positive, which is the
divisor's positivity. A total that is zero, or whose sign the representation
does not decide, refuses. -/
def normalize? (table : Table α) : Option (Table α) :=
  match decided : table.total.positive? with
  | some true => some (table.divide ⟨table.total.val, (Term.NNTerm.positive?_sound decided).mp rfl⟩)
  | _ => none

/-- The total normalizer's `ok` projection: the division by a total decided
positive, and the empty table at a total decided zero. A total whose sign the
representation does not decide refuses. -/
def normalizeOk? (table : Table α) : Option (Table α) :=
  match decided : table.total.positive? with
  | some true => some (table.divide ⟨table.total.val, (Term.NNTerm.positive?_sound decided).mp rfl⟩)
  | some false => some 0
  | none => none

/-- A rational table read as a table of terms. -/
def ofFinite (measure : FiniteMeasure α) : Table α :=
  ⟨measure.weights.map fun entry => (entry.1, Term.NNTerm.ofNNRat entry.2)⟩

/-! ### The measure a table names -/

/-- A table read as the sum of its weighted Dirac measures. -/
noncomputable def toMeasure (space : Space α) (table : Table α) : Measure space :=
  table.weights.foldr
    (fun entry rest =>
      Measure.add (Measure.smul (ENNReal.finite entry.2.denote) (Measure.dirac space entry.1)) rest)
    (Measure.zero space)

theorem toMeasure_zero (space : Space α) : (0 : Table α).toMeasure space = Measure.zero space := rfl

theorem toMeasure_cons (space : Space α) (value : α) (weight : Term.NNTerm)
    (rest : List (α × Term.NNTerm)) :
    (Table.mk ((value, weight) :: rest)).toMeasure space =
      Measure.add (Measure.smul (ENNReal.finite weight.denote) (Measure.dirac space value))
        ((Table.mk rest).toMeasure space) :=
  rfl

private theorem finite_one : ENNReal.finite Term.NNTerm.one.denote = ENNReal.one :=
  congrArg ENNReal.finite Term.NNTerm.denote_one

theorem finite_add (left right : Term.NNTerm) :
    ENNReal.finite (Term.NNTerm.add left right).denote =
      ENNReal.add (ENNReal.finite left.denote) (ENNReal.finite right.denote) :=
  congrArg ENNReal.finite (Term.NNTerm.denote_add left right)

private theorem finite_mul (factor weight : Term.NNTerm) :
    ENNReal.finite (Term.NNTerm.mul factor weight).denote =
      ENNReal.mul (ENNReal.finite factor.denote) (ENNReal.finite weight.denote) :=
  (congrArg ENNReal.finite (Term.NNTerm.denote_mul factor weight)).trans
    (ENNReal.finite_mul_finite _ _).symm

private theorem finite_div (weight : Term.NNTerm) (divisor : Term.PosTerm) :
    ENNReal.finite (Term.NNTerm.div weight divisor).denote =
      ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one divisor.toNNTerm.denote))
        (ENNReal.finite weight.denote) := by
  rw [ENNReal.finite_mul_finite]
  apply congrArg ENNReal.finite
  apply NNReal.ext
  change Term.denote (Term.quotient weight.val (Term.NonzeroTerm.ofPositive divisor)) =
    Construction.Dedekind.mul
      (Construction.Dedekind.div Construction.Dedekind.one
        (Term.NonzeroTerm.ofPositive divisor).val.denote)
      weight.val.denote
  rw [Term.denote_quotient, Construction.Dedekind.div_eq_mul_inverse,
    Construction.Dedekind.div_eq_mul_inverse, Construction.Dedekind.one_mul,
    Construction.Dedekind.mul_comm]

/-- The unit mass reads as the Dirac measure. -/
@[trust_claim] theorem toMeasure_dirac (space : Space α) (value : α) :
    (dirac value).toMeasure space = Measure.dirac space value := by
  change Measure.add (Measure.smul (ENNReal.finite Term.NNTerm.one.denote)
    (Measure.dirac space value)) (Measure.zero space) = _
  rw [finite_one, Measure.one_smul, Measure.add_zero]

/-- A sum of tables reads as the sum of their measures. -/
@[trust_claim] theorem toMeasure_add (space : Space α) (left right : Table α) :
    (left + right).toMeasure space =
      Measure.add (left.toMeasure space) (right.toMeasure space) := by
  cases left with
  | mk weights =>
      induction weights with
      | nil => exact (Measure.zero_add _).symm
      | cons head tail induction =>
          change Measure.add _ ((Table.mk tail + right).toMeasure space) =
            Measure.add (Measure.add _ _) _
          rw [induction, Measure.add_assoc]
          rfl

/-- A scaled table reads as the scaled measure. -/
@[trust_claim] theorem toMeasure_scale (space : Space α) (factor : Term.NNTerm) (table : Table α) :
    (table.scale factor).toMeasure space =
      Measure.smul (ENNReal.finite factor.denote) (table.toMeasure space) := by
  cases table with
  | mk weights =>
      induction weights with
      | nil =>
          change Measure.zero space =
            Measure.smul (ENNReal.finite factor.denote) (Measure.zero space)
          apply Measure.ext
          intro set measurable
          rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
      | cons head tail induction =>
          change Measure.add (Measure.smul (ENNReal.finite (Term.NNTerm.mul factor head.2).denote)
              (Measure.dirac space head.1)) (((Table.mk tail).scale factor).toMeasure space) =
            Measure.smul (ENNReal.finite factor.denote) (Measure.add
              (Measure.smul (ENNReal.finite head.2.denote) (Measure.dirac space head.1))
              ((Table.mk tail).toMeasure space))
          rw [Measure.smul_add, finite_mul, induction, Measure.smul_smul]

/-- A table divided by a positive term reads as its measure scaled by the
reciprocal. -/
@[trust_claim] theorem toMeasure_divide (space : Space α) (table : Table α)
    (divisor : Term.PosTerm) :
    (table.divide divisor).toMeasure space =
      Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.toNNTerm.denote))
        (table.toMeasure space) := by
  cases table with
  | mk weights =>
      induction weights with
      | nil =>
          change Measure.zero space =
            Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.toNNTerm.denote))
              (Measure.zero space)
          apply Measure.ext
          intro set measurable
          rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
      | cons head tail induction =>
          change Measure.add (Measure.smul (ENNReal.finite (Term.NNTerm.div head.2 divisor).denote)
              (Measure.dirac space head.1)) (((Table.mk tail).divide divisor).toMeasure space) =
            Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.toNNTerm.denote)) (Measure.add
              (Measure.smul (ENNReal.finite head.2.denote) (Measure.dirac space head.1))
              ((Table.mk tail).toMeasure space))
          rw [Measure.smul_add, finite_div, induction, Measure.smul_smul]

/-- The mass of the whole space is the total weight. -/
@[trust_claim] theorem toMeasure_univ (space : Space α) (table : Table α) :
    table.toMeasure space Set.univ = ENNReal.finite table.total.denote := by
  cases table with
  | mk weights =>
      induction weights with
      | nil =>
          exact (Measure.zero_apply _).trans (congrArg ENNReal.finite Term.NNTerm.denote_zero).symm
      | cons head tail induction =>
          change Measure.add (Measure.smul (ENNReal.finite head.2.denote)
              (Measure.dirac space head.1)) ((Table.mk tail).toMeasure space) Set.univ =
            ENNReal.finite (Term.NNTerm.add head.2 (Table.mk tail).total).denote
          rw [Measure.add_apply_measurable _ _ space.univ,
            Measure.smul_apply_measurable _ _ space.univ, Measure.dirac_apply_univ, ENNReal.mul_one,
            induction, finite_add]

/-- Every table reads as a finite measure. -/
theorem toMeasure_isFinite (space : Space α) (table : Table α) :
    Measure.IsFinite (table.toMeasure space) := by
  constructor
  rw [toMeasure_univ]
  exact True.intro

/-! ### Compaction -/

/-- Add a row's weight to the row holding its value, or append the row. -/
def merge [DecidableEq α] (row : α × Term.NNTerm) : List (α × Term.NNTerm) → List (α × Term.NNTerm)
  | [] => [row]
  | head :: rest =>
      if head.1 = row.1 then (head.1, Term.NNTerm.add head.2 row.2) :: rest
      else head :: merge row rest

/-- Drop a row whose weight is the rational zero, and merge the others. -/
def keep [DecidableEq α] (rows : List (α × Term.NNTerm)) (row : α × Term.NNTerm) :
    List (α × Term.NNTerm) :=
  if row.2.val = .rat 0 then rows else merge row rows

/-- The table with zero rows dropped and equal values merged, in first-seen
order. -/
def compact [DecidableEq α] (table : Table α) : Table α := ⟨table.weights.foldl keep []⟩

/-- Rows read as the measure of their table pushed along a map. -/
noncomputable def pushed (space : Space β) (function : α → β) (rows : List (α × Term.NNTerm)) :
    Measure space :=
  ((Table.mk rows).map function).toMeasure space

/-- Pushforward commutes with the reading. -/
@[trust_claim] theorem toMeasure_map {source : Space α} {target : Space β} (table : Table α)
    (function : α → β) (measurable : MeasurableMap source target function) :
    (table.map function).toMeasure target = (table.toMeasure source).map function measurable := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact (Measure.map_zero function measurable).symm
      | cons head tail induction =>
          change Measure.add _ (((Table.mk tail).map function).toMeasure target) =
            (Measure.add _ _).map function measurable
          rw [Measure.map_add, Measure.map_smul, Measure.map_dirac, induction]
          rfl

/-- Bind commutes with the reading against a kernel whose fibers the family
of tables reads as. -/
@[trust_claim] theorem toMeasure_bind {source : Space α} {target : Space β} (table : Table α)
    (family : α → Table β) (kernel : Kernel source target)
    (represents : ∀ value, (family value).toMeasure target = kernel value) :
    (table.bind family).toMeasure target = (table.toMeasure source).bind kernel := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact (Measure.zero_bind kernel).symm
      | cons head tail induction =>
          change (((family head.1).scale head.2) + (Table.mk tail).bind family).toMeasure target =
            (Measure.add (Measure.smul (ENNReal.finite head.2.denote)
              (Measure.dirac source head.1)) ((Table.mk tail).toMeasure source)).bind kernel
          rw [toMeasure_add, toMeasure_scale, Measure.add_bind, Measure.smul_bind,
            Measure.dirac_bind, represents, induction]

/-! ### Rows of literal zero weight -/

/-- An expression is null when it is the rational literal zero. -/
def nullTerm : Term.Expression → Bool
  | .rat value => value == 0
  | _ => false

private theorem nullTerm_of_ne {term : Term.Expression} (other : ∀ value, term ≠ .rat value) :
    nullTerm term = false := by
  cases term with
  | rat value => exact absurd rfl (other value)
  | _ => rfl

/-- A product is the literal zero exactly when a factor is: `Expression.product`
folds a literal zero factor to the literal zero, and keeps any other product
apart from it. -/
theorem nullTerm_product (left right : Term.Expression) :
    nullTerm (Term.Expression.product left right) = (nullTerm left || nullTerm right) := by
  by_cases leftRat : ∃ value, left = .rat value
  · obtain ⟨leftValue, rfl⟩ := leftRat
    by_cases rightRat : ∃ value, right = .rat value
    · obtain ⟨rightValue, rfl⟩ := rightRat
      show (leftValue * rightValue == 0) = ((leftValue == 0) || (rightValue == 0))
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Bool.or_eq_true]
      exact Rat.mul_eq_zero
    · have rightOther : ∀ value, right ≠ .rat value := fun value same => rightRat ⟨value, same⟩
      have product : Term.Expression.product (.rat leftValue) right =
          if leftValue = 0 then .rat 0
          else if leftValue = 1 then right
          else .mul (.rat leftValue) right := by
        cases right with
        | rat value => exact absurd rfl (rightOther value)
        | _ => rfl
      rw [product, nullTerm_of_ne rightOther]
      by_cases zero : leftValue = 0
      · simp [zero, nullTerm]
      · by_cases one : leftValue = 1
        · simp [one, nullTerm]
        · simp [zero, one, nullTerm]
  · have leftOther : ∀ value, left ≠ .rat value := fun value same => leftRat ⟨value, same⟩
    rw [nullTerm_of_ne leftOther, Bool.false_or]
    by_cases rightRat : ∃ value, right = .rat value
    · obtain ⟨rightValue, rfl⟩ := rightRat
      have product : Term.Expression.product left (.rat rightValue) =
          if rightValue = 0 then .rat 0
          else if rightValue = 1 then left
          else .mul left (.rat rightValue) := by
        cases left with
        | rat value => exact absurd rfl (leftOther value)
        | _ => rfl
      rw [product]
      by_cases zero : rightValue = 0
      · simp [zero, nullTerm]
      · by_cases one : rightValue = 1
        · simp [one, nullTerm]
        · simp [zero, one, nullTerm]
    · have rightOther : ∀ value, right ≠ .rat value := fun value same => rightRat ⟨value, same⟩
      have product : Term.Expression.product left right = .mul left right := by
        cases left with
        | rat value => exact absurd rfl (leftOther value)
        | _ =>
            cases right with
            | rat value => exact absurd rfl (rightOther value)
            | _ => rfl
      rw [product, nullTerm_of_ne rightOther]
      rfl

/-- A weight is null when it is the rational literal zero: the zero the term
arithmetic folds a literal zero factor to, and the zero `compact` drops. A
weight that names zero without being that literal is not null, and neither is
a weight whose sign is undecided. -/
def isNull (weight : Term.NNTerm) : Bool := nullTerm weight.val.expression

/-- A null weight names zero. -/
theorem denote_of_isNull {weight : Term.NNTerm} (null : isNull weight = true) :
    weight.denote = NNReal.zero := by
  obtain ⟨⟨term, certified⟩, nonnegative⟩ := weight
  cases term with
  | rat value =>
      have zero : value = 0 := by simpa [isNull, nullTerm] using null
      subst zero
      apply NNReal.ext
      exact Construction.Dedekind.ofRat_zero
  | _ => simp [isNull, nullTerm] at null

/-- A product of weights is null exactly when a factor is. -/
theorem isNull_mul (left right : Term.NNTerm) :
    isNull (Term.NNTerm.mul left right) = (isNull left || isNull right) :=
  nullTerm_product left.val.expression right.val.expression

/-- The table without its rows of literal zero weight, in order. Every other
row stays, a row whose weight names zero without being that literal among
them. -/
def prune (table : Table α) : Table α := ⟨table.weights.filter fun row => !isNull row.2⟩

theorem prune_cons_of_isNull {row : α × Term.NNTerm} {rest : List (α × Term.NNTerm)}
    (null : isNull row.2 = true) : (Table.mk (row :: rest)).prune = (Table.mk rest).prune := by
  simp only [prune, List.filter_cons, null, Bool.not_true]
  rfl

theorem prune_cons_of_kept {row : α × Term.NNTerm} {rest : List (α × Term.NNTerm)}
    (kept : isNull row.2 = false) :
    (Table.mk (row :: rest)).prune = ⟨row :: (Table.mk rest).prune.weights⟩ := by
  simp only [prune, List.filter_cons, kept, Bool.not_false]
  rfl

theorem mem_of_mem_prune {table : Table α} {row : α × Term.NNTerm}
    (member : row ∈ table.prune.weights) : row ∈ table.weights :=
  (List.mem_filter.mp member).1

/-- Dropping the rows of null weight keeps the measure. -/
@[trust_claim] theorem toMeasure_prune (space : Space α) (table : Table α) :
    table.prune.toMeasure space = table.toMeasure space := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction =>
          cases null : isNull head.2 with
          | true =>
              have zero : ENNReal.finite head.2.denote = ENNReal.zero := by
                rw [denote_of_isNull null]
                rfl
              rw [prune_cons_of_isNull null, induction]
              change _ = Measure.add (Measure.smul (ENNReal.finite head.2.denote)
                (Measure.dirac space head.1)) ((Table.mk tail).toMeasure space)
              rw [zero, Measure.zero_smul, Measure.zero_add]
          | false =>
              rw [prune_cons_of_kept null]
              change Measure.add _ ((Table.mk tail).prune.toMeasure space) = Measure.add _ _
              rw [induction]
              rfl

/-- A bind over the rows of nonnull weight reads as the bind over all of them. -/
@[trust_claim] theorem toMeasure_bind_prune {source : Space α} {target : Space β} (table : Table α)
    (family : α → Table β) (kernel : Kernel source target)
    (represents : ∀ value, (family value).toMeasure target = kernel value) :
    (table.prune.bind family).toMeasure target = (table.toMeasure source).bind kernel := by
  rw [toMeasure_bind table.prune family kernel represents, toMeasure_prune]

theorem prune_append (left right : Table α) :
    (Table.mk (left.weights ++ right.weights)).prune =
      ⟨left.prune.weights ++ right.prune.weights⟩ := by
  simp only [prune, List.filter_append]

/-- Scaling by a weight that is not null keeps which rows are null. -/
theorem prune_scale_of_kept (factor : Term.NNTerm) (kept : isNull factor = false)
    (table : Table α) : (table.scale factor).prune = table.prune.scale factor := by
  cases table with
  | mk weights =>
      show Table.mk ((weights.map _).filter _) = Table.mk ((weights.filter _).map _)
      rw [List.filter_map]
      congr 1
      apply congrArg (List.map _)
      apply List.filter_congr
      intro row _
      simp only [Function.comp_apply, isNull_mul, kept, Bool.false_or]

/-- Pruning a bind over kept rows prunes each row's table: a composite row is
null exactly when its inner weight is, since the outer weight is not. -/
theorem prune_bind_prune (table : Table α) (kernel : α → Table β) :
    (table.prune.bind kernel).prune = table.prune.bind fun value => (kernel value).prune := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction =>
          cases null : isNull head.2 with
          | true =>
              rw [prune_cons_of_isNull null]
              exact induction
          | false =>
              rw [prune_cons_of_kept null]
              change (Table.mk (((kernel head.1).scale head.2).weights ++
                  ((Table.mk tail).prune.bind kernel).weights)).prune =
                Table.mk ((((kernel head.1).prune).scale head.2).weights ++
                  ((Table.mk tail).prune.bind fun value => (kernel value).prune).weights)
              rw [prune_append, prune_scale_of_kept head.2 null, induction]

/-! ### Rows equal up to dropped zero rows -/

/-- `Pruned out raw`: `out` is `raw` with some rows whose weight names zero
removed, in order, and every other row kept as it is. -/
inductive Pruned : List (α × Term.NNTerm) → List (α × Term.NNTerm) → Prop
  | nil : Pruned [] []
  | keep (row : α × Term.NNTerm) {out raw : List (α × Term.NNTerm)} :
      Pruned out raw → Pruned (row :: out) (row :: raw)
  | drop (row : α × Term.NNTerm) {out raw : List (α × Term.NNTerm)} (zero : row.2.denote = NNReal.zero) :
      Pruned out raw → Pruned out (row :: raw)

namespace Pruned

theorem refl : (rows : List (α × Term.NNTerm)) → Pruned rows rows
  | [] => .nil
  | row :: rest => .keep row (refl rest)

theorem trans {first second third : List (α × Term.NNTerm)} (left : Pruned first second)
    (right : Pruned second third) : Pruned first third := by
  induction right generalizing first with
  | nil => exact left
  | keep row _ induction =>
      cases left with
      | keep _ left => exact .keep row (induction left)
      | drop _ zero left => exact .drop row zero (induction left)
  | drop row zero _ induction => exact .drop row zero (induction left)

theorem append {first second third fourth : List (α × Term.NNTerm)} (left : Pruned first second)
    (right : Pruned third fourth) : Pruned (first ++ third) (second ++ fourth) := by
  induction left with
  | nil => exact right
  | keep row _ induction => exact .keep row induction
  | drop row zero _ induction => exact .drop row zero induction

/-- Rows whose weights all name zero can be dropped in front. -/
theorem zeros {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw) :
    (rows : List (α × Term.NNTerm)) →
      (∀ row ∈ rows, row.2.denote = NNReal.zero) →
      Pruned out (rows ++ raw)
  | [], _ => pruned
  | row :: rest, zero =>
      .drop row (zero row (List.Mem.head _))
        (zeros pruned rest fun other member => zero other (List.Mem.tail _ member))

/-- Every row of a pruning is a row of what it prunes. -/
theorem mem {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw) {row : α × Term.NNTerm}
    (member : row ∈ out) : row ∈ raw := by
  induction pruned with
  | nil => exact member
  | keep head _ induction =>
      cases member with
      | head => exact List.Mem.head _
      | tail _ member => exact List.Mem.tail _ (induction member)
  | drop head _ _ induction => exact List.Mem.tail _ (induction member)

theorem map {γ : Type} {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw)
    (function : α → γ) :
    Pruned ((Table.mk out).map function).weights ((Table.mk raw).map function).weights := by
  induction pruned with
  | nil => exact .nil
  | keep row _ induction => exact .keep _ induction
  | drop row zero _ induction => exact .drop _ zero induction

/-- A pruning reads as the measure of what it prunes. -/
@[trust_claim] theorem toMeasure (space : Space α) {out raw : List (α × Term.NNTerm)}
    (pruned : Pruned out raw) :
    (Table.mk out).toMeasure space = (Table.mk raw).toMeasure space := by
  induction pruned with
  | nil => rfl
  | keep row _ induction =>
      change Measure.add _ ((Table.mk _).toMeasure space) =
        Measure.add _ ((Table.mk _).toMeasure space)
      rw [induction]
  | drop row zero _ induction =>
      have nothing : ENNReal.finite row.2.denote = ENNReal.zero := by
        rw [zero]
        rfl
      change _ = Measure.add (Measure.smul (ENNReal.finite row.2.denote)
        (Measure.dirac space row.1)) ((Table.mk _).toMeasure space)
      rw [nothing, Measure.zero_smul, Measure.zero_add, induction]

/-- A bind over a pruning prunes the bind over what it prunes. -/
theorem bind_raw {γ : Type} {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw)
    (kernel : α → Table γ) :
    Pruned ((Table.mk out).bind kernel).weights ((Table.mk raw).bind kernel).weights := by
  induction pruned with
  | nil => exact .nil
  | keep row _ induction => exact append (refl _) induction
  | drop row zero _ induction =>
      refine zeros induction ((kernel row.1).scale row.2).weights fun scaled member => ?_
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      show (Term.NNTerm.mul row.2 entry.2).denote = NNReal.zero
      rw [Term.NNTerm.denote_mul, zero, NNReal.zero_mul]

/-- The table of literal zero rows dropped prunes the table. -/
theorem prune_pruned (table : Table α) : Pruned table.prune.weights table.weights := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact .nil
      | cons head tail induction =>
          cases null : isNull head.2 with
          | true =>
              rw [prune_cons_of_isNull null]
              exact .drop head (denote_of_isNull null) induction
          | false =>
              rw [prune_cons_of_kept null]
              exact .keep head induction

/-- Scaling keeps a pruning: a dropped row names zero after any factor. -/
theorem scale {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw) (factor : Term.NNTerm) :
    Pruned ((Table.mk out).scale factor).weights ((Table.mk raw).scale factor).weights := by
  induction pruned with
  | nil => exact .nil
  | keep row _ induction => exact .keep _ induction
  | drop row zero _ induction =>
      refine .drop _ ?_ induction
      show (Term.NNTerm.mul factor row.2).denote = NNReal.zero
      rw [Term.NNTerm.denote_mul, zero, NNReal.mul_comm, NNReal.zero_mul]

/-- A pruning keeps the total. -/
theorem total {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw) :
    (Table.mk out).total.denote = (Table.mk raw).total.denote := by
  induction pruned with
  | nil => rfl
  | keep row _ induction =>
      show (Term.NNTerm.add row.2 (Table.mk _).total).denote =
        (Term.NNTerm.add row.2 (Table.mk _).total).denote
      rw [Term.NNTerm.denote_add, Term.NNTerm.denote_add, induction]
  | drop row zero _ induction =>
      show _ = (Term.NNTerm.add row.2 (Table.mk _).total).denote
      rw [Term.NNTerm.denote_add, zero, NNReal.zero_add, induction]

/-- Division keeps a pruning: a dropped row names zero after any divisor. -/
theorem divide {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw)
    (divisor : Term.PosTerm) :
    Pruned ((Table.mk out).divide divisor).weights ((Table.mk raw).divide divisor).weights := by
  induction pruned with
  | nil => exact .nil
  | keep row _ induction => exact .keep _ induction
  | drop row zero _ induction =>
      refine .drop _ ?_ induction
      show (Term.NNTerm.div row.2 divisor).denote = NNReal.zero
      rw [Term.NNTerm.denote_div, zero, NNReal.zero_div]

/-- Dropping the literal zero rows on both sides keeps a pruning. -/
theorem prune {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw) :
    Pruned (Table.mk out).prune.weights (Table.mk raw).prune.weights := by
  induction pruned with
  | nil => exact .nil
  | keep row _ induction =>
      cases null : isNull row.2 with
      | true => rw [prune_cons_of_isNull null, prune_cons_of_isNull null]; exact induction
      | false => rw [prune_cons_of_kept null, prune_cons_of_kept null]; exact .keep row induction
  | drop row zero _ induction =>
      cases null : isNull row.2 with
      | true => rw [prune_cons_of_isNull null]; exact induction
      | false => rw [prune_cons_of_kept null]; exact .drop row zero induction

/-- A bind over the kept rows of a pruning prunes the bind over what it
prunes. -/
theorem bind {γ : Type} {out raw : List (α × Term.NNTerm)} (pruned : Pruned out raw)
    (kernel : α → Table γ) :
    Pruned ((Table.mk out).prune.bind kernel).weights ((Table.mk raw).bind kernel).weights :=
  (bind_raw (prune_pruned (Table.mk out)) kernel).trans (bind_raw pruned kernel)

end Pruned

theorem map_add {γ : Type} (function : α → γ) (left right : Table α) :
    (left + right).map function = left.map function + right.map function := by
  cases left
  cases right
  exact congrArg Table.mk List.map_append

theorem map_scale {γ : Type} (function : α → γ) (factor : Term.NNTerm) (table : Table α) :
    (table.scale factor).map function = (table.map function).scale factor := by
  cases table
  exact congrArg Table.mk (by simp only [scale, map, List.map_map]; rfl)

theorem total_map {γ : Type} (function : α → γ) (table : Table α) :
    (table.map function).total = table.total := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction => exact congrArg (Term.NNTerm.add head.2) induction

theorem map_divide {γ : Type} (function : α → γ) (table : Table α) (divisor : Term.PosTerm) :
    (table.divide divisor).map function = (table.map function).divide divisor := by
  cases table
  exact congrArg Table.mk (by simp only [divide, map, List.map_map]; rfl)

/-- Normalizing commutes with a pushforward, which keeps the total. -/
@[trust_claim] theorem normalize?_map {γ : Type} (function : α → γ) (table : Table α) :
    (table.map function).normalize? = table.normalize?.map (Table.map function) := by
  unfold normalize?
  split
  · rename_i decided
    have same : table.total.positive? = some true := total_map function table ▸ decided
    split
    · exact congrArg some
        ((congrArg (Table.divide (table.map function))
            (Subtype.ext
              (congrArg (fun total : Term.NNTerm => total.val) (total_map function table)))).trans
          (map_divide function table _).symm)
    · rename_i other
      exact absurd same other
  · rename_i undecided
    split
    · rename_i decided
      exact absurd (total_map function table ▸ decided) undecided
    · rfl

/-- Bind followed by a pushforward reads as the bind of the pushed source
against a kernel that agrees with the family at the source's rows. Rows the
source does not list constrain nothing. -/
@[trust_claim] theorem toMeasure_bind_of_rows {γ δ : Type} {source : Space β} {target : Space δ}
    (table : Table α) (embedding : α → β) (family : α → Table γ) (outer : γ → δ)
    (kernel : Kernel source target)
    (represents : ∀ row ∈ table.weights,
      ((family row.1).map outer).toMeasure target = kernel (embedding row.1)) :
    ((table.bind family).map outer).toMeasure target =
      ((table.map embedding).toMeasure source).bind kernel := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact (Measure.zero_bind kernel).symm
      | cons head tail induction =>
          have rest := induction fun row member => represents row (List.mem_cons_of_mem _ member)
          change ((((family head.1).scale head.2) + (Table.mk tail).bind family).map outer).toMeasure
              target =
            (Measure.add (Measure.smul (ENNReal.finite head.2.denote)
              (Measure.dirac source (embedding head.1)))
              (((Table.mk tail).map embedding).toMeasure source)).bind kernel
          rw [map_add, map_scale, toMeasure_add, toMeasure_scale, Measure.add_bind,
            Measure.smul_bind, Measure.dirac_bind, represents head (List.Mem.head _), rest]

/-- A table whose total is positive reads as a normalizable measure. -/
theorem toMeasure_isNormalizable (space : Space α) (table : Table α)
    (positive : Construction.Dedekind.lt Construction.Dedekind.zero table.total.val.denote) :
    Measure.IsNormalizable (table.toMeasure space) where
  finite := table.toMeasure_isFinite space
  nonzero := by
    rw [toMeasure_univ]
    intro vanished
    have real : table.total.val.denote = Construction.Dedekind.zero :=
      congrArg NNReal.toReal (ENNReal.finite_injective vanished)
    rw [real] at positive
    exact Construction.Dedekind.lt_irrefl _ positive

/-- A table divided by its positive total reads as its normalized measure. -/
@[trust_claim] theorem toMeasure_divide_total (space : Space α) (table : Table α)
    (positive : Construction.Dedekind.lt Construction.Dedekind.zero table.total.val.denote) :
    (table.divide ⟨table.total.val, positive⟩).toMeasure space =
      Measure.normalize (table.toMeasure space)
        (table.toMeasure_isNormalizable space positive) := by
  have nonzero : table.total.denote ≠ NNReal.zero := by
    intro vanished
    have real : table.total.val.denote = Construction.Dedekind.zero :=
      congrArg NNReal.toReal vanished
    rw [real] at positive
    exact Construction.Dedekind.lt_irrefl _ positive
  symm
  apply Measure.normalize_eq_of_smul_eq
  rw [toMeasure_divide, toMeasure_univ, Measure.smul_smul, ENNReal.finite_mul_finite,
    show (Term.PosTerm.toNNTerm ⟨table.total.val, positive⟩).denote = table.total.denote from rfl,
    NNReal.mul_div_cancel _ nonzero]
  exact Measure.one_smul _

/-- A normalization the evaluator answers is the division by a total it
decided positive. -/
theorem normalize?_spec {table normalized : Table α} (found : table.normalize? = some normalized) :
    ∃ positive : Construction.Dedekind.lt Construction.Dedekind.zero table.total.val.denote,
      normalized = table.divide ⟨table.total.val, positive⟩ := by
  unfold normalize? at found
  split at found
  · cases found
    exact ⟨_, rfl⟩
  · cases found

/-- A normalization the evaluator answers reads as the normalized measure. -/
@[trust_claim] theorem toMeasure_normalize? (space : Space α) {table normalized : Table α}
    (found : table.normalize? = some normalized) :
    normalized.toMeasure space =
      Measure.normalize (table.toMeasure space)
        (table.toMeasure_isNormalizable space
          (let ⟨positive, _⟩ := normalize?_spec found; positive)) := by
  obtain ⟨positive, equal⟩ := normalize?_spec found
  subst equal
  exact toMeasure_divide_total space table positive

/-- A rational table read as terms names the measure the rational table names. -/
@[trust_claim] theorem toMeasure_ofFinite (space : Space α) (measure : FiniteMeasure α) :
    (ofFinite measure).toMeasure space = measure.toMeasure space := by
  cases measure with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction =>
          change Measure.add (Measure.smul (ENNReal.finite (Term.NNTerm.ofNNRat head.2).denote)
              (Measure.dirac space head.1)) ((ofFinite (FiniteMeasure.mk tail)).toMeasure space) =
            Measure.add (Measure.smul head.2.toENNReal (Measure.dirac space head.1))
              ((FiniteMeasure.mk tail).toMeasure space)
          rw [induction, Term.NNTerm.denote_ofNNRat]
          rfl

/-! ### The rational view -/

/-- The table's rows with each weight read as the nonnegative rational it is,
where every weight is a rational literal. -/
def rationalRows? : List (α × Term.NNTerm) → Option (List (α × NNRat))
  | [] => some []
  | row :: rest =>
      match row.2.rational?, rationalRows? rest with
      | some weight, some tail => some ((row.1, weight) :: tail)
      | _, _ => none

/-- A table whose every weight is a rational literal, read as the rational
table it is. A table with any other weight has no rational view. -/
def rational? (table : Table α) : Option (FiniteMeasure α) :=
  (rationalRows? table.weights).map FiniteMeasure.mk

private theorem rationalRows?_spec :
    (rows : List (α × Term.NNTerm)) →
      {rational : List (α × NNRat)} →
      rationalRows? rows = some rational →
      rows = rational.map fun entry => (entry.1, Term.NNTerm.ofNNRat entry.2)
  | [], _, found => by cases found; rfl
  | row :: rest, rational, found => by
      unfold rationalRows? at found
      split at found
      · rename_i weight tail weightFound tailFound
        cases found
        rw [List.map_cons, ← Term.NNTerm.rational?_spec weightFound,
          ← rationalRows?_spec rest tailFound]
      · cases found

/-- A table with a rational view is that rational table read as terms. -/
@[trust_claim] theorem rational?_spec {table : Table α} {measure : FiniteMeasure α}
    (found : table.rational? = some measure) : table = ofFinite measure := by
  cases table with
  | mk weights =>
      simp only [rational?, Option.map_eq_some_iff] at found
      obtain ⟨rows, rowsFound, rfl⟩ := found
      exact congrArg Table.mk (rationalRows?_spec weights rowsFound)

private theorem rationalRows?_ofFinite :
    (rows : List (α × NNRat)) →
      rationalRows? (rows.map fun entry => (entry.1, Term.NNTerm.ofNNRat entry.2)) = some rows
  | [] => by simp only [List.map_nil]; rfl
  | row :: rest => by
      rw [List.map_cons]
      unfold rationalRows?
      rw [Term.NNTerm.rational?_ofNNRat, rationalRows?_ofFinite rest]

/-- Reading a rational table as terms commutes with pushforward. -/
@[trust_claim] theorem ofFinite_map {γ : Type} (function : α → γ) (measure : FiniteMeasure α) :
    (ofFinite measure).map function = ofFinite (measure.map function) := by
  cases measure with
  | mk weights =>
      induction weights with
      | nil => rfl
      | cons head tail induction =>
          have tailEqual := congrArg Table.weights induction
          exact congrArg Table.mk (congrArg (List.cons _) tailEqual)

end Table

end RePPL.Ch.Exact

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
