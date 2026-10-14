import Problib.Probability.Finite.Interpretation
import RePPL.Ch.Finite.Term
import Trust.Claim

/-! # Finite tables with exact weights

A table is a finite measure the evaluator computes: a list of values, each
weighted by a nonnegative term. It is Problib's `FiniteMeasure` with exact
real weights in place of nonnegative rationals, and its operations are the
same list operations. A table whose weights are rational literals therefore
computes the weights `FiniteMeasure` computes, and `ofFinite` reads a rational
table as a table of terms without changing its measure.

`toMeasure` reads a table as the sum of its weighted Dirac measures, each
weight read as the nonnegative real it names. Addition, scaling, division,
pushforward and bind commute with that reading by the proofs Problib gives
for rational tables.

`normalize?` divides every weight by the total. It answers only when `lt?`
decides that the total is positive, and refuses otherwise, so a total of zero
and a total whose sign the representation cannot decide both refuse.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib.Measure Problib.Real Problib.Probability

universe u v

/-- A finite measure with exact nonnegative weights. -/
structure Table (α : Type u) where
  weights : List (α × NNTerm)

namespace Table

variable {α : Type u} {β : Type v}

/-- The empty table. -/
def zero : Table α := ⟨[]⟩

instance : Zero (Table α) := ⟨zero⟩

/-- The unit mass at a value. -/
def dirac (value : α) : Table α := ⟨[(value, NNTerm.one)]⟩

/-- The sum of two tables. -/
def add (left right : Table α) : Table α := ⟨left.weights ++ right.weights⟩

instance : Add (Table α) := ⟨add⟩

/-- Multiply every weight by a factor on the left. -/
def scale (factor : NNTerm) (table : Table α) : Table α :=
  ⟨table.weights.map fun entry => (entry.1, NNTerm.mul factor entry.2)⟩

/-- Divide every weight by a divisor. -/
def divide (table : Table α) (divisor : NNTerm) : Table α :=
  ⟨table.weights.map fun entry => (entry.1, NNTerm.div entry.2 divisor)⟩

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
def total (table : Table α) : NNTerm :=
  table.weights.foldr (fun entry rest => NNTerm.add entry.2 rest) NNTerm.zero

/-- Divide by the total when the total is decided positive. A total that is
zero, or whose sign the representation does not decide, refuses. -/
def normalize? (table : Table α) : Option (Table α) :=
  match table.total.positive? with
  | some true => some (table.divide table.total)
  | _ => none

/-- A rational table read as a table of terms. -/
def ofFinite (measure : FiniteMeasure α) : Table α :=
  ⟨measure.weights.map fun entry => (entry.1, NNTerm.ofNNRat entry.2)⟩

/-! ### The measure a table names -/

/-- A table read as the sum of its weighted Dirac measures. -/
noncomputable def toMeasure (space : Space α) (table : Table α) : Measure space :=
  table.weights.foldr (fun entry rest => Measure.add
    (Measure.smul (ENNReal.finite entry.2.denote) (Measure.dirac space entry.1)) rest)
    (Measure.zero space)

theorem toMeasure_zero (space : Space α) :
    (0 : Table α).toMeasure space = Measure.zero space := rfl

theorem toMeasure_cons (space : Space α) (value : α) (weight : NNTerm)
    (rest : List (α × NNTerm)) :
    (Table.mk ((value, weight) :: rest)).toMeasure space =
      Measure.add (Measure.smul (ENNReal.finite weight.denote) (Measure.dirac space value))
        ((Table.mk rest).toMeasure space) := rfl

private theorem finite_one : ENNReal.finite NNTerm.one.denote = ENNReal.one :=
  congrArg ENNReal.finite NNTerm.denote_one

theorem finite_add (left right : NNTerm) :
    ENNReal.finite (NNTerm.add left right).denote =
      ENNReal.add (ENNReal.finite left.denote) (ENNReal.finite right.denote) :=
  congrArg ENNReal.finite (NNTerm.denote_add left right)

private theorem finite_mul (factor weight : NNTerm) :
    ENNReal.finite (NNTerm.mul factor weight).denote =
      ENNReal.mul (ENNReal.finite factor.denote) (ENNReal.finite weight.denote) :=
  (congrArg ENNReal.finite (NNTerm.denote_mul factor weight)).trans
    (ENNReal.finite_mul_finite _ _).symm

private theorem finite_div (weight divisor : NNTerm) :
    ENNReal.finite (NNTerm.div weight divisor).denote =
      ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one divisor.denote))
        (ENNReal.finite weight.denote) := by
  rw [ENNReal.finite_mul_finite]
  apply congrArg ENNReal.finite
  apply NNReal.ext
  change Term.denote (Term.quotient weight.val divisor.val) =
    Construction.Dedekind.mul
      (Construction.Dedekind.div Construction.Dedekind.one divisor.val.denote)
      weight.val.denote
  rw [Term.denote_quotient, Construction.Dedekind.div_eq_mul_inverse,
    Construction.Dedekind.div_eq_mul_inverse, Construction.Dedekind.one_mul,
    Construction.Dedekind.mul_comm]

/-- The unit mass reads as the Dirac measure. -/
@[trust_claim] theorem toMeasure_dirac (space : Space α) (value : α) :
    (dirac value).toMeasure space = Measure.dirac space value := by
  change Measure.add (Measure.smul (ENNReal.finite NNTerm.one.denote)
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
@[trust_claim] theorem toMeasure_scale (space : Space α) (factor : NNTerm) (table : Table α) :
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
      change Measure.add (Measure.smul (ENNReal.finite (NNTerm.mul factor head.2).denote)
          (Measure.dirac space head.1)) (((Table.mk tail).scale factor).toMeasure space) =
        Measure.smul (ENNReal.finite factor.denote) (Measure.add
          (Measure.smul (ENNReal.finite head.2.denote) (Measure.dirac space head.1))
          ((Table.mk tail).toMeasure space))
      rw [Measure.smul_add, finite_mul, induction, Measure.smul_smul]

/-- A table divided by a term reads as its measure scaled by the reciprocal. -/
@[trust_claim] theorem toMeasure_divide (space : Space α) (table : Table α) (divisor : NNTerm) :
    (table.divide divisor).toMeasure space =
      Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.denote))
        (table.toMeasure space) := by
  cases table with
  | mk weights =>
    induction weights with
    | nil =>
      change Measure.zero space =
        Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.denote))
          (Measure.zero space)
      apply Measure.ext
      intro set measurable
      rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
    | cons head tail induction =>
      change Measure.add (Measure.smul (ENNReal.finite (NNTerm.div head.2 divisor).denote)
          (Measure.dirac space head.1)) (((Table.mk tail).divide divisor).toMeasure space) =
        Measure.smul (ENNReal.finite (NNReal.div NNReal.one divisor.denote)) (Measure.add
          (Measure.smul (ENNReal.finite head.2.denote) (Measure.dirac space head.1))
          ((Table.mk tail).toMeasure space))
      rw [Measure.smul_add, finite_div, induction, Measure.smul_smul]

/-- The mass of the whole space is the total weight. -/
@[trust_claim] theorem toMeasure_univ (space : Space α) (table : Table α) :
    table.toMeasure space Set.univ = ENNReal.finite table.total.denote := by
  cases table with
  | mk weights =>
    induction weights with
    | nil => exact (Measure.zero_apply _).trans (congrArg ENNReal.finite NNTerm.denote_zero).symm
    | cons head tail induction =>
      change Measure.add (Measure.smul (ENNReal.finite head.2.denote)
          (Measure.dirac space head.1)) ((Table.mk tail).toMeasure space) Set.univ =
        ENNReal.finite (NNTerm.add head.2 (Table.mk tail).total).denote
      rw [Measure.add_apply_measurable _ _ space.univ,
        Measure.smul_apply_measurable _ _ space.univ, Measure.dirac_apply_univ,
        ENNReal.mul_one, induction, finite_add]

/-- Every table reads as a finite measure. -/
theorem toMeasure_isFinite (space : Space α) (table : Table α) :
    Measure.IsFinite (table.toMeasure space) := by
  constructor
  rw [toMeasure_univ]
  exact True.intro

/-! ### Compaction -/

/-- A scale by a sum of factors is the sum of the scales. -/
theorem smul_add_factor (space : Space α) (first second : ENNReal) (measure : Measure space) :
    Measure.smul (ENNReal.add first second) measure =
      Measure.add (Measure.smul first measure) (Measure.smul second measure) := by
  apply Measure.ext
  intro set measurable
  rw [Measure.smul_apply_measurable _ _ measurable, Measure.add_apply_measurable _ _ measurable,
    Measure.smul_apply_measurable _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    ENNReal.mul_comm, ENNReal.mul_add, ENNReal.mul_comm (measure set),
    ENNReal.mul_comm (measure set)]

/-- Add a row's weight to the row holding its value, or append the row. -/
def merge [DecidableEq α] (row : α × NNTerm) : List (α × NNTerm) → List (α × NNTerm)
  | [] => [row]
  | head :: rest =>
      if head.1 = row.1 then (head.1, NNTerm.add head.2 row.2) :: rest else head :: merge row rest

/-- Drop a row whose weight is the rational zero, and merge the others. -/
def keep [DecidableEq α] (rows : List (α × NNTerm)) (row : α × NNTerm) : List (α × NNTerm) :=
  if row.2.val = .rat 0 then rows else merge row rows

/-- The table with zero rows dropped and equal values merged, in first-seen
order. -/
def compact [DecidableEq α] (table : Table α) : Table α :=
  ⟨table.weights.foldl keep []⟩

/-- Rows read as the measure of their table pushed along a map. -/
noncomputable def pushed (space : Space β) (function : α → β) (rows : List (α × NNTerm)) :
    Measure space :=
  ((Table.mk rows).map function).toMeasure space

theorem pushed_single (space : Space β) (function : α → β) (row : α × NNTerm) :
    pushed space function [row] =
      Measure.smul (ENNReal.finite row.2.denote) (Measure.dirac space (function row.1)) :=
  Measure.add_zero _

/-- Merging a row adds its weighted Dirac measure. -/
theorem pushed_merge [DecidableEq α] (space : Space β) (function : α → β) (row : α × NNTerm) :
    (rows : List (α × NNTerm)) →
      pushed space function (merge row rows) =
        Measure.add (pushed space function rows) (pushed space function [row])
  | [] => (Measure.zero_add _).symm
  | head :: rest => by
      simp only [merge]
      split
      · rename_i same
        rw [pushed_single]
        show Measure.add (Measure.smul (ENNReal.finite (NNTerm.add head.2 row.2).denote)
            (Measure.dirac space (function head.1))) (pushed space function rest) =
          Measure.add (Measure.add (Measure.smul (ENNReal.finite head.2.denote)
            (Measure.dirac space (function head.1))) (pushed space function rest))
            (Measure.smul (ENNReal.finite row.2.denote) (Measure.dirac space (function row.1)))
        rw [finite_add, smul_add_factor, same, Measure.add_assoc, Measure.add_assoc,
          Measure.add_comm (pushed space function rest)]
      · show Measure.add _ (pushed space function (merge row rest)) =
          Measure.add (Measure.add _ _) _
        rw [pushed_merge space function row rest, Measure.add_assoc]
        rfl

/-- Keeping rows one at a time adds their measures. -/
theorem pushed_foldl [DecidableEq α] (space : Space β) (function : α → β) :
    (rows accumulated : List (α × NNTerm)) →
      pushed space function (rows.foldl keep accumulated) =
        Measure.add (pushed space function accumulated) (pushed space function rows)
  | [], _ => (Measure.add_zero _).symm
  | row :: rest, accumulated => by
      rw [List.foldl_cons, pushed_foldl space function rest, keep]
      split
      · rename_i zero
        have nothing : row.2.denote = NNReal.zero :=
          (congrArg NNTerm.denote (Subtype.ext zero : row.2 = NNTerm.zero)).trans
            NNTerm.denote_zero
        show _ = Measure.add _ (Measure.add (Measure.smul (ENNReal.finite row.2.denote) _) _)
        rw [nothing]
        change _ = Measure.add _ (Measure.add (Measure.smul ENNReal.zero _) _)
        rw [Measure.zero_smul, Measure.zero_add]
        rfl
      · rw [pushed_merge, pushed_single, Measure.add_assoc]
        rfl

/-- Compaction keeps the measure a table pushes forward. -/
@[trust_claim] theorem toMeasure_map_compact [DecidableEq α] (space : Space β) (function : α → β)
    (table : Table α) :
    (table.compact.map function).toMeasure space = (table.map function).toMeasure space :=
  (pushed_foldl space function table.weights []).trans (Measure.zero_add _)

/-- Pushforward commutes with the reading. -/
@[trust_claim] theorem toMeasure_map {source : Space α} {target : Space β}
    (table : Table α) (function : α → β) (measurable : MeasurableMap source target function) :
    (table.map function).toMeasure target =
      (table.toMeasure source).map function measurable := by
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
@[trust_claim] theorem toMeasure_bind {source : Space α} {target : Space β}
    (table : Table α) (family : α → Table β) (kernel : Kernel source target)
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

theorem map_add {γ : Type} (function : α → γ) (left right : Table α) :
    (left + right).map function = left.map function + right.map function := by
  cases left
  cases right
  exact congrArg Table.mk List.map_append

theorem map_scale {γ : Type} (function : α → γ) (factor : NNTerm) (table : Table α) :
    (table.scale factor).map function = (table.map function).scale factor := by
  cases table
  exact congrArg Table.mk (by simp only [scale, map, List.map_map]; rfl)

theorem total_map {γ : Type} (function : α → γ) (table : Table α) :
    (table.map function).total = table.total := by
  cases table with
  | mk weights =>
    induction weights with
    | nil => rfl
    | cons head tail induction => exact congrArg (NNTerm.add head.2) induction

theorem map_divide {γ : Type} (function : α → γ) (table : Table α) (divisor : NNTerm) :
    (table.divide divisor).map function = (table.map function).divide divisor := by
  cases table
  exact congrArg Table.mk (by simp only [divide, map, List.map_map]; rfl)

/-- Normalizing commutes with a pushforward, which keeps the total. -/
@[trust_claim] theorem normalize?_map {γ : Type} (function : α → γ) (table : Table α) :
    (table.map function).normalize? = table.normalize?.map (Table.map function) := by
  unfold normalize?
  rw [total_map]
  cases table.total.positive? with
  | none => rfl
  | some decided =>
    cases decided with
    | false => rfl
    | true => exact congrArg some (map_divide function table table.total).symm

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
    (table.divide table.total).toMeasure space =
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
    NNReal.mul_div_cancel _ nonzero]
  exact Measure.one_smul _

/-- A normalization the evaluator answers is the division by a total it
decided positive. -/
theorem normalize?_spec {table normalized : Table α} (found : table.normalize? = some normalized) :
    Construction.Dedekind.lt Construction.Dedekind.zero table.total.val.denote ∧
      normalized = table.divide table.total := by
  unfold normalize? at found
  split at found
  · rename_i decided
    cases found
    exact ⟨(NNTerm.positive?_sound decided).mp rfl, rfl⟩
  · cases found

/-- A normalization the evaluator answers reads as the normalized measure. -/
@[trust_claim] theorem toMeasure_normalize? (space : Space α) {table normalized : Table α}
    (found : table.normalize? = some normalized) :
    normalized.toMeasure space =
      Measure.normalize (table.toMeasure space)
        (table.toMeasure_isNormalizable space (normalize?_spec found).1) := by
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
      change Measure.add (Measure.smul (ENNReal.finite (NNTerm.ofNNRat head.2).denote)
          (Measure.dirac space head.1)) ((ofFinite (FiniteMeasure.mk tail)).toMeasure space) =
        Measure.add (Measure.smul head.2.toENNReal (Measure.dirac space head.1))
          ((FiniteMeasure.mk tail).toMeasure space)
      rw [induction, NNTerm.denote_ofNNRat]
      rfl

/-! ### The rational view -/

/-- The table's rows with each weight read as the nonnegative rational it is,
where every weight is a rational literal. -/
def rationalRows? : List (α × NNTerm) → Option (List (α × NNRat))
  | [] => some []
  | row :: rest =>
      match row.2.rational?, rationalRows? rest with
      | some weight, some tail => some ((row.1, weight) :: tail)
      | _, _ => none

/-- A table whose every weight is a rational literal, read as the rational
table it is. A table with any other weight has no rational view. -/
def rational? (table : Table α) : Option (FiniteMeasure α) :=
  (rationalRows? table.weights).map FiniteMeasure.mk

private theorem rationalRows?_spec : (rows : List (α × NNTerm)) → {rational : List (α × NNRat)} →
    rationalRows? rows = some rational →
      rows = rational.map fun entry => (entry.1, NNTerm.ofNNRat entry.2)
  | [], _, found => by cases found; rfl
  | row :: rest, rational, found => by
      unfold rationalRows? at found
      split at found
      · rename_i weight tail weightFound tailFound
        cases found
        rw [List.map_cons, ← NNTerm.rational?_spec weightFound, ← rationalRows?_spec rest tailFound]
      · cases found

/-- A table with a rational view is that rational table read as terms. -/
@[trust_claim] theorem rational?_spec {table : Table α} {measure : FiniteMeasure α}
    (found : table.rational? = some measure) : table = ofFinite measure := by
  cases table with
  | mk weights =>
    simp only [rational?, Option.map_eq_some_iff] at found
    obtain ⟨rows, rowsFound, rfl⟩ := found
    exact congrArg Table.mk (rationalRows?_spec weights rowsFound)

private theorem rationalRows?_ofFinite : (rows : List (α × NNRat)) →
    rationalRows? (rows.map fun entry => (entry.1, NNTerm.ofNNRat entry.2)) = some rows
  | [] => by simp only [List.map_nil]; rfl
  | row :: rest => by
      rw [List.map_cons]
      unfold rationalRows?
      rw [NNTerm.rational?_ofNNRat, rationalRows?_ofFinite rest]

/-- A rational table read as terms has itself as its rational view. -/
theorem rational?_ofFinite (measure : FiniteMeasure α) :
    (ofFinite measure).rational? = some measure := by
  cases measure with
  | mk rows =>
    show (rationalRows? (rows.map fun entry => (entry.1, NNTerm.ofNNRat entry.2))).map
      FiniteMeasure.mk = _
    rw [rationalRows?_ofFinite rows]
    rfl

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

end RePPL.Ch.Finite
