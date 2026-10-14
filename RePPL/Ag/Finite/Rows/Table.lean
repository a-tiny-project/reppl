import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Symbolic rows over an outer context.

A finite block whose choices do not depend on a real number in a continuous way
is, at each value of its outer context, a finite sum of weighted point masses.
A row names one term of that sum as Church syntax over the context: a pure
outcome and a pure nonnegative weight. Parameter arithmetic stays inside the
syntax, so one table states the block's measure at every context value,
including interval parameters that no finite enumeration reaches.

`RowsFor source table` is that statement: every derived meaning of the source
is, at every input, the sum of its rows' weighted point masses. A table is
never empty, so a block of mass zero still has rows, each of weight zero. -/

set_option autoImplicit false

namespace RePPL.Ag.Rows

open RePPL.Ch RePPL.Ch.Semantics Problib.Measure Problib.Real

/-- One row: a pure outcome and a pure nonnegative weight over the context. -/
structure Row (context : Ctx) (ty : Ty) where
  outcome : context ⊢ ty
  weight : context ⊢ ℝ≥0
  outcomePure : Pure outcome
  weightPure : Pure weight

/-- A nonempty list of rows. -/
structure Table (context : Ctx) (ty : Ty) where
  rows : List (Row context ty)
  nonempty : rows ≠ []

namespace Row

variable {context : Ctx} {ty : Ty}

/-- The row's weighted point mass at one input. -/
noncomputable def measure (result : FirstOrder ty) (row : Row context ty)
    (input : Env base context) : Measure result.space :=
  Measure.smul (ENNReal.finite (row.weight.eval base row.weightPure input))
    (Measure.dirac result.space (row.outcome.eval base row.outcomePure input))

end Row

/-- The table's measure at one input: the sum of its rows' point masses. -/
noncomputable def Table.measure {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    (table : Table context ty) (input : Env base context) : Measure result.space :=
  Measure.listSum (table.rows.map fun row => row.measure result input)

/-- The row relation: every derived meaning of the source is, at every input,
the sum of the table's weighted point masses. -/
@[trust_claim] def RowsFor {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (source : Code context grade ty) (table : Table context ty) : Prop :=
  ∀ meaning : Meaning environment result grade, Derivation source meaning →
    ∀ input, meaning.kernel input = table.measure result input

/-! ### Sums of measures -/

section Sums

variable {α β : Type} {space : Space α} {target : Space β}

@[trust_claim] theorem listSum_append (left right : List (Measure space)) :
    Measure.listSum (left ++ right) =
      Measure.add (Measure.listSum left) (Measure.listSum right) := by
  induction left with
  | nil => exact (Measure.zero_add _).symm
  | cons measure rest induction =>
      change Measure.add measure (Measure.listSum (rest ++ right)) = _
      rw [induction]
      exact (Measure.add_assoc _ _ _).symm

@[trust_claim] theorem listSum_bind (measures : List (Measure space)) (kernel : Kernel space target) :
    (Measure.listSum measures).bind kernel =
      Measure.listSum (measures.map fun measure => measure.bind kernel) := by
  induction measures with
  | nil => exact Measure.zero_bind kernel
  | cons measure rest induction =>
      change (Measure.add measure (Measure.listSum rest)).bind kernel =
        Measure.add (measure.bind kernel) (Measure.listSum (rest.map _))
      rw [Measure.add_bind, induction]

@[trust_claim] theorem smul_listSum (factor : ENNReal) (measures : List (Measure space)) :
    Measure.smul factor (Measure.listSum measures) =
      Measure.listSum (measures.map (Measure.smul factor)) := by
  induction measures with
  | nil =>
      apply Measure.ext
      intro set measurable
      change Measure.smul factor (Measure.zero space) set = Measure.zero space set
      rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
  | cons measure rest induction =>
      change Measure.smul factor (Measure.add measure (Measure.listSum rest)) =
        Measure.add (Measure.smul factor measure) (Measure.listSum (rest.map _))
      rw [Measure.smul_add, induction]

@[trust_claim] theorem listSum_flatMap {γ : Type} (items : List γ) (part : γ → List (Measure space)) :
    Measure.listSum (items.flatMap part) =
      Measure.listSum (items.map fun item => Measure.listSum (part item)) := by
  induction items with
  | nil => rfl
  | cons item rest induction =>
      rw [List.flatMap_cons, listSum_append, induction]
      rfl

/-- A list of measures that are each zero sums to zero. -/
@[trust_claim] theorem listSum_zero (measures : List (Measure space))
    (zero : ∀ measure, measure ∈ measures → measure = Measure.zero space) :
    Measure.listSum measures = Measure.zero space := by
  induction measures with
  | nil => rfl
  | cons measure rest induction =>
      change Measure.add measure (Measure.listSum rest) = _
      rw [zero measure List.mem_cons_self,
        induction fun other member => zero other (List.mem_cons_of_mem _ member),
        Measure.zero_add]

end Sums

end RePPL.Ag.Rows
