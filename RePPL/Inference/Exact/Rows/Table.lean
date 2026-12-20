module
public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Surface.Derived.Bool
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! Symbolic rows over an outer context.

A finite block whose choices do not depend on a real number in a continuous way
is, at each value of its outer context, a finite sum of weighted point masses.
A row names one term of that sum as Church syntax over the context: a pure
outcome and a pure nonnegative weight, each safe on every environment. Parameter arithmetic stays inside the
syntax, so one table states the block's measure at every context value,
including interval parameters that no finite enumeration reaches.

`LawRows source table` is that statement: the source is safe on every
environment, and at every
quasi-Borel environment of its context that law is the sum of the rows'
weighted point masses, each read by its weight's and outcome's meanings there.
The environment ranges over every inhabitant of the context, functions and
thunks included, so the statement does not depend on a first-order reading of
the context. `LawRows.kernel_eq` reads it on raw first-order inputs. A table is
never empty, so a block of mass zero still has rows, each of weight zero. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Rows.Table

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space Probability.Measure Probability.Real

/-- One row: a pure outcome and a pure nonnegative weight over the context,
each safe on every environment. -/
structure Row (context : Ctx) (ty : Ty) where
  outcome : context ⊢ ty
  weight : context ⊢ ℝ≥0
  outcomePure : Pure outcome
  weightPure : Pure weight
  outcomeSafe : Meaning.Safe outcome Set.univ
  weightSafe : Meaning.Safe weight Set.univ

/-- A nonempty list of rows. -/
structure _root_.RePPL.Inference.Exact.Rows.Table (context : Ctx) (ty : Ty) where
  rows : List (Row context ty)
  nonempty : rows ≠ []

namespace Row

variable {context : Ctx} {ty : Ty}

/-- The row's weighted point mass at one raw input. -/
noncomputable def measure (result : FirstOrder ty) (row : Row context ty)
    (input : Env base context) : Measure result.space :=
  Measure.smul (ENNReal.finite (row.weight.eval base row.weightPure input))
    (Measure.dirac result.space (row.outcome.eval base row.outcomePure input))

/-- The row's weighted point mass at one quasi-Borel environment. -/
noncomputable def law (row : Row context ty)
    (semantic : (Meaning.Space.Types.environment context).Carrier) :
    Measure (Meaning.Space.Types.space ty).toMeasurable :=
  Measure.smul (ENNReal.finite (Meaning.Safe.Meaning.meaning row.weight row.weightSafe semantic))
    (Measure.dirac _ (Meaning.Safe.Meaning.meaning row.outcome row.outcomeSafe semantic))

end Row

namespace Table

variable {context : Ctx} {ty : Ty}

/-- The table's measure at one raw input: the sum of its rows' point masses. -/
noncomputable def _root_.RePPL.Inference.Exact.Rows.Table.measure (result : FirstOrder ty)
    (table : Table context ty) (input : Env base context) : Measure result.space :=
  Measure.listSum (table.rows.map fun row => row.measure result input)

/-- The table's measure at one quasi-Borel environment. -/
noncomputable def _root_.RePPL.Inference.Exact.Rows.Table.law (table : Table context ty)
    (semantic : (Meaning.Space.Types.environment context).Carrier) :
    Measure (Meaning.Space.Types.space ty).toMeasurable :=
  Measure.listSum (table.rows.map fun row => row.law semantic)

end Table

/-- The row relation: the source is safe on every environment, and at every
quasi-Borel environment its law is the sum of the table's weighted point
masses. -/
@[trust_claim] structure LawRows {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) (table : Table context ty) : Prop where
  safe : Meaning.Safe source Set.univ
  law : ∀ semantic, (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
    (Meaning.Safe.Meaning.meaning source safe semantic)).val = table.law semantic

namespace LawRows

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {table : Table context ty}

/-- Rows give their source a safe reading at every first-order context and
result. -/
@[trust_claim] theorem reading (rows : LawRows source table)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source :=
  ⟨rows.safe⟩

/-- Every safe reading of the source is, at every raw input, the table's
measure. -/
@[trust_claim] theorem kernel_eq (rows : LawRows source table)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (input : Env base context) : reading.kernel input = table.measure result input := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq, rows.law]
  unfold Table.law Table.measure
  rw [Measure.listSum_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  have weight : Meaning.Safe.Meaning.meaning row.weight row.weightSafe
        (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input) =
      row.weight.eval base row.weightPure input :=
    Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (FirstOrder.real .nonneg)
      row.weight row.weightPure row.weightSafe input
  have outcome : Meaning.Space.Comparison.toAtomic result
        (Meaning.Safe.Meaning.meaning row.outcome row.outcomeSafe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)) =
      row.outcome.eval base row.outcomePure input :=
    Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment result row.outcome row.outcomePure
      row.outcomeSafe input
  unfold Row.law Row.measure
  simp only [Function.comp]
  rw [Measure.map_smul, Measure.map_dirac, weight, outcome]

end LawRows

end RePPL.Inference.Exact.Rows.Table
