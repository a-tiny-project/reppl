import RePPL.Ag.Finite
import RePPL.Refinement
import RePPL.Ch.Finite.Sound
import RePPL.Ch.Finite.Decimal
import Trust.Claim

/-! # Exact tables over the reals

The finite evaluator computes a closed program's law as a table whose weights
are exact real terms: a Gaussian likelihood scores by `exp`, a softmax by
`exp (α · log L)`, and the weights hold those terms, not rationals near them.
`ExactTable source` is that table with the evaluation that computed it, and
`derive` reflects it as it reflects a `FiniteTable`.

An exact answer shows two forms. The term is the answer; a reading at a stated
number of decimal places bounds it for a reader (`Finite.Term.reading`). The
mass answer below carries both, and its theorem is about the kernel.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Problib.Measure Problib.Real
open RePPL.Ch RePPL.Ch.Semantics

/-- A closed source whose table's total is decided positive is ready to
normalize. -/
@[trust_claim] theorem ExactTable.normalizeReady {result : Ty} {source : ⊢ Measure result}
    {resultType : FirstOrder result}
    (interpretation : Interpretation FirstOrderContext.nil resultType source)
    (table : ExactTable source) (positive : table.val.total.positive? = some true) :
    interpretation.meaning.NormalizeReady := fun _ =>
  Finite.normalizable interpretation table.property
    ((Finite.NNTerm.positive?_sound positive).mp rfl)

/-- The table's rows, each weight as its term and as its reading at `places`
decimal places. -/
def ExactTable.reading {grade : Grade} {result : Ty} {source : Code [] grade result}
    (table : ExactTable source) (places : Nat) :
    List (result.denote Finite.base × Finite.Term × Option (Finite.Decimal × Finite.Decimal)) :=
  table.val.weights.map fun row => (row.1, row.2.val, row.2.val.reading places)

/-! ### The exact mass -/

/-- A closed program's total mass as an exact term, read at `places` decimal
places. Under every interpretation of the source the kernel's mass is the
term's real, and the reading bounds that real. -/
structure ExactMass {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result) (places : Nat) where
  /-- The mass, exactly. -/
  mass : Finite.NNTerm
  /-- A decimal at or below the mass. -/
  lower : Finite.Decimal
  /-- A decimal at or above the mass. -/
  upper : Finite.Decimal
  /-- The mass is the kernel's. -/
  kernel : ∀ {environment : FirstOrderContext []}
    (interpretation : Interpretation environment resultType source),
      ⟦interpretation⟧ () Set.univ = ENNReal.finite mass.denote
  /-- The reading is the mass's enclosure at `places` places. -/
  read : mass.val.reading places = some (lower, upper)

/-- The reading bounds the mass. -/
@[trust_claim] theorem ExactMass.bounds {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} {places : Nat} (answer : ExactMass source resultType places) :
    Construction.Dedekind.le (Construction.Dedekind.selection.ofRat answer.lower.value)
        answer.mass.val.denote ∧
      Construction.Dedekind.le answer.mass.val.denote
        (Construction.Dedekind.selection.ofRat answer.upper.value) :=
  Finite.Term.reading_sound answer.read

/-- The exact mass of a table, where its total has a reading. -/
def ExactTable.mass? {grade : Grade} {result : Ty} {source : Code [] grade result}
    (table : ExactTable source) (resultType : FirstOrder result) (places : Nat) :
    Except String (ExactMass source resultType places) :=
  match read : table.val.total.val.reading places with
  | none => .error "the mass has no enclosure to read"
  | some (lower, upper) => .ok {
      mass := table.val.total
      lower, upper
      kernel := fun interpretation => by
        rw [table.sound interpretation, Finite.embedTable, Finite.Table.toMeasure_univ,
          Finite.Table.total_map]
      read }

/-- An exact mass needs the source's exact table and a reading of its total. -/
def exactMassPlan {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result) (places : Nat) :
    Refinement (ExactMass source resultType places) :=
  Refinement.dependent (ExactTable source) fun table =>
    Refinement.checked (table.mass? resultType places)

end RePPL.Ag
