module

public import RePPL.Api
public import Init.Data.Rat.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type

/-- The numeric support range of a real-valued quantity in a generative model,
building parameter constraints like positive standard deviations (`ℝ>0`),
nonnegative weights (`ℝ≥0`), and probabilities in `[0, 1]` (`𝕀`) directly into
the static type.

Carrying these subsets (`all`, `nonneg`, `positive`, `nonzero`, `aboveMinusOne`,
and `unitInterval`) in `Ty.real` lets model expressions like `log`, division,
and `score` stay total on well-typed inputs instead of failing at runtime on
invalid parameter ranges.

**Obligations.** Domain-sensitive operations (such as `log` on `.positive`,
division on `.nonzero`, `log1p` on `.aboveMinusOne`, or `score` on `.nonneg`)
require matching domains or an explicit checked cast (`toPositive?`,
`toNNReal?`).

**Surface spelling.** Written in `ch def` signatures as `ℝ` (`.all`), `ℝ≥0`
(`.nonneg`), `ℝ>0` (`.positive`), `ℝ≠0` (`.nonzero`), `ℝ>-1` (`.aboveMinusOne`),
and `𝕀` (`.unitInterval`). -/
@[api programs]
inductive Domain where
  /-- Every real. -/
  | all
  /-- The reals at or above zero. -/
  | nonneg
  /-- The reals above zero. -/
  | positive
  /-- The nonzero reals, a carrier of a divisor. -/
  | nonzero
  /-- The reals above `-1`, the carrier of `log1p`'s argument. -/
  | aboveMinusOne
  /-- The closed interval from zero to one. -/
  | unitInterval
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Domain

@[reducible] def leb : Domain → Domain → Bool
  | _, .all => true
  | .positive, .nonneg | .unitInterval, .nonneg | .nonneg, .nonneg => true
  | .positive, .nonzero | .nonzero, .nonzero => true
  | .positive, .aboveMinusOne | .unitInterval, .aboveMinusOne | .nonneg, .aboveMinusOne
  | .aboveMinusOne, .aboveMinusOne => true
  | .positive, .positive | .unitInterval, .unitInterval => true
  | _, _ => false

instance : LE Domain := ⟨fun d e => d.leb e = true⟩

instance (d e : Domain) : Decidable (d ≤ e) := inferInstanceAs (Decidable (d.leb e = true))

theorem le_refl (d : Domain) : d ≤ d := by
  cases d <;> simp [LE.le, leb]

theorem le_trans {d e f : Domain} : d ≤ e → e ≤ f → d ≤ f := by
  cases d <;> cases e <;> cases f <;> simp [LE.le, leb]

@[reducible] def HoldsRat : Domain → Rat → Bool
  | .all, _ => true
  | .nonneg, q => decide (0 ≤ q)
  | .positive, q => decide (0 < q)
  | .nonzero, q => decide (q ≠ 0)
  | .aboveMinusOne, q => decide (-1 < q)
  | .unitInterval, q => decide (0 ≤ q) && decide (q ≤ 1)

theorem holdsRat_nonneg {q : Rat} (holds : Domain.nonneg.HoldsRat q = true) : 0 ≤ q :=
  of_decide_eq_true holds

theorem holdsRat_positive {q : Rat} (holds : Domain.positive.HoldsRat q = true) : 0 < q :=
  of_decide_eq_true holds

theorem holdsRat_unitInterval {q : Rat} (holds : Domain.unitInterval.HoldsRat q = true) :
    0 ≤ q ∧ q ≤ 1 := by
  simpa [HoldsRat] using holds

@[reducible] def addRow : Domain → Domain → Option Domain
  | .positive, .positive | .positive, .nonneg => some .positive
  | .nonneg, .nonneg => some .nonneg
  | .all, .all => some .all
  | _, _ => none

@[reducible] def mulRow : Domain → Domain → Option Domain
  | .positive, .positive => some .positive
  | .nonneg, .nonneg => some .nonneg
  | .all, .all => some .all
  | _, _ => none

@[reducible] def divRow : Domain → Domain → Option Domain
  | .positive, .positive => some .positive
  | .nonneg, .positive => some .nonneg
  | .all, .positive | .all, .nonzero => some .all
  | _, _ => none

@[reducible] def sqrtRow : Domain → Option Domain
  | .positive => some .positive
  | .nonneg => some .nonneg
  | _ => none

@[reducible] def numericRow : Domain → Bool
  | .all | .nonneg => true
  | _ => false

theorem divRow_le {d e r : Domain} (row : divRow d e = some r) : e ≤ .nonzero := by
  cases d <;> cases e <;> simp [divRow, LE.le, leb] at row ⊢

theorem divRow_all_left {d e r : Domain} (row : divRow d e = some r) :
    divRow .all e = some .all := by
  cases d <;> cases e <;> cases r <;> cases row <;> rfl

theorem sqrtRow_le {d r : Domain} (row : sqrtRow d = some r) : d ≤ .nonneg := by
  cases d <;> simp [sqrtRow, LE.le, leb] at row ⊢

theorem numeric_add {d : Domain} (row : numericRow d = true) : addRow d d = some d := by
  cases d <;> simp_all [numericRow, addRow]

theorem numeric_mul {d : Domain} (row : numericRow d = true) : mulRow d d = some d := by
  cases d <;> simp_all [numericRow, mulRow]

theorem numeric_zero {d : Domain} (row : numericRow d = true) : d.HoldsRat 0 = true := by
  cases d <;> first | rfl | (simp [numericRow] at row)

theorem numeric_one {d : Domain} (row : numericRow d = true) : d.HoldsRat 1 = true := by
  cases d <;> first | rfl | (simp [numericRow] at row)

theorem numeric_nonneg {d : Domain} {q : Rat} (row : numericRow d = true)
    (holds : Domain.nonneg.HoldsRat q = true) : d.HoldsRat q = true := by
  cases d <;> first | rfl | exact holds | (simp [numericRow] at row)

@[reducible] def dualPrimal : Domain → Option Domain
  | .all => some .all
  | .nonneg => some .nonneg
  | .positive => some .positive
  | .nonzero => some .nonzero
  | .aboveMinusOne => some .aboveMinusOne
  | .unitInterval => none

def CanCarryTangent (d : Domain) : Prop := d.dualPrimal.isSome = true

theorem dualPrimal_le {d p : Domain} (primal : d.dualPrimal = some p) : d ≤ p := by
  cases d <;> cases primal <;> decide

theorem le_all (d : Domain) : d ≤ .all := by
  cases d <;> rfl

theorem addRow_dual {d e r : Domain} (row : d.addRow e = some r) :
    d.dualPrimal = some d ∧ e.dualPrimal = some e ∧ r.dualPrimal = some r := by
  cases d <;> cases e <;> cases r <;> cases row <;> exact ⟨rfl, rfl, rfl⟩

theorem mulRow_dual {d e r : Domain} (row : d.mulRow e = some r) :
    d.dualPrimal = some d ∧ e.dualPrimal = some e ∧ r.dualPrimal = some r := by
  cases d <;> cases e <;> cases r <;> cases row <;> exact ⟨rfl, rfl, rfl⟩

theorem divRow_dual {d e r : Domain} (row : d.divRow e = some r) :
    d.dualPrimal = some d ∧ e.dualPrimal = some e ∧ r.dualPrimal = some r := by
  cases d <;> cases e <;> cases r <;> cases row <;> exact ⟨rfl, rfl, rfl⟩

theorem sqrtRow_dual {d r : Domain} (row : d.sqrtRow = some r) :
    d.dualPrimal = some d ∧ r.dualPrimal = some r := by
  cases d <;> cases r <;> cases row <;> exact ⟨rfl, rfl⟩

@[reducible] def literal : Domain → Bool
  | .nonzero | .aboveMinusOne => false
  | _ => true

def glyph : Domain → String
  | .all => "ℝ"
  | .nonneg => "ℝ≥0"
  | .positive => "ℝ>0"
  | .nonzero => "ℝ≠0"
  | .aboveMinusOne => "ℝ>-1"
  | .unitInterval => "𝕀"

end Domain

abbrev Domain.RatIn (d : Domain) : Type := { q : Rat // d.HoldsRat q = true }

def Domain.witness : (d : Domain) → RatIn d
  | .all => ⟨0, rfl⟩
  | .nonneg => ⟨0, rfl⟩
  | .positive => ⟨1, rfl⟩
  | .nonzero => ⟨1, rfl⟩
  | .aboveMinusOne => ⟨0, rfl⟩
  | .unitInterval => ⟨0, rfl⟩

end RePPL.Ch.Syntax.Type

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
