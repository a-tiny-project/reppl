module
public meta import Lean.Elab.Tactic.Basic

public import RePPL.Ch.Surface.Reflect
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Literals of the types whose values carry a proof, built from numerals:
`positive n d : RatIn .positive`, `nonnegative n d : RatIn .nonneg`,
`interval n d : RatIn .unitInterval` and `index n k : Fin n`. Each is the value its numerals name,
`n / d` or `k`, and only when its bounds hold. A bound is proved at elaboration
by `Nat.ble` on the numerals, and an input that fails one is refused there, with
a message naming the constructor and the bound. Nothing is clamped or changed.

The proofs are the surface's own for a reflected literal
(`RePPL/Ch/Surface/Reflect.lean`), so a literal written through a constructor
holds the same proof terms as one the surface wrote. -/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Literal

open Lean Meta Elab Tactic Probability.Discrete Surface.Reflect

/-- Prove `m ≤ n`, or `m < n`, between numerals by `Nat.ble`, which the kernel
evaluates on its binary numerals: `Nat.le_of_ble_eq_true (Eq.refl true)`, the
surface's proof of a literal's bound. When the bound fails, or a side is not a
numeral, `constructor` is refused, naming what it needs. -/
syntax (name := dataBound) "data_bound " ident str : tactic

elab_rules : tactic
  | `(tactic| data_bound $constructor:ident $needs:str) => do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let refuse : TacticM Unit := throwError "`{constructor.getId}` needs {needs.getString}, \
      and `{type}` does not hold"
    let (strict, left, right) ← match type.getAppFnArgs with
      | (``LE.le, #[_, _, left, right]) => pure (false, left, right)
      | (``LT.lt, #[_, _, left, right]) => pure (true, left, right)
      | _ => throwError "`data_bound` proves a bound between numerals, not `{type}`"
    let numeral (side : Expr) : Option Nat := side.nat? <|> side.rawNatLit?
    let (some left, some right) := (numeral left, numeral right)
      | throwError "`{constructor.getId}` takes numerals: `{type}` is not a bound between them"
    let left := if strict then left + 1 else left
    unless left ≤ right do refuse
    let proof := mkApp3 (.const ``Nat.le_of_ble_eq_true []) (mkRawNatLit left)
      (mkRawNatLit right) (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))
    unless ← isDefEq (← inferType proof) type do refuse
    goal.assign proof
    replaceMainGoal []

/-- `num / den` as a positive rational, when `num` and `den` are at least 1. -/
def positive (num den : Nat)
    (numerator : 1 ≤ num := by data_bound Literal.positive "a numerator of at least 1")
    (denominator : 1 ≤ den := by data_bound Literal.positive "a denominator of at least 1") :
    Syntax.Type.Domain.RatIn .positive :=
  ⟨(OfNat.ofNat num : Rat) / (OfNat.ofNat den : Rat),
    decide_eq_true (Rat.mul_pos (Rat.natCast_pos.mpr numerator)
      (Rat.inv_pos.mpr (Rat.natCast_pos.mpr denominator)))⟩

/-- `num / den` as a nonnegative rational, when `den` is at least 1. -/
def nonnegative (num den : Nat)
    (_denominator : 1 ≤ den := by data_bound Literal.nonnegative "a denominator of at least 1") :
    Syntax.Type.Domain.RatIn .nonneg :=
  ⟨(OfNat.ofNat num : Rat) / (OfNat.ofNat den : Rat),
    decide_eq_true (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr _denominator))))⟩

/-- `num / den` as a literal in the unit interval, when `den` is at least 1 and
`num` is at most `den`. -/
def interval (num den : Nat)
    (_denominator : 1 ≤ den := by data_bound Literal.interval "a denominator of at least 1")
    (bounded : num ≤ den :=
      by data_bound Literal.interval "a numerator of at most the denominator") :
    Syntax.Type.Domain.RatIn .unitInterval :=
  ⟨(OfNat.ofNat num : Rat) / (OfNat.ofNat den : Rat), by
    have denominatorPositive : 0 < (OfNat.ofNat den : Rat) := Rat.natCast_pos.mpr _denominator
    have numeratorBelow : (OfNat.ofNat num : Rat) ≤ (OfNat.ofNat den : Rat) :=
      Rat.natCast_le_natCast.mpr bounded
    have inverseNonnegative := Rat.le_of_lt (Rat.inv_pos.mpr denominatorPositive)
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact decide_eq_true (Rat.mul_nonneg Rat.natCast_nonneg inverseNonnegative)
    · apply decide_eq_true
      have below := Rat.mul_le_mul_of_nonneg_right numeratorBelow inverseNonnegative
      simpa only [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt denominatorPositive)] using below⟩

/-- `k` as an index below `n`, when `k < n`. -/
def index (n k : Nat) (bound : k < n := by data_bound Literal.index "an index below its extent") :
    Fin n :=
  ⟨k, bound⟩

end RePPL.Ch.Surface.Literal

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
