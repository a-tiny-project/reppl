module
meta import Trust.Claim

public import RePPL.Ch.Exact.Term
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Terms read in `ℚ(√d)`

Some exact terms name numbers `a + b·√d` with rational `a`, `b` and a
nonnegative rational radicand `d`. A `Surd d` is such a number, computed with
exact rational arithmetic, so the kernel can decide equalities between them.
PClean's one-letter string models are one use, at `d = 26`: `AddTypos` scores a
typo by `26^(-1/2)` (`Tests/Defects/PCleanDummyBranch.lean`).

`surd? d` reads a term in `ℚ(√d)`: rationals, the field operations, negation,
and `√d`. A quotient reads only when its divisor has nonzero norm. Every other
term does not read. `surd?_sound` states that a reading is the real the term
names: wherever `surd? d` answers, `Expression.denote` is the reading's value.
It reads raw syntax, so it holds of every expression, certified or not, and an
exact term reads through its `expression`. A decision about readings is
therefore a decision about the terms' meaning.

The quotient case carries the theorem. The quotient of readings is the real
quotient only when the divisor's real is nonzero. A nonzero norm gives that: a
number times its conjugate is its norm. That needs only `√d · √d = d`, which
holds for every `d ≥ 0`. It does not need `√d` irrational: at a perfect square two readings may
name one real, and each is still that real.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact.Term.Surd

open Probability.Real Probability.Measure.Real Probability.Real.Construction

/-- `rational + radical · √radicand`. -/
structure _root_.RePPL.Ch.Exact.Term.Surd (radicand : Rat) where
  rational : Rat
  radical : Rat
  deriving DecidableEq, Repr

namespace Surd

variable {radicand : Rat}

def _root_.RePPL.Ch.Exact.Term.Surd.ofRat (value : Rat) : Surd radicand := ⟨value, 0⟩

instance _root_.RePPL.Ch.Exact.Term.Surd.instZero : Zero (Surd radicand) := ⟨ofRat 0⟩
instance _root_.RePPL.Ch.Exact.Term.Surd.instOne : One (Surd radicand) := ⟨ofRat 1⟩
instance _root_.RePPL.Ch.Exact.Term.Surd.instAdd : Add (Surd radicand) :=
  ⟨fun left right => ⟨left.rational + right.rational, left.radical + right.radical⟩⟩
instance _root_.RePPL.Ch.Exact.Term.Surd.instNeg : Neg (Surd radicand) :=
  ⟨fun value => ⟨-value.rational, -value.radical⟩⟩
instance _root_.RePPL.Ch.Exact.Term.Surd.instSub : Sub (Surd radicand) :=
  ⟨fun left right => left + -right⟩
instance _root_.RePPL.Ch.Exact.Term.Surd.instMul : Mul (Surd radicand) :=
  ⟨fun left right =>
    ⟨left.rational * right.rational + radicand * left.radical * right.radical,
      left.rational * right.radical + left.radical * right.rational⟩⟩

/-- The norm `rational² - radicand · radical²`, a number times its conjugate.
Every inverse below is checked against it. When `√radicand` is irrational, it
is zero only at zero. -/
def _root_.RePPL.Ch.Exact.Term.Surd.norm (value : Surd radicand) : Rat :=
  value.rational * value.rational - radicand * value.radical * value.radical

/-- The inverse, through the conjugate over the norm. -/
def _root_.RePPL.Ch.Exact.Term.Surd.inv (value : Surd radicand) : Surd radicand :=
  ⟨value.rational / value.norm, -value.radical / value.norm⟩

instance _root_.RePPL.Ch.Exact.Term.Surd.instDiv : Div (Surd radicand) :=
  ⟨fun left right => left * right.inv⟩

/-- The real value `rational + radical · √radicand` is positive, for a
nonnegative radicand. Each case implies it: both parts nonnegative with one
positive, or the positive part outweighs the negative one when squared. -/
def _root_.RePPL.Ch.Exact.Term.Surd.Positive (value : Surd radicand) : Prop :=
  (0 ≤ value.rational ∧ 0 ≤ value.radical ∧ (0 < value.rational ∨ 0 < value.radical)) ∨
    (0 < value.rational ∧
      value.radical < 0 ∧
      radicand * value.radical * value.radical < value.rational * value.rational) ∨
    (value.rational < 0 ∧
      0 < value.radical ∧
      value.rational * value.rational < radicand * value.radical * value.radical)

instance _root_.RePPL.Ch.Exact.Term.Surd.instDecidablePositive (value : Surd radicand) :
    Decidable value.Positive := by
  unfold Positive
  exact inferInstance

def _root_.RePPL.Ch.Exact.Term.Surd.ratFloat (value : Rat) : Float :=
  Float.ofInt value.num / Float.ofNat value.den

def _root_.RePPL.Ch.Exact.Term.Surd.toFloat (value : Surd radicand) : Float :=
  ratFloat value.rational + ratFloat value.radical * Float.sqrt (ratFloat radicand)

/-! ### The real a reading names -/

/-- `√radicand`, as the term evaluator names it. -/
noncomputable def _root_.RePPL.Ch.Exact.Term.Surd.root (radicand : Rat) : Carrier :=
  (Expression.sqrt (.rat radicand)).denote

/-- The real `rational + radical · √radicand`. -/
noncomputable def _root_.RePPL.Ch.Exact.Term.Surd.value (number : Surd radicand) : Carrier :=
  Dedekind.add (Dedekind.selection.ofRat number.rational)
    (Dedekind.mul (Dedekind.selection.ofRat number.radical) (root radicand))

theorem _root_.RePPL.Ch.Exact.Term.Surd.root_square (radicandNonnegative : 0 ≤ radicand) :
    Dedekind.mul (root radicand) (root radicand) = Dedekind.selection.ofRat radicand := by
  have nonnegative : Dedekind.le Dedekind.zero (Dedekind.selection.ofRat radicand) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff 0 radicand).mpr radicandNonnegative
  show Dedekind.mul (NNReal.toReal _) (NNReal.toReal _) = _
  rw [← NNReal.toReal_mul, Probability.Analysis.sqrt_square]
  exact NNReal.toReal_ofReal nonnegative

theorem _root_.RePPL.Ch.Exact.Term.Surd.value_ofRat (number : Rat) :
    (ofRat number : Surd radicand).value = Dedekind.selection.ofRat number := by
  show Dedekind.add _ (Dedekind.mul (Dedekind.selection.ofRat 0) (root radicand)) = _
  rw [Dedekind.ofRat_zero, Dedekind.zero_mul, Dedekind.add_zero]
  rfl

theorem _root_.RePPL.Ch.Exact.Term.Surd.value_add (left right : Surd radicand) :
    (left + right).value = Dedekind.add left.value right.value := by
  show Dedekind.add (Dedekind.selection.ofRat (left.rational + right.rational))
      (Dedekind.mul (Dedekind.selection.ofRat (left.radical + right.radical)) (root radicand)) = _
  simp only [value, Dedekind.ofRat_add]
  real_grind

theorem _root_.RePPL.Ch.Exact.Term.Surd.value_neg (number : Surd radicand) :
    (-number).value = Dedekind.neg number.value := by
  show Dedekind.add (Dedekind.selection.ofRat (-number.rational))
      (Dedekind.mul (Dedekind.selection.ofRat (-number.radical)) (root radicand)) = _
  simp only [value, Dedekind.ofRat_neg]
  real_grind

theorem _root_.RePPL.Ch.Exact.Term.Surd.value_sub (left right : Surd radicand) :
    (left - right).value = Dedekind.sub left.value right.value := by
  show (left + -right).value = _
  rw [value_add, value_neg]
  real_grind

theorem _root_.RePPL.Ch.Exact.Term.Surd.value_mul (radicandNonnegative : 0 ≤ radicand)
    (left right : Surd radicand) : (left * right).value = Dedekind.mul left.value right.value := by
  show Dedekind.add
      (Dedekind.selection.ofRat
        (left.rational * right.rational + radicand * left.radical * right.radical))
      (Dedekind.mul
        (Dedekind.selection.ofRat (left.rational * right.radical + left.radical * right.rational))
        (root radicand)) = _
  have square := root_square radicandNonnegative
  simp only [value, Dedekind.ofRat_add, Dedekind.ofRat_mul]
  real_grind

/-- A number times its conjugate is its norm. -/
theorem _root_.RePPL.Ch.Exact.Term.Surd.value_conjugate (radicandNonnegative : 0 ≤ radicand)
    (number : Surd radicand) :
    Dedekind.mul number.value (⟨number.rational, -number.radical⟩ : Surd radicand).value =
      Dedekind.selection.ofRat number.norm := by
  have square := root_square radicandNonnegative
  simp only [value, norm, Dedekind.ofRat_sub, Dedekind.ofRat_mul, Dedekind.ofRat_neg]
  real_grind

/-- A number of nonzero norm has a nonzero real. -/
theorem _root_.RePPL.Ch.Exact.Term.Surd.value_ne_zero (radicandNonnegative : 0 ≤ radicand)
    {number : Surd radicand} (normNonzero : number.norm ≠ 0) : number.value ≠ Dedekind.zero := by
  intro zero
  apply normNonzero
  apply Dedekind.ofRat_injective
  rw [← value_conjugate radicandNonnegative, zero, Dedekind.zero_mul, Dedekind.ofRat_zero]

/-- A quotient by a number of nonzero norm is the real quotient. -/
theorem _root_.RePPL.Ch.Exact.Term.Surd.value_div (radicandNonnegative : 0 ≤ radicand)
    (numerator divisor : Surd radicand) (normNonzero : divisor.norm ≠ 0) :
    (numerator / divisor).value = Dedekind.div numerator.value divisor.value := by
  have conjugate := value_conjugate radicandNonnegative divisor
  have divisorNonzero := value_ne_zero radicandNonnegative normNonzero
  have embeddedNorm : Dedekind.selection.ofRat divisor.norm ≠ Dedekind.zero := by
    intro zero
    exact normNonzero (Dedekind.ofRat_injective (zero.trans Dedekind.ofRat_zero.symm))
  show (numerator * divisor.inv).value = _
  rw [value_mul radicandNonnegative]
  have inverse : divisor.inv.value =
      Dedekind.div (⟨divisor.rational, -divisor.radical⟩ : Surd radicand).value
        (Dedekind.selection.ofRat divisor.norm) := by
    simp only [inv, value, Dedekind.ofRat_div, Dedekind.ofRat_neg]
    real_grind
  rw [inverse]
  real_grind

end Surd

/-! ### Reading terms -/

/-- A term read in `ℚ(√radicand)`: rationals, the field operations, and
`√radicand`. A quotient reads only when its divisor has nonzero norm. Any other
term does not read. -/
def surd? (radicand : Rat) : Expression → Option (Surd radicand)
  | .rat value => some (Surd.ofRat value)
  | .add left right => do some ((← surd? radicand left) + (← surd? radicand right))
  | .sub left right => do some ((← surd? radicand left) - (← surd? radicand right))
  | .mul left right => do some ((← surd? radicand left) * (← surd? radicand right))
  | .div left right =>
      do
        let numerator ← surd? radicand left
        let divisor ← surd? radicand right
        if divisor.norm = 0 then none else some (numerator / divisor)
  | .neg value => do some (-(← surd? radicand value))
  | .sqrt inner => if inner = .rat radicand then some ⟨0, 1⟩ else none
  | _ => none

/-- A reading at a nonnegative radicand is the real the term names. -/
@[trust_claim] theorem surd?_sound {radicand : Rat} (radicandNonnegative : 0 ≤ radicand)
    (term : Expression) {number : Surd radicand} (read : surd? radicand term = some number) :
    term.denote = number.value := by
  induction term generalizing number with
  | rat value =>
      cases read
      exact (Surd.value_ofRat value).symm
  | add left right leftSound rightSound =>
      simp only [surd?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
      obtain ⟨leftNumber, leftRead, rightNumber, rightRead, rfl⟩ := read
      rw [Surd.value_add, ← leftSound leftRead, ← rightSound rightRead]
      rfl
  | sub left right leftSound rightSound =>
      simp only [surd?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
      obtain ⟨leftNumber, leftRead, rightNumber, rightRead, rfl⟩ := read
      rw [Surd.value_sub, ← leftSound leftRead, ← rightSound rightRead]
      rfl
  | mul left right leftSound rightSound =>
      simp only [surd?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
      obtain ⟨leftNumber, leftRead, rightNumber, rightRead, rfl⟩ := read
      rw [Surd.value_mul radicandNonnegative, ← leftSound leftRead, ← rightSound rightRead]
      rfl
  | div left right leftSound rightSound =>
      simp only [surd?, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨leftNumber, leftRead, rightNumber, rightRead, quotient⟩ := read
      by_cases normZero : rightNumber.norm = 0
      · simp [normZero] at quotient
      · simp only [normZero, ite_false, Option.some.injEq] at quotient
        subst quotient
        rw [Surd.value_div radicandNonnegative _ _ normZero, ← leftSound leftRead,
          ← rightSound rightRead]
        rfl
  | neg value sound =>
      simp only [surd?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read
      obtain ⟨inner, innerRead, rfl⟩ := read
      rw [Surd.value_neg, ← sound innerRead]
      rfl
  | sqrt value _ =>
      simp only [surd?] at read
      split at read
      · rename_i isRadicand
        subst isRadicand
        simp only [Option.some.injEq] at read
        subst read
        show _ = Dedekind.add (Dedekind.selection.ofRat 0)
            (Dedekind.mul (Dedekind.selection.ofRat 1) (Surd.root radicand))
        rw [Dedekind.ofRat_zero, Dedekind.ofRat_one, Dedekind.one_mul, Dedekind.zero_add]
        rfl
      · cases read
  | clamp _ _ => simp [surd?] at read
  | exp _ _ => simp [surd?] at read
  | log _ _ => simp [surd?] at read
  | symbol _ _ _ => simp [surd?] at read
  | pi => simp [surd?] at read

end RePPL.Ch.Exact.Term.Surd

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
