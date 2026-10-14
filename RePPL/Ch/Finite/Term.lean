import Problib.Analysis.Exponential
import Problib.Analysis.Logarithm.Basic
import Problib.Analysis.Sqrt
import Problib.Analysis.Pi
import Problib.Analysis.Enclosure
import Problib.Analysis.Gamma.Logarithm
import Problib.Analysis.Trigonometric
import Problib.Analysis.Arctangent.Function
import Problib.Analysis.Gaussian.Cdf.Logarithm
import Problib.Real.Arithmetic
import Problib.Probability.NNRat
import Trust.Claim

/-! # Exact real terms

The finite evaluator computes with real numbers that it names exactly. A term
is a rational literal closed under the operations λCh has on reals: the field
operations, negation, the clamp at zero, `exp`, `log`, `sqrt` and `π`, and
names the real functions it cannot compute, such as `log Γ` and the sine, as
symbols applied to a term. It denotes the Problib real it names, under λCh's totalizing conventions: division
by zero is zero, `log` is zero at and below zero, and `sqrt` is zero below
zero. Nothing rounds, so a term and its denotation are one number.

The smart constructors (`sum`, `product`, and the rest) fold rational operands
with `Rat` arithmetic and drop units. A computation that meets only rationals
therefore produces the rational literal that exact rational arithmetic gives.

Order on the reals is not decidable, so a comparison of two terms is decided
where the representation can and refused elsewhere. `lt?` decides two
rationals by `Rat`, two exponentials by their exponents, equal terms by
irreflexivity, other pairs by the structural sign of their difference
(`Term.sign`), and the rest by rational enclosures (`enclose?`) that do not
overlap. A comparison whose enclosures overlap answers `none`, and its caller
refuses rather than guess.

`NNTerm`, `PosTerm` and `UnitTerm` are the terms whose reals are nonnegative,
positive, or in the unit interval. Their operations are the smart constructors
with the proof that the result stays in the set.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib.Real Problib.Measure.Real Problib.Real.Construction
open Problib.Probability (NNRat)

/-- A real function the exact base names but does not compute. A term applies
it to an operand, and nothing encloses the result, so a comparison that reads it
is undecided. -/
inductive Symbol where
  /-- The logarithm of Euler's Gamma. It is zero at and below zero. -/
  | lgamma
  | sin
  | cos
  | atan
  /-- The standard Gaussian distribution function Φ. -/
  | normalCdf
  /-- `log Φ`. -/
  | logNormalCdf
deriving DecidableEq, Repr, Inhabited

/-- The real function a symbol names. -/
noncomputable def Symbol.denote : Symbol → Carrier → Carrier
  | lgamma => Problib.Analysis.lgamma
  | sin => Problib.Analysis.sin
  | cos => Problib.Analysis.cos
  | atan => Problib.Analysis.atan
  | normalCdf => Problib.Analysis.Gaussian.cdf
  | logNormalCdf => Problib.Analysis.Gaussian.logCdf

/-- A symbol's printed name. -/
def Symbol.name : Symbol → String
  | lgamma => "lgamma"
  | sin => "sin"
  | cos => "cos"
  | atan => "atan"
  | normalCdf => "normalCdf"
  | logNormalCdf => "logNormalCdf"

/-- A real number named exactly. -/
inductive Term where
  /-- A rational, read exactly. -/
  | rat (value : Rat)
  | add (left right : Term)
  | sub (left right : Term)
  | mul (left right : Term)
  /-- Division. A zero divisor gives zero. -/
  | div (left right : Term)
  | neg (value : Term)
  /-- The larger of the value and zero: `toNNReal` read back as a real. -/
  | clamp (value : Term)
  | exp (value : Term)
  /-- The logarithm. It is zero at and below zero. -/
  | log (value : Term)
  /-- The square root. It is zero below zero. -/
  | sqrt (value : Term)
  /-- A function the exact base does not compute, applied to a term. -/
  | symbol (function : Symbol) (value : Term)
  | pi
deriving DecidableEq, Repr, Inhabited

namespace Term

/-- The real a term names. -/
noncomputable def denote : Term → Carrier
  | rat value => Dedekind.selection.ofRat value
  | add left right => Dedekind.add left.denote right.denote
  | sub left right => Dedekind.sub left.denote right.denote
  | mul left right => Dedekind.mul left.denote right.denote
  | div left right => Dedekind.div left.denote right.denote
  | neg value => Dedekind.neg value.denote
  | clamp value => NNReal.toReal (NNReal.ofReal value.denote)
  | exp value => Problib.Analysis.exp value.denote
  | log value => Problib.Analysis.Logarithm.logIntegral value.denote
  | sqrt value => NNReal.toReal (Problib.Analysis.sqrt (NNReal.ofReal value.denote))
  | symbol function value => function.denote value.denote
  | pi => Problib.Analysis.pi

theorem denote_rat (value : Rat) : (rat value).denote = Dedekind.selection.ofRat value := rfl

theorem denote_sub (left right : Term) :
    (sub left right).denote = Dedekind.sub left.denote right.denote := rfl

end Term

/-! ### Structural signs -/

/-- What a structural reading knows of a real's sign. Each set flag is a fact
about the real. A clear flag says nothing. -/
structure Sign where
  positive : Bool
  nonnegative : Bool
  negative : Bool
  nonpositive : Bool
deriving DecidableEq, Repr

namespace Sign

/-- The facts a sign states hold of a real. -/
def Holds (sign : Sign) (value : Carrier) : Prop :=
  (sign.positive = true → Dedekind.lt Dedekind.zero value) ∧
    (sign.nonnegative = true → Dedekind.le Dedekind.zero value) ∧
    (sign.negative = true → Dedekind.lt value Dedekind.zero) ∧
    (sign.nonpositive = true → Dedekind.le value Dedekind.zero)

/-- No fact. -/
def unknown : Sign := ⟨false, false, false, false⟩

/-- The sign of zero. -/
def zero : Sign := ⟨false, true, false, true⟩

/-- The sign of a positive real. -/
def positiveReal : Sign := ⟨true, true, false, false⟩

/-- The exact sign of a rational. -/
def ofRat (value : Rat) : Sign :=
  ⟨decide (0 < value), decide (0 ≤ value), decide (value < 0), decide (value ≤ 0)⟩

/-- The sign of the negation. -/
def flip (sign : Sign) : Sign :=
  ⟨sign.negative, sign.nonpositive, sign.positive, sign.nonnegative⟩

/-- The sign of a sum. -/
def add (left right : Sign) : Sign :=
  ⟨(left.positive && right.nonnegative) || (left.nonnegative && right.positive),
    left.nonnegative && right.nonnegative,
    (left.negative && right.nonpositive) || (left.nonpositive && right.negative),
    left.nonpositive && right.nonpositive⟩

/-- The sign of a product, and of a quotient, since a reciprocal keeps its
operand's sign. -/
def mul (left right : Sign) : Sign :=
  ⟨(left.positive && right.positive) || (left.negative && right.negative),
    (left.nonnegative && right.nonnegative) || (left.nonpositive && right.nonpositive),
    (left.positive && right.negative) || (left.negative && right.positive),
    (left.nonnegative && right.nonpositive) || (left.nonpositive && right.nonnegative)⟩

/-- The sign of a real clamped at zero, which is also the sign of its square
root: positive exactly when the operand is, and zero when the operand is at
most zero. -/
def clamped (inner : Sign) : Sign :=
  ⟨inner.positive, true, false, inner.nonpositive⟩

theorem holds_unknown (value : Carrier) : unknown.Holds value :=
  ⟨nofun, nofun, nofun, nofun⟩

theorem holds_zero : zero.Holds Dedekind.zero :=
  ⟨nofun, fun _ => Dedekind.le_refl _, nofun, fun _ => Dedekind.le_refl _⟩

theorem holds_positiveReal {value : Carrier} (positive : Dedekind.lt Dedekind.zero value) :
    positiveReal.Holds value :=
  ⟨fun _ => positive, fun _ => Dedekind.le_of_lt positive, nofun, nofun⟩

theorem holds_ofRat (value : Rat) : (ofRat value).Holds (Dedekind.selection.ofRat value) := by
  refine ⟨fun set => ?_, fun set => ?_, fun set => ?_, fun set => ?_⟩
  · rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff 0 value).mpr (of_decide_eq_true set)
  · rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff 0 value).mpr (of_decide_eq_true set)
  · rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff value 0).mpr (of_decide_eq_true set)
  · rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff value 0).mpr (of_decide_eq_true set)

theorem holds_flip {sign : Sign} {value : Carrier} (holds : sign.Holds value) :
    sign.flip.Holds (Dedekind.neg value) := by
  obtain ⟨positive, nonnegative, negative, nonpositive⟩ := holds
  exact ⟨fun set => Dedekind.neg_positive_iff.mpr (negative set),
    fun set => Dedekind.neg_nonnegative_iff.mpr (nonpositive set),
    fun set => Dedekind.neg_negative_iff.mp (positive set),
    fun set => Dedekind.neg_nonpositive_iff.mp (nonnegative set)⟩

theorem holds_add {left right : Sign} {leftValue rightValue : Carrier}
    (leftHolds : left.Holds leftValue) (rightHolds : right.Holds rightValue) :
    (left.add right).Holds (Dedekind.add leftValue rightValue) := by
  obtain ⟨leftPositive, leftNonnegative, leftNegative, leftNonpositive⟩ := leftHolds
  obtain ⟨rightPositive, rightNonnegative, rightNegative, rightNonpositive⟩ := rightHolds
  refine ⟨fun set => ?_, fun set => ?_, fun set => ?_, fun set => ?_⟩
  · simp only [add, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · have sum := Dedekind.add_lt_add_le (leftPositive first) (rightNonnegative second)
      rwa [Dedekind.add_zero] at sum
    · have sum := Dedekind.add_lt_add_le (rightPositive second) (leftNonnegative first)
      rwa [Dedekind.add_zero, Dedekind.add_comm] at sum
  · simp only [add, Bool.and_eq_true] at set
    exact Dedekind.add_nonnegative (leftNonnegative set.1) (rightNonnegative set.2)
  · simp only [add, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · have sum := Dedekind.add_lt_add_le (leftNegative first) (rightNonpositive second)
      rwa [Dedekind.add_zero] at sum
    · have sum := Dedekind.add_lt_add_le (rightNegative second) (leftNonpositive first)
      rwa [Dedekind.add_zero, Dedekind.add_comm rightValue] at sum
  · simp only [add, Bool.and_eq_true] at set
    have sum := Dedekind.add_le_add (leftNonpositive set.1) (rightNonpositive set.2)
    rwa [Dedekind.add_zero] at sum

/-- A product of two negative reals is positive. -/
private theorem mul_positive_of_negative {left right : Carrier}
    (leftNegative : Dedekind.lt left Dedekind.zero)
    (rightNegative : Dedekind.lt right Dedekind.zero) :
    Dedekind.lt Dedekind.zero (Dedekind.mul left right) := by
  rw [← Dedekind.neg_mul_neg]
  exact Dedekind.mul_positive (Dedekind.neg_positive_iff.mpr leftNegative)
    (Dedekind.neg_positive_iff.mpr rightNegative)

private theorem mul_nonnegative_of_nonpositive {left right : Carrier}
    (leftNonpositive : Dedekind.le left Dedekind.zero)
    (rightNonpositive : Dedekind.le right Dedekind.zero) :
    Dedekind.le Dedekind.zero (Dedekind.mul left right) := by
  rw [← Dedekind.neg_mul_neg]
  exact Dedekind.mul_nonnegative (Dedekind.neg_nonnegative_iff.mpr leftNonpositive)
    (Dedekind.neg_nonnegative_iff.mpr rightNonpositive)

private theorem mul_negative_of_positive_negative {left right : Carrier}
    (leftPositive : Dedekind.lt Dedekind.zero left)
    (rightNegative : Dedekind.lt right Dedekind.zero) :
    Dedekind.lt (Dedekind.mul left right) Dedekind.zero := by
  apply Dedekind.neg_positive_iff.mp
  rw [← Dedekind.mul_neg]
  exact Dedekind.mul_positive leftPositive (Dedekind.neg_positive_iff.mpr rightNegative)

private theorem mul_nonpositive_of_nonnegative_nonpositive {left right : Carrier}
    (leftNonnegative : Dedekind.le Dedekind.zero left)
    (rightNonpositive : Dedekind.le right Dedekind.zero) :
    Dedekind.le (Dedekind.mul left right) Dedekind.zero := by
  apply Dedekind.neg_nonnegative_iff.mp
  rw [← Dedekind.mul_neg]
  exact Dedekind.mul_nonnegative leftNonnegative
    (Dedekind.neg_nonnegative_iff.mpr rightNonpositive)

theorem holds_mul {left right : Sign} {leftValue rightValue : Carrier}
    (leftHolds : left.Holds leftValue) (rightHolds : right.Holds rightValue) :
    (left.mul right).Holds (Dedekind.mul leftValue rightValue) := by
  obtain ⟨leftPositive, leftNonnegative, leftNegative, leftNonpositive⟩ := leftHolds
  obtain ⟨rightPositive, rightNonnegative, rightNegative, rightNonpositive⟩ := rightHolds
  refine ⟨fun set => ?_, fun set => ?_, fun set => ?_, fun set => ?_⟩
  · simp only [mul, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · exact Dedekind.mul_positive (leftPositive first) (rightPositive second)
    · exact mul_positive_of_negative (leftNegative first) (rightNegative second)
  · simp only [mul, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · exact Dedekind.mul_nonnegative (leftNonnegative first) (rightNonnegative second)
    · exact mul_nonnegative_of_nonpositive (leftNonpositive first) (rightNonpositive second)
  · simp only [mul, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · exact mul_negative_of_positive_negative (leftPositive first) (rightNegative second)
    · rw [Dedekind.mul_comm]
      exact mul_negative_of_positive_negative (rightPositive second) (leftNegative first)
  · simp only [mul, Bool.or_eq_true, Bool.and_eq_true] at set
    rcases set with ⟨first, second⟩ | ⟨first, second⟩
    · exact mul_nonpositive_of_nonnegative_nonpositive (leftNonnegative first)
        (rightNonpositive second)
    · rw [Dedekind.mul_comm]
      exact mul_nonpositive_of_nonnegative_nonpositive (rightNonnegative second)
        (leftNonpositive first)

/-- A reciprocal keeps its operand's sign, including the zero the totalized
reciprocal sends zero to. -/
theorem holds_inverse {sign : Sign} {value : Carrier} (holds : sign.Holds value) :
    sign.Holds (Dedekind.inverse value) := by
  obtain ⟨positive, nonnegative, negative, nonpositive⟩ := holds
  refine ⟨fun set => Dedekind.inverse_of_positive_positive (positive set),
    fun set => Dedekind.inverse_nonnegative (nonnegative set), fun set => ?_, fun set => ?_⟩
  · apply Dedekind.neg_positive_iff.mp
    rw [← Dedekind.inverse_neg]
    exact Dedekind.inverse_of_positive_positive (Dedekind.neg_positive_iff.mpr (negative set))
  · apply Dedekind.neg_nonnegative_iff.mp
    rw [← Dedekind.inverse_neg]
    exact Dedekind.inverse_nonnegative (Dedekind.neg_nonnegative_iff.mpr (nonpositive set))

theorem holds_div {left right : Sign} {leftValue rightValue : Carrier}
    (leftHolds : left.Holds leftValue) (rightHolds : right.Holds rightValue) :
    (left.mul right).Holds (Dedekind.div leftValue rightValue) := by
  rw [Dedekind.div_eq_mul_inverse]
  exact holds_mul leftHolds (holds_inverse rightHolds)

/-- The clamp at zero of a real is the real where it is at least zero, and zero
where it is not. -/
theorem holds_clamp {sign : Sign} {value : Carrier} (holds : sign.Holds value) :
    sign.clamped.Holds (NNReal.toReal (NNReal.ofReal value)) := by
  obtain ⟨positive, _, _, nonpositive⟩ := holds
  refine ⟨fun set => ?_, fun _ => (NNReal.ofReal value).property, nofun, fun set => ?_⟩
  · rw [NNReal.toReal_ofReal (Dedekind.le_of_lt (positive set))]
    exact positive set
  · rw [NNReal.ofReal_eq_zero_iff.mpr (nonpositive set), NNReal.toReal_zero]
    exact Dedekind.le_refl _

/-- A square root is positive exactly where its operand is, and zero where the
operand is at most zero. -/
theorem holds_sqrt {sign : Sign} {value : Carrier} (holds : sign.Holds value) :
    sign.clamped.Holds
      (NNReal.toReal (Problib.Analysis.sqrt (NNReal.ofReal value))) := by
  obtain ⟨positive, _, _, nonpositive⟩ := holds
  refine ⟨fun set => ?_, fun _ => (Problib.Analysis.sqrt (NNReal.ofReal value)).property, nofun,
    fun set => ?_⟩
  · have embedded : NNReal.lt NNReal.zero (NNReal.ofReal value) := by
      change Dedekind.lt Dedekind.zero (NNReal.toReal (NNReal.ofReal value))
      rw [NNReal.toReal_ofReal (Dedekind.le_of_lt (positive set))]
      exact positive set
    exact Problib.Analysis.sqrt_positive _ embedded
  · rw [NNReal.ofReal_eq_zero_iff.mpr (nonpositive set), Problib.Analysis.sqrt_zero,
      NNReal.toReal_zero]
    exact Dedekind.le_refl _

/-- The logarithm of a positive rational has the sign of the rational minus one. -/
theorem holds_log_ofRat (value : Rat) (positive : 0 < value) :
    (ofRat (value - 1)).Holds
      (Problib.Analysis.Logarithm.logIntegral (Dedekind.selection.ofRat value)) := by
  have embedded : Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat value) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff 0 value).mpr positive
  have one : Dedekind.selection.ofRat 1 = Dedekind.one := Dedekind.ofRat_one
  refine ⟨fun set => ?_, fun set => ?_, fun set => ?_, fun set => ?_⟩
  · have above : 1 < value := by
      have := of_decide_eq_true set
      grind
    have strict := Problib.Analysis.Logarithm.log_strict _ _ Dedekind.one_positive
      (show Dedekind.lt Dedekind.one (Dedekind.selection.ofRat value) by
        rw [← one]
        exact (Dedekind.ofRat_lt_iff 1 value).mpr above)
    rwa [Problib.Analysis.Logarithm.log_one] at strict
  · have above : 1 ≤ value := by
      have := of_decide_eq_true set
      grind
    have monotone := Problib.Analysis.Logarithm.log_monotone _ _ Dedekind.one_positive
      (show Dedekind.le Dedekind.one (Dedekind.selection.ofRat value) by
        rw [← one]
        exact (Dedekind.ofRat_le_iff 1 value).mpr above)
    rwa [Problib.Analysis.Logarithm.log_one] at monotone
  · have below : value < 1 := by
      have := of_decide_eq_true set
      grind
    have strict := Problib.Analysis.Logarithm.log_strict _ _ embedded
      (show Dedekind.lt (Dedekind.selection.ofRat value) Dedekind.one by
        rw [← one]
        exact (Dedekind.ofRat_lt_iff value 1).mpr below)
    rwa [Problib.Analysis.Logarithm.log_one] at strict
  · have below : value ≤ 1 := by
      have := of_decide_eq_true set
      grind
    have monotone := Problib.Analysis.Logarithm.log_monotone _ _ embedded
      (show Dedekind.le (Dedekind.selection.ofRat value) Dedekind.one by
        rw [← one]
        exact (Dedekind.ofRat_le_iff value 1).mpr below)
    rwa [Problib.Analysis.Logarithm.log_one] at monotone

end Sign

namespace Term

/-- The sign of a logarithm, from its operand and the operand's sign. A
rational operand gives the exact sign. -/
def logSign : Term → Sign → Sign
  | rat value, _ => if value ≤ 0 then Sign.zero else Sign.ofRat (value - 1)
  | _, inner => if inner.nonpositive then Sign.zero else Sign.unknown

/-- What the structure of a term says about the sign of its real. -/
def sign : Term → Sign
  | rat value => Sign.ofRat value
  | add left right => left.sign.add right.sign
  | sub left right => left.sign.add right.sign.flip
  | mul left right => left.sign.mul right.sign
  | div left right => left.sign.mul right.sign
  | neg value => value.sign.flip
  | clamp value => value.sign.clamped
  | exp _ => Sign.positiveReal
  | log value => logSign value value.sign
  | sqrt value => value.sign.clamped
  | symbol _ _ => Sign.unknown
  | pi => Sign.positiveReal

private theorem logSign_holds (value : Term) {inner : Sign} (holds : inner.Holds value.denote) :
    (logSign value inner).Holds (Problib.Analysis.Logarithm.logIntegral value.denote) := by
  cases value with
  | rat rational =>
      show (if rational ≤ 0 then Sign.zero else Sign.ofRat (rational - 1)).Holds
        (Problib.Analysis.Logarithm.logIntegral (Dedekind.selection.ofRat rational))
      split
      · rename_i nonpositive
        have embedded : Dedekind.le (Dedekind.selection.ofRat rational) Dedekind.zero := by
          rw [← Dedekind.ofRat_zero]
          exact (Dedekind.ofRat_le_iff rational 0).mpr nonpositive
        rw [Problib.Analysis.Logarithm.log_of_nonpositive _ embedded]
        exact Sign.holds_zero
      · rename_i positive
        exact Sign.holds_log_ofRat rational (Rat.not_le.mp positive)
  | _ =>
      show (if inner.nonpositive then Sign.zero else Sign.unknown).Holds _
      split
      · rename_i nonpositive
        rw [Problib.Analysis.Logarithm.log_of_nonpositive _ (holds.2.2.2 nonpositive)]
        exact Sign.holds_zero
      · exact Sign.holds_unknown _

/-- The structural sign of a term holds of its real. -/
@[trust_claim] theorem sign_holds : (term : Term) → term.sign.Holds term.denote
  | rat value => Sign.holds_ofRat value
  | add left right => Sign.holds_add (sign_holds left) (sign_holds right)
  | sub left right => by
      show (left.sign.add right.sign.flip).Holds (Dedekind.sub left.denote right.denote)
      rw [Dedekind.sub_eq_add_neg]
      exact Sign.holds_add (sign_holds left) (Sign.holds_flip (sign_holds right))
  | mul left right => Sign.holds_mul (sign_holds left) (sign_holds right)
  | div left right => Sign.holds_div (sign_holds left) (sign_holds right)
  | neg value => Sign.holds_flip (sign_holds value)
  | clamp value => Sign.holds_clamp (sign_holds value)
  | exp value => Sign.holds_positiveReal (Problib.Analysis.exp_positive value.denote)
  | log value => logSign_holds value (sign_holds value)
  | sqrt value => Sign.holds_sqrt (sign_holds value)
  | symbol _ _ => Sign.holds_unknown _
  | pi => Sign.holds_positiveReal Problib.Analysis.pi_positive

/-! ### Smart constructors

Each folds rational operands and drops units, and each names the real its raw
constructor names. -/

/-- The sum of two terms. -/
def sum : Term → Term → Term
  | rat left, rat right => rat (left + right)
  | rat left, right => if left = 0 then right else add (rat left) right
  | left, rat right => if right = 0 then left else add left (rat right)
  | left, right => add left right

/-- The difference of two terms. -/
def difference : Term → Term → Term
  | rat left, rat right => rat (left - right)
  | left, rat right => if right = 0 then left else sub left (rat right)
  | left, right => sub left right

/-- The product of two terms. -/
def product : Term → Term → Term
  | rat left, rat right => rat (left * right)
  | rat left, right =>
      if left = 0 then rat 0 else if left = 1 then right else mul (rat left) right
  | left, rat right =>
      if right = 0 then rat 0 else if right = 1 then left else mul left (rat right)
  | left, right => mul left right

/-- The quotient of two terms. A zero divisor gives zero, as `Rat` division
and the real division both do, and a term of positive sign divided by itself
is one. -/
def quotient : Term → Term → Term
  | rat left, rat right => rat (left / right)
  | rat left, right => if left = 0 then rat 0 else div (rat left) right
  | left, rat right =>
      if right = 0 then rat 0 else if right = 1 then left else div left (rat right)
  | left, right => if left = right ∧ left.sign.positive = true then rat 1 else div left right

/-- A zero divisor gives zero on literals: the quotient folds `Rat` division,
which is multiplication by `Rat.inv`, and `Rat.inv` fixes zero. -/
@[trust_claim] theorem quotient_rat_zero (value : Rat) : quotient (rat value) (rat 0) = rat 0 := by
  show rat (value / 0) = rat 0
  rw [Rat.div_def, Rat.inv_zero, Rat.mul_zero]

/-- The negation of a term. -/
def negation : Term → Term
  | rat value => rat (-value)
  | neg value => value
  | value => neg value

/-- The larger of a term and zero. A term known to be at least zero is its own
clamp, and one known to be at most zero clamps to zero. -/
def positivePart : Term → Term
  | rat value => if 0 ≤ value then rat value else rat 0
  | value =>
      if value.sign.nonnegative then value
      else if value.sign.nonpositive then rat 0
      else clamp value

/-- The exponential of a term. -/
def exponential : Term → Term
  | rat value => if value = 0 then rat 1 else exp (rat value)
  | log value => if value.sign.positive then value else exp (log value)
  | value => exp value

/-- The logarithm of a term. -/
def logarithm : Term → Term
  | rat value => if value ≤ 0 then rat 0 else if value = 1 then rat 0 else log (rat value)
  | exp value => value
  | value => if value.sign.nonpositive then rat 0 else log value

/-- The square root of a term. -/
def root : Term → Term
  | rat value => if value ≤ 0 then rat 0 else if value = 1 then rat 1 else sqrt (rat value)
  | value => if value.sign.nonpositive then rat 0 else sqrt value

private theorem ofRat_zero' : Dedekind.selection.ofRat 0 = Dedekind.zero :=
  Dedekind.ofRat_zero

private theorem ofRat_one' : Dedekind.selection.ofRat 1 = Dedekind.one :=
  Dedekind.ofRat_one

@[trust_claim] theorem denote_sum (left right : Term) :
    (sum left right).denote = Dedekind.add left.denote right.denote := by
  unfold sum
  split
  · exact Dedekind.ofRat_add _ _
  · split
    · rename_i equal
      subst equal
      show _ = Dedekind.add (Dedekind.selection.ofRat 0) _
      rw [ofRat_zero', Dedekind.zero_add]
    · rfl
  · split
    · rename_i equal
      subst equal
      show _ = Dedekind.add _ (Dedekind.selection.ofRat 0)
      rw [ofRat_zero', Dedekind.add_zero]
    · rfl
  · rfl

@[trust_claim] theorem denote_difference (left right : Term) :
    (difference left right).denote = Dedekind.sub left.denote right.denote := by
  unfold difference
  split
  · exact Dedekind.ofRat_sub _ _
  · split
    · rename_i equal
      subst equal
      show _ = Dedekind.sub _ (Dedekind.selection.ofRat 0)
      rw [ofRat_zero', Dedekind.sub_zero]
    · rfl
  · rfl

@[trust_claim] theorem denote_product (left right : Term) :
    (product left right).denote = Dedekind.mul left.denote right.denote := by
  unfold product
  split
  · exact Dedekind.ofRat_mul _ _
  · split
    · rename_i equal
      subst equal
      show Dedekind.selection.ofRat 0 = Dedekind.mul (Dedekind.selection.ofRat 0) _
      rw [ofRat_zero', Dedekind.zero_mul]
    · split
      · rename_i _ equal
        subst equal
        show _ = Dedekind.mul (Dedekind.selection.ofRat 1) _
        rw [ofRat_one', Dedekind.one_mul]
      · rfl
  · split
    · rename_i equal
      subst equal
      show Dedekind.selection.ofRat 0 = Dedekind.mul _ (Dedekind.selection.ofRat 0)
      rw [ofRat_zero', Dedekind.mul_zero]
    · split
      · rename_i _ equal
        subst equal
        show _ = Dedekind.mul _ (Dedekind.selection.ofRat 1)
        rw [ofRat_one', Dedekind.mul_one]
      · rfl
  · rfl

@[trust_claim] theorem denote_quotient (left right : Term) :
    (quotient left right).denote = Dedekind.div left.denote right.denote := by
  unfold quotient
  split
  · exact Dedekind.ofRat_div _ _
  · split
    · rename_i equal
      subst equal
      show Dedekind.selection.ofRat 0 = Dedekind.div (Dedekind.selection.ofRat 0) _
      rw [ofRat_zero', Dedekind.zero_div]
    · rfl
  · split
    · rename_i equal
      subst equal
      show Dedekind.selection.ofRat 0 = Dedekind.div _ (Dedekind.selection.ofRat 0)
      rw [ofRat_zero', Dedekind.div_zero]
    · split
      · rename_i _ equal
        subst equal
        show _ = Dedekind.div _ (Dedekind.selection.ofRat 1)
        rw [ofRat_one', Dedekind.div_one]
      · rfl
  · split
    · rename_i same
      obtain ⟨equal, positive⟩ := same
      subst equal
      show Dedekind.selection.ofRat 1 = _
      rw [ofRat_one', Dedekind.div_eq_mul_inverse]
      exact (Dedekind.mul_inverse_cancel_of_positive ((sign_holds _).1 positive)).symm
    · rfl

@[trust_claim] theorem denote_negation (value : Term) :
    (negation value).denote = Dedekind.neg value.denote := by
  unfold negation
  split
  · exact Dedekind.ofRat_neg _
  · exact (Dedekind.neg_neg _).symm
  · rfl

/-- The clamp of a real known to be at least zero is the real. -/
private theorem clamp_of_nonnegative {value : Carrier}
    (nonnegative : Dedekind.le Dedekind.zero value) :
    NNReal.toReal (NNReal.ofReal value) = value :=
  NNReal.toReal_ofReal nonnegative

/-- The clamp of a real known to be at most zero is zero. -/
private theorem clamp_of_nonpositive {value : Carrier}
    (nonpositive : Dedekind.le value Dedekind.zero) :
    NNReal.toReal (NNReal.ofReal value) = Dedekind.zero := by
  rw [NNReal.ofReal_eq_zero_iff.mpr nonpositive, NNReal.toReal_zero]

@[trust_claim] theorem denote_positivePart (value : Term) :
    (positivePart value).denote = NNReal.toReal (NNReal.ofReal value.denote) := by
  unfold positivePart
  split
  · rename_i rational
    split
    · rename_i nonnegative
      have embedded : Dedekind.le Dedekind.zero (Dedekind.selection.ofRat rational) := by
        rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_le_iff 0 rational).mpr nonnegative
      exact (clamp_of_nonnegative embedded).symm
    · rename_i negative
      have embedded : Dedekind.le (Dedekind.selection.ofRat rational) Dedekind.zero := by
        rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_le_iff rational 0).mpr (Rat.le_of_lt (Rat.not_le.mp negative))
      exact ofRat_zero'.trans (clamp_of_nonpositive embedded).symm
  · split
    · rename_i nonnegative
      exact (clamp_of_nonnegative ((sign_holds _).2.1 nonnegative)).symm
    · split
      · rename_i nonpositive
        exact ofRat_zero'.trans (clamp_of_nonpositive ((sign_holds _).2.2.2 nonpositive)).symm
      · rfl

@[trust_claim] theorem denote_exponential (value : Term) :
    (exponential value).denote = Problib.Analysis.exp value.denote := by
  unfold exponential
  split
  · split
    · rename_i equal
      subst equal
      show Dedekind.selection.ofRat 1 = Problib.Analysis.exp (Dedekind.selection.ofRat 0)
      rw [ofRat_one', ofRat_zero', Problib.Analysis.exp_zero]
    · rfl
  · split
    · rename_i inner positive
      exact (Problib.Analysis.exp_log _ ((sign_holds inner).1 positive)).symm
    · rfl
  · rfl

@[trust_claim] theorem denote_logarithm (value : Term) :
    (logarithm value).denote = Problib.Analysis.Logarithm.logIntegral value.denote := by
  unfold logarithm
  split
  · rename_i rational
    split
    · rename_i nonpositive
      have embedded : Dedekind.le (Dedekind.selection.ofRat rational) Dedekind.zero := by
        rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_le_iff rational 0).mpr nonpositive
      exact ofRat_zero'.trans
        (Problib.Analysis.Logarithm.log_of_nonpositive _ embedded).symm
    · split
      · rename_i _ equal
        subst equal
        show Dedekind.selection.ofRat 0 =
          Problib.Analysis.Logarithm.logIntegral (Dedekind.selection.ofRat 1)
        rw [ofRat_zero', ofRat_one', Problib.Analysis.Logarithm.log_one]
      · rfl
  · exact (Problib.Analysis.log_exp _).symm
  · split
    · rename_i nonpositive
      exact ofRat_zero'.trans (Problib.Analysis.Logarithm.log_of_nonpositive _
        ((sign_holds _).2.2.2 nonpositive)).symm
    · rfl

@[trust_claim] theorem denote_root (value : Term) :
    (root value).denote =
      NNReal.toReal (Problib.Analysis.sqrt (NNReal.ofReal value.denote)) := by
  unfold root
  split
  · rename_i rational
    split
    · rename_i nonpositive
      have embedded : Dedekind.le (Dedekind.selection.ofRat rational) Dedekind.zero := by
        rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_le_iff rational 0).mpr nonpositive
      show Dedekind.selection.ofRat 0 =
        NNReal.toReal (Problib.Analysis.sqrt (NNReal.ofReal (Dedekind.selection.ofRat rational)))
      rw [ofRat_zero', NNReal.ofReal_eq_zero_iff.mpr embedded, Problib.Analysis.sqrt_zero,
        NNReal.toReal_zero]
    · split
      · rename_i _ equal
        subst equal
        have nonnegative : Dedekind.le Dedekind.zero (Dedekind.selection.ofRat 1) := by
          rw [ofRat_one']
          exact Dedekind.one_nonnegative
        have unit : NNReal.ofReal (Dedekind.selection.ofRat 1) = NNReal.one :=
          NNReal.ext ((NNReal.toReal_ofReal nonnegative).trans ofRat_one')
        have rootOne : Problib.Analysis.sqrt NNReal.one = NNReal.one :=
          (Problib.Analysis.sqrt_unique NNReal.one NNReal.one (NNReal.mul_one _)).symm
        show Dedekind.selection.ofRat 1 =
          NNReal.toReal (Problib.Analysis.sqrt (NNReal.ofReal (Dedekind.selection.ofRat 1)))
        rw [unit, rootOne]
        exact ofRat_one'
      · rfl
  · split
    · rename_i nonpositive
      show Dedekind.selection.ofRat 0 = _
      rw [ofRat_zero', NNReal.ofReal_eq_zero_iff.mpr ((sign_holds _).2.2.2 nonpositive),
        Problib.Analysis.sqrt_zero, NNReal.toReal_zero]
    · rfl

/-! ### Deciding order -/

/-! ### Enclosures -/

/-- The grid precision of a term's enclosure: endpoints are multiples of
`2^-precision` after every operation. Rounding outward at each step bounds the
size of every endpoint, so an enclosure through nested normalizations costs a
bounded amount per operation, and widens by at most two grid steps at each. -/
def precision : Nat := 40

/-- An interval of rationals that contains the term's real. Arithmetic is
interval arithmetic rounded outward to the grid `2^-bits`; `exp`, `log` and
`sqrt` are Problib's enclosures at `bits`. A literal is its own point. A
division whose divisor's interval meets zero, a `log` whose argument's interval
meets zero or below, a `sqrt` whose argument's interval reaches below zero, and
a clamp whose argument's interval straddles zero have no enclosure here. -/
def encloseAt (bits : Nat) : Term → Option Problib.Analysis.Enclosure.Interval
  | rat value => some (Problib.Analysis.Enclosure.Interval.point value)
  | add left right => do
      return ((← encloseAt bits left).add (← encloseAt bits right)).round bits
  | sub left right => do
      return ((← encloseAt bits left).sub (← encloseAt bits right)).round bits
  | mul left right => do
      return ((← encloseAt bits left).mul (← encloseAt bits right)).round bits
  | div left right => do
      ((← encloseAt bits left).div? (← encloseAt bits right)).map (·.round bits)
  | neg value => (encloseAt bits value).map Problib.Analysis.Enclosure.Interval.neg
  | clamp value => do
      let inner ← encloseAt bits value
      if 0 ≤ inner.lo then some inner
      else if inner.hi ≤ 0 then some (Problib.Analysis.Enclosure.Interval.point 0)
      else none
  | exp value => (encloseAt bits value).map (Problib.Analysis.Enclosure.Interval.exp bits)
  | log value => (encloseAt bits value).bind (Problib.Analysis.Enclosure.Interval.log? bits)
  | sqrt value => (encloseAt bits value).bind (Problib.Analysis.Enclosure.Interval.sqrt? bits)
  | symbol _ _ => none
  | pi => some (Problib.Analysis.Enclosure.Interval.pi bits)

@[trust_claim] theorem encloseAt_sound (bits : Nat) :
    (term : Term) → {interval : Problib.Analysis.Enclosure.Interval} →
    encloseAt bits term = some interval → interval.Contains term.denote
  | rat value, _, found => by
      cases found
      exact Problib.Analysis.Enclosure.Interval.contains_point value
  | add left right, interval, found => by
      simp only [encloseAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at found
      obtain ⟨first, firstFound, second, secondFound, rfl⟩ := found
      exact ((encloseAt_sound bits left firstFound).add
        (encloseAt_sound bits right secondFound)).round bits
  | sub left right, interval, found => by
      simp only [encloseAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at found
      obtain ⟨first, firstFound, second, secondFound, rfl⟩ := found
      exact ((encloseAt_sound bits left firstFound).sub
        (encloseAt_sound bits right secondFound)).round bits
  | mul left right, interval, found => by
      simp only [encloseAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at found
      obtain ⟨first, firstFound, second, secondFound, rfl⟩ := found
      exact ((encloseAt_sound bits left firstFound).mul
        (encloseAt_sound bits right secondFound)).round bits
  | div left right, interval, found => by
      simp only [encloseAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at found
      obtain ⟨first, firstFound, second, secondFound, unrounded, quotient, rfl⟩ := found
      exact (Problib.Analysis.Enclosure.Interval.Contains.div quotient
        (encloseAt_sound bits left firstFound) (encloseAt_sound bits right secondFound)).round bits
  | neg value, interval, found => by
      simp only [encloseAt, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      exact (encloseAt_sound bits value innerFound).neg
  | clamp value, interval, found => by
      simp only [encloseAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨inner, innerFound, chosen⟩ := found
      have member := encloseAt_sound bits value innerFound
      split at chosen
      · rename_i nonnegative
        cases chosen
        have below : Dedekind.le Dedekind.zero value.denote := by
          rw [← Dedekind.ofRat_zero]
          exact Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr nonnegative) member.1
        show interval.Contains (NNReal.toReal (NNReal.ofReal value.denote))
        rw [clamp_of_nonnegative below]
        exact member
      · split at chosen
        · rename_i _ nonpositive
          cases chosen
          have above : Dedekind.le value.denote Dedekind.zero := by
            rw [← Dedekind.ofRat_zero]
            exact Dedekind.le_trans member.2 ((Dedekind.ofRat_le_iff _ _).mpr nonpositive)
          show (Problib.Analysis.Enclosure.Interval.point 0).Contains (NNReal.toReal (NNReal.ofReal value.denote))
          rw [clamp_of_nonpositive above, ← Dedekind.ofRat_zero]
          exact Problib.Analysis.Enclosure.Interval.contains_point 0
        · cases chosen
  | exp value, interval, found => by
      simp only [encloseAt, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      exact (encloseAt_sound bits value innerFound).exp bits
  | log value, interval, found => by
      simp only [encloseAt, Option.bind_eq_some_iff] at found
      obtain ⟨inner, innerFound, computed⟩ := found
      exact Problib.Analysis.Enclosure.Interval.Contains.log computed
        (encloseAt_sound bits value innerFound)
  | sqrt value, interval, found => by
      simp only [encloseAt, Option.bind_eq_some_iff] at found
      obtain ⟨inner, innerFound, computed⟩ := found
      exact Problib.Analysis.Enclosure.Interval.Contains.sqrt computed
        (encloseAt_sound bits value innerFound)
  | symbol _ _, _, found => by cases found
  | pi, _, found => by
      cases found
      exact Problib.Analysis.Enclosure.Interval.contains_pi bits

/-- A term's enclosure at the evaluator's `precision`. -/
def enclose? (term : Term) : Option Problib.Analysis.Enclosure.Interval :=
  encloseAt precision term

@[trust_claim] theorem enclose?_sound (term : Term) {interval : Problib.Analysis.Enclosure.Interval}
    (found : enclose? term = some interval) : interval.Contains term.denote :=
  encloseAt_sound precision term found

/-- Decide `left < right` by enclosures that do not overlap. -/
def ltByEnclosure (left right : Term) : Option Bool := do
  let first ← enclose? left
  let second ← enclose? right
  if first.hi < second.lo then some true
  else if second.hi ≤ first.lo then some false
  else none

private theorem ltByEnclosure_sound {left right : Term} {answer : Bool}
    (decided : ltByEnclosure left right = some answer) :
    (answer = true ↔ Dedekind.lt left.denote right.denote) := by
  simp only [ltByEnclosure, Option.bind_eq_bind, Option.bind_eq_some_iff] at decided
  obtain ⟨first, firstFound, second, secondFound, compared⟩ := decided
  have leftMember := enclose?_sound left firstFound
  have rightMember := enclose?_sound right secondFound
  split at compared
  · rename_i separated
    cases compared
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact Dedekind.lt_of_le_of_lt leftMember.2
      (Dedekind.lt_of_lt_of_le ((Dedekind.ofRat_lt_iff _ _).mpr separated) rightMember.1)
  · split at compared
    · rename_i _ separated
      cases compared
      refine ⟨nofun, fun strict => ?_⟩
      exact (Dedekind.not_le_of_lt strict (Dedekind.le_trans rightMember.2
        (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr separated) leftMember.1))).elim
    · cases compared

/-- Decide `left < right` from the structure of the two terms: equal terms
are not less, and otherwise the structural sign of `right - left` decides. -/
def ltBySign (left right : Term) : Option Bool :=
  if left = right then some false
  else if (sub right left).sign.positive then some true
  else if (sub right left).sign.nonpositive then some false
  else none

/-- Decide `left < right` by the structural sign of the difference, and by
enclosures where the sign is not decided. -/
def ltBySignOrEnclosure (left right : Term) : Option Bool :=
  match ltBySign left right with
  | some answer => some answer
  | none => ltByEnclosure left right

/-- Decide `left < right` where the representation can: two rationals by
`Rat`, two exponentials by their exponents, and other pairs by
`ltBySignOrEnclosure`.
`none` means the representation does not decide the comparison. -/
def lt? : Term → Term → Option Bool
  | rat left, rat right => some (decide (left < right))
  | exp left, exp right => lt? left right
  | left, right => ltBySignOrEnclosure left right

private theorem ltBySign_sound {left right : Term} {answer : Bool}
    (decided : ltBySign left right = some answer) :
    (answer = true ↔ Dedekind.lt left.denote right.denote) := by
  have holds := sign_holds (sub right left)
  unfold ltBySign at decided
  split at decided
  · rename_i equal
    have value : answer = false := (Option.some.inj decided).symm
    subst value equal
    exact ⟨nofun, fun strict => absurd strict (Dedekind.lt_irrefl _)⟩
  · split at decided
    · rename_i _ positive
      have value : answer = true := (Option.some.inj decided).symm
      subst value
      exact ⟨fun _ => Dedekind.sub_positive_iff.mp (holds.1 positive), fun _ => rfl⟩
    · split at decided
      · rename_i _ _ nonpositive
        have value : answer = false := (Option.some.inj decided).symm
        subst value
        exact ⟨nofun, fun strict => (Dedekind.not_le_of_lt
          (Dedekind.sub_positive_iff.mpr strict) (holds.2.2.2 nonpositive)).elim⟩
      · cases decided

private theorem ltBySignOrEnclosure_sound {left right : Term} {answer : Bool}
    (decided : ltBySignOrEnclosure left right = some answer) :
    (answer = true ↔ Dedekind.lt left.denote right.denote) := by
  unfold ltBySignOrEnclosure at decided
  split at decided
  · rename_i signed found
    cases decided
    exact ltBySign_sound found
  · exact ltByEnclosure_sound decided

/-- A decided comparison is the comparison of the reals. -/
@[trust_claim] theorem lt?_sound (left right : Term) (answer : Bool) (decided : lt? left right = some answer) :
    (answer = true ↔ Dedekind.lt left.denote right.denote) := by
  induction left generalizing right answer with
  | rat leftValue =>
      cases right with
      | rat rightValue =>
          have value : answer = decide (leftValue < rightValue) := (Option.some.inj decided).symm
          subst value
          exact decide_eq_true_iff.trans (Dedekind.ofRat_lt_iff leftValue rightValue).symm
      | _ => exact ltBySignOrEnclosure_sound decided
  | exp leftValue inner =>
      cases right with
      | exp rightValue =>
          rw [inner rightValue answer decided]
          exact ⟨Problib.Analysis.exp_strict, fun outer => Dedekind.lt_of_not_le fun reverse =>
            Dedekind.not_le_of_lt outer (Problib.Analysis.exp_monotone reverse)⟩
      | _ => exact ltBySignOrEnclosure_sound decided
  | _ => exact ltBySignOrEnclosure_sound decided

/-- Decide `left ≤ right` as the negation of `right < left`. -/
def le? (left right : Term) : Option Bool :=
  (lt? right left).map (!·)

@[trust_claim] theorem le?_sound {left right : Term} {answer : Bool} (decided : le? left right = some answer) :
    (answer = true ↔ Dedekind.le left.denote right.denote) := by
  unfold le? at decided
  cases found : lt? right left with
  | none =>
      rw [found] at decided
      cases decided
  | some strict =>
      rw [found] at decided
      have reverse := lt?_sound right left strict found
      cases strict with
      | false =>
          have value : answer = true := (Option.some.inj decided).symm
          subst value
          refine ⟨fun _ => ?_, fun _ => rfl⟩
          exact Classical.byContradiction fun failed =>
            absurd (reverse.mpr (Dedekind.lt_of_not_le failed)) Bool.false_ne_true
      | true =>
          have value : answer = false := (Option.some.inj decided).symm
          subst value
          exact ⟨nofun, fun included =>
            absurd included (Dedekind.not_le_of_lt (reverse.mp rfl))⟩

/-- The floor of a term as a natural, zero below zero: a literal's clamped
floor, or the clamped floor of an enclosure's lower end when the upper end lies
below its successor. `none` means the representation does not decide it. -/
def natFloor? (term : Term) : Option Nat :=
  match term with
  | rat value => some value.floor.toNat
  | _ => (enclose? term).bind fun interval =>
      if interval.hi < ((interval.lo.floor.toNat + 1 : Nat) : Rat) then
        some interval.lo.floor.toNat
      else none

/-! ### Reading -/

/-- How tightly a printed term binds: sums and negative literals loosest, then
products and fractions, then negation, then atoms. -/
private def precedence : Term → Nat
  | rat value => if value.num < 0 then 1 else if value.den = 1 then 4 else 2
  | add _ _ => 1
  | sub _ _ => 1
  | mul _ _ => 2
  | div _ _ => 2
  | neg _ => 3
  | _ => 4

/-- Print a term as arithmetic, parenthesizing only where binding requires. -/
def render : Term → String
  | rat value => if value.den = 1 then toString value.num else s!"{value.num}/{value.den}"
  | add left right => s!"{group 1 left (render left)} + {group 2 right (render right)}"
  | sub left right => s!"{group 1 left (render left)} - {group 2 right (render right)}"
  | mul left right => s!"{group 2 left (render left)} * {group 3 right (render right)}"
  | div left right => s!"{group 2 left (render left)} / {group 3 right (render right)}"
  | neg value => s!"-{group 3 value (render value)}"
  | clamp value => s!"max({render value}, 0)"
  | exp value => s!"exp({render value})"
  | log value => s!"log({render value})"
  | sqrt value => s!"sqrt({render value})"
  | symbol function value => s!"{function.name}({render value})"
  | pi => "π"
where
  /-- Parenthesize an operand that binds less tightly than `level`. -/
  group (level : Nat) (operand : Term) (text : String) : String :=
    if precedence operand < level then s!"({text})" else text

instance : ToString Term := ⟨render⟩

end Term

/-! ### Refinements

The nonnegative, positive and unit-interval carriers are terms whose reals lie
in those sets. The proofs are propositions, so a refined term computes as the
term it holds. -/

/-- A term whose real is at least zero. -/
abbrev NNTerm := { term : Term // Dedekind.le Dedekind.zero term.denote }

/-- A term whose real is positive. -/
abbrev PosTerm := { term : Term // Dedekind.lt Dedekind.zero term.denote }

/-- A term whose real lies in the unit interval. -/
abbrev UnitTerm :=
  { term : Term // Dedekind.le Dedekind.zero term.denote ∧
    Dedekind.le term.denote Dedekind.one }

namespace NNTerm

/-- A nonnegative rational, read exactly. -/
def ofRat (value : Rat) (nonnegative : 0 ≤ value) : NNTerm :=
  ⟨.rat value, by
    show Dedekind.le Dedekind.zero (Dedekind.selection.ofRat value)
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff 0 value).mpr nonnegative⟩

/-- A nonnegative rational, read exactly. -/
def ofNNRat (value : NNRat) : NNTerm :=
  ofRat value.val value.nonnegative

/-- Zero. -/
def zero : NNTerm := ofNNRat 0

/-- One. -/
def one : NNTerm := ofNNRat 1

/-- The sum of two nonnegative terms. -/
def add (left right : NNTerm) : NNTerm :=
  ⟨Term.sum left.val right.val, by
    rw [Term.denote_sum]
    exact Dedekind.add_nonnegative left.property right.property⟩

/-- The product of two nonnegative terms. -/
def mul (left right : NNTerm) : NNTerm :=
  ⟨Term.product left.val right.val, by
    rw [Term.denote_product]
    exact Dedekind.mul_nonnegative left.property right.property⟩

/-- The quotient of two nonnegative terms. -/
def div (left right : NNTerm) : NNTerm :=
  ⟨Term.quotient left.val right.val, by
    rw [Term.denote_quotient]
    exact Dedekind.div_nonnegative left.property right.property⟩

/-- A real term clamped at zero. -/
def clamp (value : Term) : NNTerm :=
  ⟨Term.positivePart value, by
    rw [Term.denote_positivePart]
    exact (NNReal.ofReal value.denote).property⟩

/-- The nonnegative real a nonnegative term names. -/
noncomputable def denote (value : NNTerm) : NNReal :=
  ⟨value.val.denote, value.property⟩

theorem toReal_denote (value : NNTerm) : NNReal.toReal value.denote = value.val.denote :=
  rfl

theorem denote_ofRat (value : Rat) (nonnegative : 0 ≤ value) :
    (ofRat value nonnegative).denote = NNReal.ofRat value nonnegative :=
  NNReal.ext rfl

theorem denote_ofNNRat (value : NNRat) :
    (ofNNRat value).denote = NNReal.ofRat value.val value.nonnegative :=
  NNReal.ext rfl

/-- A weight read as the nonnegative rational it is, where it is a rational
literal. -/
def rational? (weight : NNTerm) : Option NNRat :=
  match weight with
  | ⟨.rat value, nonnegative⟩ => some ⟨value, (Dedekind.ofRat_le_iff 0 value).mp
      (Dedekind.ofRat_zero ▸ nonnegative)⟩
  | _ => none

theorem rational?_spec {weight : NNTerm} {value : NNRat} (found : weight.rational? = some value) :
    weight = ofNNRat value := by
  match weight, found with
  | ⟨.rat _, _⟩, found => cases found; rfl

theorem rational?_ofNNRat (value : NNRat) : (ofNNRat value).rational? = some value := rfl

theorem denote_zero : zero.denote = NNReal.zero :=
  NNReal.ext Dedekind.ofRat_zero

theorem denote_one : one.denote = NNReal.one :=
  NNReal.ext Dedekind.ofRat_one

theorem denote_add (left right : NNTerm) :
    (add left right).denote = NNReal.add left.denote right.denote :=
  NNReal.ext (Term.denote_sum left.val right.val)

theorem denote_mul (left right : NNTerm) :
    (mul left right).denote = NNReal.mul left.denote right.denote :=
  NNReal.ext (Term.denote_product left.val right.val)

theorem denote_div (left right : NNTerm) :
    (div left right).denote = NNReal.div left.denote right.denote :=
  NNReal.ext (Term.denote_quotient left.val right.val)

theorem denote_clamp (value : Term) : (clamp value).denote = NNReal.ofReal value.denote :=
  NNReal.ext (Term.denote_positivePart value)

/-- Decide whether a nonnegative term is positive. -/
def positive? (value : NNTerm) : Option Bool :=
  Term.lt? (.rat 0) value.val

/-- A decided positivity is positivity of the real. -/
@[trust_claim] theorem positive?_sound {value : NNTerm} {answer : Bool}
    (decided : value.positive? = some answer) :
    (answer = true ↔ Dedekind.lt Dedekind.zero value.val.denote) := by
  have sound := Term.lt?_sound (.rat 0) value.val answer decided
  rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound

end NNTerm

namespace PosTerm

/-- A positive rational, read exactly. -/
def ofRat (value : Rat) (positive : 0 < value) : PosTerm :=
  ⟨.rat value, by
    show Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat value)
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff 0 value).mpr positive⟩

/-- The sum of two positive terms. -/
def add (left right : PosTerm) : PosTerm :=
  ⟨Term.sum left.val right.val, by
    rw [Term.denote_sum]
    exact Dedekind.add_positive left.property right.property⟩

/-- A positive term plus a nonnegative one, which is positive. -/
def addNN (left : PosTerm) (right : NNTerm) : PosTerm :=
  ⟨Term.sum left.val right.val, by
    rw [Term.denote_sum]
    have sum := Dedekind.add_lt_add_le left.property right.property
    rwa [Dedekind.add_zero] at sum⟩

/-- The product of two positive terms. -/
def mul (left right : PosTerm) : PosTerm :=
  ⟨Term.product left.val right.val, by
    rw [Term.denote_product]
    exact Dedekind.mul_positive left.property right.property⟩

/-- The quotient of two positive terms. -/
def div (left right : PosTerm) : PosTerm :=
  ⟨Term.quotient left.val right.val, by
    rw [Term.denote_quotient]
    exact Dedekind.div_positive left.property right.property⟩

/-- The exponential of a real term, which is positive. -/
def exp (value : Term) : PosTerm :=
  ⟨Term.exponential value, by
    rw [Term.denote_exponential]
    exact Problib.Analysis.exp_positive _⟩

/-- The square root of a positive term, which is positive. -/
def sqrt (value : PosTerm) : PosTerm :=
  ⟨Term.root value.val, by
    rw [Term.denote_root]
    have embedded : NNReal.lt NNReal.zero (NNReal.ofReal value.val.denote) := by
      change Dedekind.lt Dedekind.zero (NNReal.toReal (NNReal.ofReal value.val.denote))
      rw [NNReal.toReal_ofReal (Dedekind.le_of_lt value.property)]
      exact value.property
    exact Problib.Analysis.sqrt_positive _ embedded⟩

/-- The constant π. -/
def pi : PosTerm := ⟨Term.pi, Problib.Analysis.pi_positive⟩

/-- A positive term read as a nonnegative one. -/
def toNNTerm (value : PosTerm) : NNTerm := ⟨value.val, Dedekind.le_of_lt value.property⟩

/-- A real term read as a positive where `Term.lt?` decides that it exceeds
zero, and the unit elsewhere. Where the comparison is undecided the unit is not
a fact about the real, so a caller reads the guard only where
`Term.lt? (.rat 0) value` answers. -/
def guard (value : Term) : Unit ⊕ PosTerm :=
  if decided : Term.lt? (.rat 0) value = some true then
    .inr ⟨value, by
      have sound := (Term.lt?_sound (.rat 0) value true decided).mp rfl
      rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound⟩
  else .inl ()

/-- Where the comparison with zero decides that a term exceeds zero, the guard
is that term, read as a positive. -/
@[trust_claim] theorem guard_of_positive {value : Term}
    (decided : Term.lt? (.rat 0) value = some true) :
    ∃ positive, guard value = .inr ⟨value, positive⟩ :=
  ⟨_, dite_eq_left_of_eq_true (eq_true decided)⟩

/-- Where the comparison with zero decides that a term does not exceed zero, the
guard is the unit, and the real does not exceed zero. -/
@[trust_claim] theorem guard_of_not_positive {value : Term}
    (decided : Term.lt? (.rat 0) value = some false) :
    guard value = .inl () ∧ ¬Dedekind.lt Dedekind.zero value.denote := by
  have sound := Term.lt?_sound (.rat 0) value false decided
  rw [Term.denote_rat, Dedekind.ofRat_zero] at sound
  exact ⟨dite_eq_right_of_eq_false (eq_false (by rw [decided]; exact nofun)), fun positive => nomatch sound.mpr positive⟩

end PosTerm

namespace UnitTerm

/-- A rational in the unit interval, read exactly. -/
def ofRat (value : Rat) (nonnegative : 0 ≤ value) (atMostOne : value ≤ 1) : UnitTerm :=
  ⟨.rat value, by
    constructor
    · show Dedekind.le Dedekind.zero (Dedekind.selection.ofRat value)
      rw [← Dedekind.ofRat_zero]
      exact (Dedekind.ofRat_le_iff 0 value).mpr nonnegative
    · show Dedekind.le (Dedekind.selection.ofRat value) Dedekind.one
      rw [← Dedekind.ofRat_one]
      exact (Dedekind.ofRat_le_iff value 1).mpr atMostOne⟩

/-- Φ of a term, which lies in the unit interval. -/
def normalCdf (value : Term) : UnitTerm :=
  ⟨.symbol .normalCdf value, Problib.Analysis.Gaussian.cdf_nonnegative _,
    Problib.Analysis.Gaussian.cdf_le_one _⟩

/-- A unit-interval term read as a nonnegative one. -/
def toNNTerm (value : UnitTerm) : NNTerm := ⟨value.val, value.property.1⟩

end UnitTerm

end RePPL.Ch.Finite
