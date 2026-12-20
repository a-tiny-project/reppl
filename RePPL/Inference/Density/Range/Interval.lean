module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Space.ValueMeasurable
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Range.Interval

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax

/-- A closed rational interval `[low, high]`. -/
structure Range where
  low : Rat
  high : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Range

/-- The interval holding one rational. -/
def point (value : Rat) : Range := ⟨value, value⟩

/-- The least interval holding both. -/
def hull (left right : Range) : Range :=
  ⟨if left.low ≤ right.low then left.low else right.low,
    if left.high ≤ right.high then right.high else left.high⟩

/-- The interval of sums. -/
def add (left right : Range) : Range := ⟨left.low + right.low, left.high + right.high⟩

/-- The interval of negations. -/
def neg (range : Range) : Range := ⟨-range.high, -range.low⟩

/-- The interval of differences. -/
def sub (left right : Range) : Range := add left (neg right)

/-- The interval of products, when both intervals lie at or above zero. -/
def mul? (left right : Range) : Option Range :=
  if 0 ≤ left.low ∧ 0 ≤ right.low then some ⟨left.low * right.low, left.high * right.high⟩ else none

/-- The interval of sums of `count` values, each in the interval. -/
def scale : Nat → Range → Range
  | 0, _ => point 0
  | count + 1, range => range.add (scale count range)

/-- The interval of a real clamped at zero from below. -/
def clamp (range : Range) : Range :=
  ⟨if 0 ≤ range.low then range.low else 0, if 0 ≤ range.high then range.high else 0⟩

/-- The larger of the magnitudes of the two ends, which bounds the magnitude of
every real in the interval. -/
def magnitude (range : Range) : Rat := if -range.low ≤ range.high then range.high else -range.low

/-- One interval lies inside another. -/
def Within (inner outer : Range) : Prop := outer.low ≤ inner.low ∧ inner.high ≤ outer.high

/-- A real lies in the interval. -/
def Holds (range : Range) (value : Carrier) : Prop :=
  le (selection.ofRat range.low) value ∧ le value (selection.ofRat range.high)

/-- What an interval says of a value of each type: a real lies in it, the real
a unit-interval or nonnegative value names does, and so does every entry of a
tensor. Other
types carry no range. -/
def Bounds (range : Range) : (ty : Ty) → ty.denote base → Prop
  | .real _, value => range.Holds value.val
  | .tensor _ element, value => ∀ index, range.Bounds element (value index)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _
  | .product _ _, _ | .sum _ _, _ | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => True

/-- The same scalar and tensor intervals on quasi-Borel values. Other value
types carry no scalar restriction. -/
def LawBounds (range : Range) : (ty : Ty) → (Meaning.Space.Types.space ty).Carrier → Prop
  | .real _, value => range.Holds value.val
  | .tensor _ element, value => ∀ index, range.LawBounds element (value index)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _
  | .product _ _, _ | .sum _ _, _ | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => True

/-- Reading a first-order value preserves precisely its scalar bounds. -/
@[trust_claim] theorem lawBounds_ofAtomic (range : Range) {ty : Ty} (result : FirstOrder ty)
    (value : ty.denote base) :
    range.LawBounds ty (Meaning.Space.Comparison.ofAtomic result value) ↔ range.Bounds ty value :=
  match ty, result with
  | _, .tensor _ element =>
      forall_congr' fun index => lawBounds_ofAtomic range element (value index)
  | _, .unit | _, .bool | _, .atom | _, .nat | _, .real _ | _, .index _ | _, .product _ _ | _, .sum _ _ | _, .memo _ _ | _, .data _ _ =>
      Iff.rfl

theorem within_hull_left (left right : Range) : left.Within (left.hull right) := by
  unfold Within hull
  constructor <;> split <;> grind

theorem within_hull_right (left right : Range) : right.Within (left.hull right) := by
  unfold Within hull
  constructor <;> split <;> grind

theorem Holds.widen {inner outer : Range} {value : Carrier} (within : inner.Within outer)
    (holds : inner.Holds value) : outer.Holds value :=
  And.intro (le_trans ((ofRat_le_iff _ _).mpr within.1) holds.1)
    (le_trans holds.2 ((ofRat_le_iff _ _).mpr within.2))

theorem Bounds.widen {inner outer : Range} (within : inner.Within outer) (ty : Ty) :
    ∀ value, inner.Bounds ty value → outer.Bounds ty value :=
  match ty with
  | .real _ => fun _ holds => Holds.widen within holds
  | .tensor _ element =>
      fun value holds index => Bounds.widen within element (value index) (holds index)
  | .unit | .bool | .atom | .nat | .index _ | .product _ _ | .sum _ _ | .arrow _ _ | .thunk _ _ | .data _ _ _ =>
      fun _ _ => True.intro

/-- Widening an interval does not change the semantic carrier it bounds. -/
theorem LawBounds.widen {inner outer : Range} (within : inner.Within outer) (ty : Ty) :
    ∀ value, inner.LawBounds ty value → outer.LawBounds ty value :=
  match ty with
  | .real _ => fun _ holds => Holds.widen within holds
  | .tensor _ element =>
      fun value holds index => LawBounds.widen within element (value index) (holds index)
  | .unit | .bool | .atom | .nat | .index _ | .product _ _ | .sum _ _ | .arrow _ _ | .thunk _ _ | .data _ _ _ =>
      fun _ _ => True.intro

theorem zero_le_ofRat {bound : Rat} (below : 0 ≤ bound) : le zero (selection.ofRat bound) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff _ _).mpr below

theorem Holds.point (value : Rat) : (point value).Holds (selection.ofRat value) :=
  And.intro (le_refl _) (le_refl _)

theorem Holds.add {left right : Range} {first second : Carrier} (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) :
    (left.add right).Holds (Construction.Dedekind.add first second) := by
  unfold Range.add Holds
  rw [ofRat_add, ofRat_add]
  exact And.intro (add_le_add firstHolds.1 secondHolds.1) (add_le_add firstHolds.2 secondHolds.2)

theorem Holds.neg {range : Range} {value : Carrier} (holds : range.Holds value) :
    range.neg.Holds (Construction.Dedekind.neg value) := by
  unfold Range.neg Holds
  rw [ofRat_neg, ofRat_neg]
  exact And.intro (neg_le_neg_iff.mpr holds.2) (neg_le_neg_iff.mpr holds.1)

theorem Holds.sub {left right : Range} {first second : Carrier} (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) :
    (left.sub right).Holds (Construction.Dedekind.sub first second) := by
  rw [sub_eq_add_neg]
  exact Holds.add firstHolds (Holds.neg secondHolds)

@[trust_claim] theorem Holds.mul {left right product : Range} {first second : Carrier}
    (known : left.mul? right = some product) (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) :
    product.Holds (Construction.Dedekind.mul first second) := by
  unfold mul? at known
  split at known
  · rename_i nonnegative
    cases known
    have firstNonnegative := le_trans (zero_le_ofRat nonnegative.1) firstHolds.1
    have secondNonnegative := le_trans (zero_le_ofRat nonnegative.2) secondHolds.1
    unfold Holds
    rw [ofRat_mul, ofRat_mul]
    exact And.intro
      (le_trans (mul_le_mul_nonnegative_right firstHolds.1 (zero_le_ofRat nonnegative.2))
        (mul_le_mul_nonnegative_left secondHolds.1 firstNonnegative))
      (le_trans (mul_le_mul_nonnegative_right firstHolds.2 secondNonnegative)
        (mul_le_mul_nonnegative_left secondHolds.2 (le_trans firstNonnegative firstHolds.2)))
  · cases known

/-- A sum of entries, each in the interval, lies in the scaled interval. -/
@[trust_claim] theorem Holds.fold {α : Type} {range : Range} (entry : α → Carrier)
    (each : ∀ index, range.Holds (entry index)) :
    (indices : List α) →
      (range.scale indices.length).Holds (indices.foldr
        (fun index total => Construction.Dedekind.add (entry index) total) (selection.ofRat 0))
  | [] => Holds.point 0
  | index :: rest => Holds.add (each index) (Holds.fold entry each rest)

@[trust_claim] theorem Holds.foldRefined {α : Type} {range : Range} (entry : α → base.Refined .all)
    (each : ∀ index, range.Holds (entry index).val) :
    (indices : List α) →
      (range.scale indices.length).Holds (indices.foldr
        (fun index total =>
          (⟨Construction.Dedekind.add (entry index).val total.val, True.intro⟩ : base.Refined .all))
        ⟨selection.ofRat 0, True.intro⟩).val
  | [] => Holds.point 0
  | index :: rest => Holds.add (each index) (Holds.foldRefined entry each rest)

/-- Clamping a real at zero clamps its interval. -/
@[trust_claim] theorem Holds.clamp {range : Range} {value : Carrier} (holds : range.Holds value) :
    range.clamp.Holds (NNReal.toReal (NNReal.ofReal value)) := by
  unfold Range.clamp Holds
  dsimp only
  by_cases nonnegative : le zero value
  · rw [NNReal.toReal_ofReal nonnegative]
    constructor
    · split
      · exact holds.1
      · rw [ofRat_zero]
        exact nonnegative
    · split
      · exact holds.2
      · rename_i negative
        exact absurd
          ((ofRat_le_iff 0 _).mp (by rw [ofRat_zero]; exact le_trans nonnegative holds.2)) negative
  · rw [NNReal.ofReal_of_not_nonnegative nonnegative, NNReal.toReal_zero]
    constructor
    · split
      · rename_i atLeastZero
        exact absurd (le_trans (zero_le_ofRat atLeastZero) holds.1) nonnegative
      · rw [ofRat_zero]
        exact le_refl _
    · split
      · rename_i atLeastZero
        exact zero_le_ofRat atLeastZero
      · rw [ofRat_zero]
        exact le_refl _

/-- A value of the unit interval lies in `[0, 1]`. -/
theorem Holds.unit (value : UnitInterval) : (⟨0, 1⟩ : Range).Holds value.val := by
  have inside : unitSet value.val := value.property
  unfold unitSet Icc at inside
  unfold Holds
  rw [ofRat_zero, ofRat_one]
  exact inside

/-- Every real in the interval lies within its magnitude of zero. -/
@[trust_claim] theorem Holds.magnitude {range : Range} {value : Carrier}
    (holds : range.Holds value) :
    le (Construction.Dedekind.neg (selection.ofRat range.magnitude)) value ∧
      le value (selection.ofRat range.magnitude) := by
  rw [← ofRat_neg]
  have within : range.Within ⟨-range.magnitude, range.magnitude⟩ := by
    unfold Within Range.magnitude
    split <;> grind
  exact Holds.widen within holds

end Range

/-- A known interval for each boundVar of a context, where one is known. -/
inductive Box : Ctx → Type where
  | nil : Box []
  | cons {ty : Ty} {context : Ctx} : Option Range → Box context → Box (ty :: context)

namespace Box

/-- The box that knows nothing. -/
def unknown : (context : Ctx) → Box context
  | [] => .nil
  | _ :: context => .cons none (unknown context)

/-- The interval a box knows for a boundVar. -/
def get : {context : Ctx} → {ty : Ty} → Box context → Var context ty → Option Range
  | _, _, .cons range _, .head => range
  | _, _, .cons _ rest, .tail boundVar => rest.get boundVar

/-- An environment lies in a box: every boundVar the box knows lies in its
interval. -/
def Holds : {context : Ctx} → Box context → Env base context → Prop
  | [], .nil, _ => True
  | ty :: _, .cons range rest, environment =>
      (∀ known, range = some known → known.Bounds ty environment.1) ∧ rest.Holds environment.2

theorem unknown_holds :
    (context : Ctx) → (environment : Env base context) → (unknown context).Holds environment
  | [], _ => True.intro
  | _ :: context, environment =>
      And.intro (fun _ absent => nomatch absent) (unknown_holds context environment.2)

@[trust_claim] theorem get_sound :
    {context : Ctx} →
      {ty : Ty} →
      (box : Box context) →
      (boundVar : Var context ty) →
      (environment : Env base context) →
      box.Holds environment →
      ∀ range, box.get boundVar = some range → range.Bounds ty (boundVar.get base environment)
  | _, _, .cons _ _, .head, _, holds, range, known => holds.1 range known
  | _, _, .cons _ rest, .tail boundVar, environment, holds, range, known =>
      get_sound rest boundVar environment.2 holds.2 range known

/-- A semantic environment satisfies the same known intervals. -/
def LawHolds :
    {context : Ctx} → Box context → (Meaning.Space.Types.environment context).Carrier → Prop
  | [], .nil, _ => True
  | ty :: _, .cons range rest, input =>
      (∀ known, range = some known → known.LawBounds ty input.1) ∧ rest.LawHolds input.2

theorem unknown_lawHolds :
    (context : Ctx) →
      (input : (Meaning.Space.Types.environment context).Carrier) →
      (unknown context).LawHolds input
  | [], _ => True.intro
  | _ :: context, input => ⟨(fun _ absent => nomatch absent), unknown_lawHolds context input.2⟩

@[trust_claim] theorem get_law_sound :
    {context : Ctx} →
      {ty : Ty} →
      (box : Box context) →
      (boundVar : Var context ty) →
      (input : (Meaning.Space.Types.environment context).Carrier) →
      box.LawHolds input →
      ∀ range,
        box.get boundVar = some range →
          range.LawBounds ty (Meaning.Space.Types.lookup boundVar input)
  | _, _, .cons _ _, .head, _, holds, range, known => holds.1 range known
  | _, _, .cons _ rest, .tail boundVar, input, holds, range, known =>
      get_law_sound rest boundVar input.2 holds.2 range known

end Box

/-- How a binary operation combines its operands' intervals, or nothing where
the operation has no interval arithmetic. -/
@[trust_claim] def BinaryOp.range? :
    {left right result : Ty} → BinaryOp left right result → Option (Range → Range → Option Range)
  | _, _, _, .add _ => some fun left right => some (left.add right)
  | _, _, _, .sub => some fun left right => some (left.sub right)
  | _, _, _, .mul _ => some Range.mul?
  | _, _, _, _ => none

/-- How a unary operation reads its operand's interval, if the operand has one,
or nothing where the operation has no interval arithmetic. A unit-interval
operand lies in `[0, 1]` without one. -/
@[trust_claim] def UnaryOp.range? :
    {operand result : Ty} → UnaryOp operand result → Option (Option Range → Option Range)
  | _, _, .neg => some (Option.map Range.neg)
  | _, _, .clamp => some (Option.map Range.clamp)
  | _, _, @UnaryOp.widen domain _ _ =>
      some fun child => if domain = .unitInterval then some (child.getD ⟨0, 1⟩) else child
  | _, _, _ => none

/-- A binary operation's combined interval holds of its value wherever its
operands' intervals hold of theirs. -/
@[trust_claim] theorem BinaryOp.range?_sound {left right result : Ty}
    (op : BinaryOp left right result) {combine : Range → Range → Option Range}
    (found : BinaryOp.range? op = some combine) {leftRange rightRange range : Range}
    (known : combine leftRange rightRange = some range) {leftValue : left.denote base}
    {rightValue : right.denote base} (leftHolds : leftRange.Bounds left leftValue)
    (rightHolds : rightRange.Bounds right rightValue) :
    range.Bounds result (op.eval base leftValue rightValue) := by
  cases op <;> cases found
  case add => cases known; exact Range.Holds.add leftHolds rightHolds
  case sub => cases known; exact Range.Holds.sub leftHolds rightHolds
  case mul => exact Range.Holds.mul known leftHolds rightHolds

/-- A unary operation's interval holds of its value wherever its operand's
interval, if it has one, holds of the operand. -/
@[trust_claim] theorem UnaryOp.range?_sound {operand result : Ty} (op : UnaryOp operand result)
    {transform : Option Range → Option Range} (found : UnaryOp.range? op = some transform)
    {child : Option Range} {range : Range} (known : transform child = some range)
    {value : operand.denote base}
    (childHolds : ∀ childRange, child = some childRange → childRange.Bounds operand value) :
    range.Bounds result (op.eval base value) := by
  cases op <;> cases found
  case neg =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.neg (childHolds childRange rfl)
  case clamp =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.clamp (childHolds childRange rfl)
  case widen domain target inclusion =>
    dsimp only at known
    by_cases unit : domain = .unitInterval
    · subst unit
      rw [ite_eq_left rfl] at known
      cases child with
      | none =>
        cases known
        exact Range.Holds.unit ⟨value.val, value.property⟩
      | some childRange =>
        cases known
        exact childHolds _ rfl
    · rw [ite_eq_right unit] at known
      exact childHolds _ known

/-- Interval arithmetic is valid directly on the existing semantic binary
morphisms, without a carrier for the surrounding context. -/
@[trust_claim] theorem BinaryOp.range?_law_sound {left right result : Ty}
    (op : BinaryOp left right result) {combine : Range → Range → Option Range}
    (found : BinaryOp.range? op = some combine) {leftRange rightRange range : Range}
    (known : combine leftRange rightRange = some range)
    {leftValue : (Meaning.Space.Types.space left).Carrier}
    {rightValue : (Meaning.Space.Types.space right).Carrier}
    (leftHolds : leftRange.LawBounds left leftValue)
    (rightHolds : rightRange.LawBounds right rightValue) :
    range.LawBounds result (Meaning.Space.Operations.binaryValue op (leftValue, rightValue)) := by
  cases op <;> cases found
  case add => cases known; exact Range.Holds.add leftHolds rightHolds
  case sub => cases known; exact Range.Holds.sub leftHolds rightHolds
  case mul => exact Range.Holds.mul known leftHolds rightHolds

/-- Interval arithmetic for the semantic unary morphisms. -/
@[trust_claim] theorem UnaryOp.range?_law_sound {operand result : Ty} (op : UnaryOp operand result)
    {transform : Option Range → Option Range} (found : UnaryOp.range? op = some transform)
    {child : Option Range} {range : Range} (known : transform child = some range)
    {value : (Meaning.Space.Types.space operand).Carrier}
    (childHolds : ∀ childRange, child = some childRange → childRange.LawBounds operand value) :
    range.LawBounds result (Meaning.Space.Operations.unaryValue op value) := by
  cases op <;> cases found
  case neg =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.neg (childHolds childRange rfl)
  case clamp =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.clamp (childHolds childRange rfl)
  case widen domain target inclusion =>
    dsimp only at known
    by_cases unit : domain = .unitInterval
    · subst unit
      rw [ite_eq_left rfl] at known
      cases child with
      | none =>
        cases known
        exact Range.Holds.unit ⟨value.val, value.property⟩
      | some childRange =>
        cases known
        exact childHolds _ rfl
    · rw [ite_eq_right unit] at known
      exact childHolds _ known

/-- The interval a phrase's value lies in, read from its syntax, or nothing
where the phrase leaves the fragment. Only value phrases have one. -/
@[trust_claim] def rangeOf :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Box context → Option Range
  | _, _, .var boundVar, box => box.get boundVar
  | _, _, .literal form value, _ => (form.rat? value).map .point
  | _, _, .ite _ left right, box =>
      do
        let left ← rangeOf left box
        let right ← rangeOf right box
        pure (left.hull right)
  | _, _, .binary op left right, box =>
      do
        let combine ← BinaryOp.range? op
        let left ← rangeOf left box
        let right ← rangeOf right box
        combine left right
  | _, _, .unary op child, box =>
      do
        let transform ← UnaryOp.range? op
        transform (rangeOf child box)
  | _, _, .tabulate body, box => rangeOf body (.cons none box)
  | _, _, .tensorIndex tensor _, box => rangeOf tensor box
  | _, _, @Phrase.reduce _ shape _ .sum numeric tensor, box =>
      if numeric.domain = .all then
        (rangeOf tensor box).map (Range.scale (Shape.enumerate shape).length)
      else none
  | _, _, _, _ => none

/-- What a range says of a phrase's denotation at one environment. Only a value
phrase is constrained. -/
def RangeHolds (range : Range) {context : Ctx} :
    (judgment : Judgment) → JDen base context judgment → Env base context → Prop
  | .val ty, denotation, environment => range.Bounds ty (denotation environment)
  | _, _, _ => True

/-- The range read off a phrase holds of its evaluation in every environment
the box describes. -/
@[trust_claim] theorem rangeOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (box : Box context) (environment : Env base context),
      box.Holds environment →
        ∀ range,
          rangeOf phrase box = some range →
            RangeHolds range judgment (phrase.eval base pure) environment := by
  induction phrase with
  | var boundVar =>
      intro _ box environment holds range known
      simp only [RangeHolds, phrase_eval]
      exact Box.get_sound box boundVar environment holds range known
  | literal form value =>
      intro _ _ _ _ range known
      simp only [RangeHolds, phrase_eval]
      cases form <;> try (simp [rangeOf, LiteralForm.rat?] at known; done)
      simp only [rangeOf, LiteralForm.rat?, Option.map_some, Option.some.injEq] at known
      subst known
      exact Range.Holds.point value.val
  | ite condition left right _ leftIH rightIH =>
      intro pure box environment holds range known
      cases leftKnown : rangeOf left box with
      | none => simp [rangeOf, leftKnown] at known
      | some leftRange =>
          cases rightKnown : rangeOf right box with
          | none => simp [rangeOf, leftKnown, rightKnown] at known
          | some rightRange =>
              simp [rangeOf, leftKnown, rightKnown] at known
              subst known
              have leftHolds :=
                leftIH (Pure.left (Pure.right pure)) box environment holds leftRange leftKnown
              have rightHolds :=
                rightIH (Pure.right (Pure.right pure)) box environment holds rightRange rightKnown
              unfold RangeHolds at leftHolds rightHolds ⊢
              simp only [phrase_eval]
              split
              · exact Range.Bounds.widen (Range.within_hull_left _ _) _ _ leftHolds
              · exact Range.Bounds.widen (Range.within_hull_right _ _) _ _ rightHolds
  | binary op left right leftIH rightIH =>
      intro pure box environment holds range known
      simp only [RangeHolds, phrase_eval]
      cases found : BinaryOp.range? op with
      | none => simp [rangeOf, found] at known
      | some combine =>
          cases leftKnown : rangeOf left box with
          | none => simp [rangeOf, found, leftKnown] at known
          | some leftRange =>
              cases rightKnown : rangeOf right box with
              | none => simp [rangeOf, found, leftKnown, rightKnown] at known
              | some rightRange =>
                  simp [rangeOf, found, leftKnown, rightKnown] at known
                  exact BinaryOp.range?_sound op found known
                    (leftIH (Pure.left pure) box environment holds leftRange leftKnown)
                    (rightIH (Pure.right pure) box environment holds rightRange rightKnown)
  | unary op child childIH =>
      intro pure box environment holds range known
      simp only [RangeHolds, phrase_eval]
      cases found : UnaryOp.range? op with
      | none => simp [rangeOf, found] at known
      | some transform =>
          simp [rangeOf, found] at known
          exact UnaryOp.range?_sound op found known (childIH pure box environment holds)
  | tabulate body bodyIH =>
      intro pure box environment holds range known
      simp only [RangeHolds, phrase_eval]
      exact fun index =>
        bodyIH pure (.cons none box) (index, environment)
          (And.intro (fun _ absent => nomatch absent) holds) range known
  | tensorIndex tensor index tensorIH _ =>
      intro pure box environment holds range known
      simp only [RangeHolds, phrase_eval]
      exact tensorIH (Pure.left pure) box environment holds range known
        (index.eval base (Pure.right pure) environment)
  | reduce op numeric tensor tensorIH =>
      intro pure box environment holds range known
      simp only [RangeHolds, phrase_eval]
      cases op <;> cases numeric <;> rename_i domain row
      all_goals try (simp [rangeOf, Numeric.domain] at known; done)
      by_cases isAll : domain = .all
      case neg => simp [rangeOf, Numeric.domain, isAll] at known
      subst isAll
      cases tensorKnown : rangeOf tensor box with
      | none => simp [rangeOf, tensorKnown] at known
      | some tensorRange =>
          simp only [rangeOf, Numeric.domain, tensorKnown, ite_true, Option.map_some,
            Option.some.injEq] at known
          subst known
          exact Range.Holds.foldRefined (tensor.eval base pure environment)
            (tensorIH pure box environment holds tensorRange tensorKnown) _
  | _ =>
      intro _ _ _ _ _ known
      simp [rangeOf] at known

open Meaning.Safe.Meaning (meaning)

/-- Only a value judgment carries a scalar range. -/
def LawRangeHolds (range : Range) :
    (judgment : Judgment) → (Meaning.Space.Values.judgmentSpace judgment).Carrier → Prop
  | .val ty, value => range.LawBounds ty value
  | _, _ => True

/-- The range analysis bounds the meaning of a phrase on any region where it is
safe, at every environment of the region satisfying its box. A conditional's
branches are read on the parts of the region its condition selects, and a
tensor's body under its index binder. -/
@[trust_claim] theorem rangeOf_lawOn_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (region : Meaning.Safe.Region context) (safe : Meaning.Safe phrase region) (box : Box context)
      (point : region.space.Carrier),
      box.LawHolds point.val →
        ∀ range,
          rangeOf phrase box = some range →
            LawRangeHolds range judgment (Meaning.Safe.meaningOn phrase region safe point) := by
  induction phrase with
  | var boundVar =>
      intro _ safe box point holds range known
      rw [Meaning.Safe.varOn_apply boundVar safe point]
      exact Box.get_law_sound box boundVar point.val holds range known
  | literal form value =>
      intro _ safe _ point _ range known
      cases form <;> try (simp [rangeOf, LiteralForm.rat?] at known; done)
      simp only [rangeOf, LiteralForm.rat?, Option.map_some, Option.some.injEq] at known
      subst known
      rw [Meaning.Safe.literalOn_apply _ value safe point]
      exact Range.Holds.point value.val
  | ite condition left right _ leftIH rightIH =>
      intro region safe box point holds range known
      cases leftKnown : rangeOf left box with
      | none => simp [rangeOf, leftKnown] at known
      | some leftRange =>
          cases rightKnown : rangeOf right box with
          | none => simp [rangeOf, leftKnown, rightKnown] at known
          | some rightRange =>
              simp [rangeOf, leftKnown, rightKnown] at known
              subst known
              cases tagged : Meaning.Safe.meaningOn condition region safe.ite_condition point
              · rw [Meaning.Safe.Region.iteOn_false condition left right safe safe.ite_condition
                    safe.ite_second point tagged]
                exact Range.LawBounds.widen (Range.within_hull_right _ _) _ _
                  (rightIH _ safe.ite_second box _ holds rightRange rightKnown)
              · rw [Meaning.Safe.Region.iteOn_true condition left right safe safe.ite_condition
                    safe.ite_first point tagged]
                exact Range.LawBounds.widen (Range.within_hull_left _ _) _ _
                  (leftIH _ safe.ite_first box _ holds leftRange leftKnown)
  | binary op left right leftIH rightIH =>
      intro region safe box point holds range known
      cases found : BinaryOp.range? op with
      | none => simp [rangeOf, found] at known
      | some combine =>
          cases leftKnown : rangeOf left box with
          | none => simp [rangeOf, found, leftKnown] at known
          | some leftRange =>
              cases rightKnown : rangeOf right box with
              | none => simp [rangeOf, found, leftKnown, rightKnown] at known
              | some rightRange =>
                  simp [rangeOf, found, leftKnown, rightKnown] at known
                  rw [Meaning.Safe.binaryOn_apply op left right safe safe.binary_left
                      safe.binary_right]
                  exact BinaryOp.range?_law_sound op found known
                    (leftIH region safe.binary_left box point holds leftRange leftKnown)
                    (rightIH region safe.binary_right box point holds rightRange rightKnown)
  | unary op child childIH =>
      intro region safe box point holds range known
      cases found : UnaryOp.range? op with
      | none => simp [rangeOf, found] at known
      | some transform =>
          simp [rangeOf, found] at known
          rw [Meaning.Safe.unaryOn_apply op child safe safe.unary_operand]
          exact UnaryOp.range?_law_sound op found known
            (childIH region safe.unary_operand box point holds)
  | tabulate body bodyIH =>
      intro region safe box point holds range known index
      rw [Meaning.Safe.tabulateOn_apply body safe safe.tabulate_body point index]
      exact bodyIH (region.extend _) safe.tabulate_body (.cons none box) _
        ⟨(fun _ absent => nomatch absent), holds⟩ range known
  | tensorIndex tensor index tensorIH _ =>
      intro region safe box point holds range known
      rw [Meaning.Safe.tensorIndexOn_apply tensor index safe safe.tensorIndex_tensor
          safe.tensorIndex_index]
      exact tensorIH region safe.tensorIndex_tensor box point holds range known
        (Meaning.Safe.meaningOn index region safe.tensorIndex_index point)
  | reduce op numeric tensor tensorIH =>
      intro region safe box point holds range known
      cases op <;> cases numeric <;> rename_i domain row
      all_goals try (simp [rangeOf, Numeric.domain] at known; done)
      by_cases isAll : domain = .all
      case neg => simp [rangeOf, Numeric.domain, isAll] at known
      subst isAll
      cases tensorKnown : rangeOf tensor box with
      | none => simp [rangeOf, tensorKnown] at known
      | some tensorRange =>
          simp only [rangeOf, Numeric.domain, tensorKnown, ite_true, Option.map_some,
            Option.some.injEq] at known
          subst known
          rw [Meaning.Safe.reduceOn_apply _ _ tensor safe safe.reduce_child]
          exact Range.Holds.foldRefined
            (Meaning.Safe.meaningOn tensor region safe.reduce_child point)
            (tensorIH region safe.reduce_child box point holds tensorRange tensorKnown) _
  | _ =>
      intro _ _ _ _ _ _ known
      simp [rangeOf] at known

/-- The range analysis bounds the global meaning of a phrase safe everywhere at
every semantic environment satisfying its box. -/
@[trust_claim] theorem rangeOf_law_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (safe : Meaning.Safe phrase Probability.Measure.Set.univ)
    (box : Box context) (input : (Meaning.Space.Types.environment context).Carrier)
    (holds : box.LawHolds input) (range : Range) (known : rangeOf phrase box = some range) :
    LawRangeHolds range judgment (meaning phrase safe input) := by
  rw [Meaning.Safe.Meaning.meaning_apply]
  exact rangeOf_lawOn_sound phrase Probability.Measure.Set.univ safe box _ holds range known

end RePPL.Inference.Density.Range.Interval

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
