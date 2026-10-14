import RePPL.Ag.Continuous.Tools
import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Ranges of real Church values, derived from the values themselves.

A bound on a weight or an integrand is a fact about a value's syntax: a weight
spelled `if c then 0 else 1` lies in `[0, 1]` whatever `c` is. `rangeOf` reads
that fact off the value as a closed rational interval, and `rangeOf_sound` says
once, by induction on the phrase, that the value's evaluation lies in it. A
bound at a particular weight is then this theorem and a computation over
rationals, so no bound is written by hand.

The interval arithmetic covers literals, `ite` (whatever its condition), sums,
differences, negation, products of ranges at or above zero, the unit
interval's inclusion, tensor sums, and tensor entries. A nonnegative value's
range is the range of the real it names, so a likelihood spelled with
nonnegative literals, sums and products, or clamped from a real by `toNNReal`,
reads its range through the inclusion `nnrealToReal`. Anything else, such as a
division or an analytic function, has no range, and a refusal names it.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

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
  if 0 ≤ left.low ∧ 0 ≤ right.low then
    some ⟨left.low * right.low, left.high * right.high⟩
  else
    none

/-- The interval of sums of `count` values, each in the interval. -/
def scale : Nat → Range → Range
  | 0, _ => point 0
  | count + 1, range => range.add (scale count range)

/-- The interval of a real clamped at zero from below. -/
def clamp (range : Range) : Range :=
  ⟨if 0 ≤ range.low then range.low else 0, if 0 ≤ range.high then range.high else 0⟩

/-- The larger of the magnitudes of the two ends, which bounds the magnitude of
every real in the interval. -/
def magnitude (range : Range) : Rat :=
  if -range.low ≤ range.high then range.high else -range.low

/-- One interval lies inside another. -/
def Within (inner outer : Range) : Prop :=
  outer.low ≤ inner.low ∧ inner.high ≤ outer.high

/-- A real lies in the interval. -/
def Holds (range : Range) (value : Carrier) : Prop :=
  le (selection.ofRat range.low) value ∧ le value (selection.ofRat range.high)

/-- What an interval says of a value of each type: a real lies in it, the real
a unit-interval or nonnegative value names does, and so does every entry of a
tensor. Other
types carry no range. -/
def Bounds (range : Range) : (ty : Ty) → ty.denote base → Prop
  | .real, value => range.Holds value
  | .unitInterval, value => range.Holds value.val
  | .nnreal, value => range.Holds (NNReal.toReal value)
  | .positive, value => range.Holds value.val
  | .tensor _ element, value => ∀ index, range.Bounds element (value index)
  | _, _ => True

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
    ∀ value, inner.Bounds ty value → outer.Bounds ty value := by
  induction ty with
  | real => exact fun _ holds => Holds.widen within holds
  | unitInterval => exact fun _ holds => Holds.widen within holds
  | nnreal => exact fun _ holds => Holds.widen within holds
  | positive => exact fun _ holds => Holds.widen within holds
  | tensor _ element elementIH => exact fun value holds index => elementIH (value index) (holds index)
  | _ => exact fun _ _ => True.intro

theorem zero_le_ofRat {bound : Rat} (below : 0 ≤ bound) : le zero (selection.ofRat bound) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff _ _).mpr below

theorem Holds.point (value : Rat) : (point value).Holds (selection.ofRat value) :=
  And.intro (le_refl _) (le_refl _)

theorem Holds.add {left right : Range} {first second : Carrier} (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) : (left.add right).Holds (Construction.Dedekind.add first second) := by
  unfold Range.add Holds
  rw [ofRat_add, ofRat_add]
  exact And.intro (add_le_add firstHolds.1 secondHolds.1) (add_le_add firstHolds.2 secondHolds.2)

theorem Holds.neg {range : Range} {value : Carrier} (holds : range.Holds value) :
    range.neg.Holds (Construction.Dedekind.neg value) := by
  unfold Range.neg Holds
  rw [ofRat_neg, ofRat_neg]
  exact And.intro (neg_le_neg_iff.mpr holds.2) (neg_le_neg_iff.mpr holds.1)

theorem Holds.sub {left right : Range} {first second : Carrier} (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) : (left.sub right).Holds (Construction.Dedekind.sub first second) := by
  rw [sub_eq_add_neg]
  exact Holds.add firstHolds (Holds.neg secondHolds)

@[trust_claim] theorem Holds.mul {left right product : Range} {first second : Carrier}
    (known : left.mul? right = some product) (firstHolds : left.Holds first)
    (secondHolds : right.Holds second) : product.Holds (Construction.Dedekind.mul first second) := by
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
      (range.scale indices.length).Holds
        (indices.foldr (fun index total => Construction.Dedekind.add (entry index) total) (selection.ofRat 0))
  | [] => Holds.point 0
  | index :: rest => Holds.add (each index) (Holds.fold entry each rest)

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
        exact absurd ((ofRat_le_iff 0 _).mp (by rw [ofRat_zero]; exact le_trans nonnegative holds.2))
          negative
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
@[trust_claim] theorem Holds.magnitude {range : Range} {value : Carrier} (holds : range.Holds value) :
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
      (∀ known, range = some known → known.Bounds ty environment.1) ∧
        rest.Holds environment.2

theorem unknown_holds : (context : Ctx) → (environment : Env base context) →
    (unknown context).Holds environment
  | [], _ => True.intro
  | _ :: context, environment =>
      And.intro (fun _ absent => nomatch absent) (unknown_holds context environment.2)

@[trust_claim] theorem get_sound : {context : Ctx} → {ty : Ty} → (box : Box context) →
    (boundVar : Var context ty) → (environment : Env base context) → box.Holds environment →
    ∀ range, box.get boundVar = some range → range.Bounds ty (boundVar.get base environment)
  | _, _, .cons _ _, .head, _, holds, range, known => holds.1 range known
  | _, _, .cons _ rest, .tail boundVar, environment, holds, range, known =>
      get_sound rest boundVar environment.2 holds.2 range known

end Box

/-- How a binary operation combines its operands' intervals, or nothing where
the operation has no interval arithmetic. -/
@[trust_claim] def BinaryOp.range? : {left right result : Ty} → BinaryOp left right result →
    Option (Range → Range → Option Range)
  | _, _, _, .realAdd | _, _, _, .nnrealAdd => some fun left right => some (left.add right)
  | _, _, _, .realSub => some fun left right => some (left.sub right)
  | _, _, _, .realMul | _, _, _, .nnrealMul => some Range.mul?
  | _, _, _, _ => none

/-- How a unary operation reads its operand's interval, if the operand has one,
or nothing where the operation has no interval arithmetic. A unit-interval
operand lies in `[0, 1]` without one. -/
@[trust_claim] def UnaryOp.range? : {operand result : Ty} → UnaryOp operand result →
    Option (Option Range → Option Range)
  | _, _, .realNeg => some (Option.map Range.neg)
  | _, _, .toNNReal => some (Option.map Range.clamp)
  | _, _, .nnrealToReal | _, _, .positiveToReal | _, _, .positiveToNNReal => some id
  | _, _, .intervalToReal | _, _, .intervalToNNReal =>
      some fun child => some (child.getD ⟨0, 1⟩)
  | _, _, _ => none

/-- A binary operation's combined interval holds of its value wherever its
operands' intervals hold of theirs. -/
@[trust_claim] theorem BinaryOp.range?_sound {left right result : Ty}
    (op : BinaryOp left right result) {combine : Range → Range → Option Range}
    (found : BinaryOp.range? op = some combine) {leftRange rightRange range : Range}
    (known : combine leftRange rightRange = some range)
    {leftValue : left.denote base} {rightValue : right.denote base}
    (leftHolds : leftRange.Bounds left leftValue)
    (rightHolds : rightRange.Bounds right rightValue) :
    range.Bounds result (op.eval base leftValue rightValue) := by
  cases op <;> cases found
  case realAdd | nnrealAdd => cases known; exact Range.Holds.add leftHolds rightHolds
  case realSub => cases known; exact Range.Holds.sub leftHolds rightHolds
  case realMul | nnrealMul => exact Range.Holds.mul known leftHolds rightHolds

/-- A unary operation's interval holds of its value wherever its operand's
interval, if it has one, holds of the operand. -/
@[trust_claim] theorem UnaryOp.range?_sound {operand result : Ty} (op : UnaryOp operand result)
    {transform : Option Range → Option Range} (found : UnaryOp.range? op = some transform)
    {child : Option Range} {range : Range} (known : transform child = some range)
    {value : operand.denote base}
    (childHolds : ∀ childRange, child = some childRange → childRange.Bounds operand value) :
    range.Bounds result (op.eval base value) := by
  cases op <;> cases found
  case realNeg =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.neg (childHolds childRange rfl)
  case toNNReal =>
    cases child with
    | none => cases known
    | some childRange => cases known; exact Range.Holds.clamp (childHolds childRange rfl)
  case intervalToReal | intervalToNNReal =>
    cases child with
    | none => cases known; exact Range.Holds.unit value
    | some childRange => cases known; exact childHolds childRange rfl
  case nnrealToReal | positiveToReal | positiveToNNReal => exact childHolds range known

/-- The interval a phrase's value lies in, read from its syntax, or nothing
where the phrase leaves the fragment. Only value phrases have one. -/
@[trust_claim] def rangeOf : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Box context → Option Range
  | _, _, .var boundVar, box => box.get boundVar
  | _, _, .real value, _ => some (.point value)
  | _, _, .nnrat value, _ => some (.point value.val)
  | _, _, .positive value, _ => some (.point value.val)
  | _, _, .ite _ left right, box => do
      let left ← rangeOf left box
      let right ← rangeOf right box
      pure (left.hull right)
  | _, _, .binary op left right, box => do
      let combine ← BinaryOp.range? op
      let left ← rangeOf left box
      let right ← rangeOf right box
      combine left right
  | _, _, .unary op child, box => do
      let transform ← UnaryOp.range? op
      transform (rangeOf child box)
  | _, _, .tabulate body, box => rangeOf body (.cons none box)
  | _, _, .tensorIndex tensor _, box => rangeOf tensor box
  | _, _, @Phrase.reduce _ shape _ .sum .real tensor, box =>
      (rangeOf tensor box).map (Range.scale (Shape.enumerate shape).length)
  | _, _, _, _ => none

/-- What a range says of a phrase's denotation at one environment. Only a value
phrase is constrained. -/
def RangeHolds (range : Range) {context : Ctx} :
    (judgment : Judgment) → JDen base context judgment → Env base context → Prop
  | .val ty, denotation, environment => range.Bounds ty (denotation environment)
  | _, _, _ => True

/-- The range read off a phrase holds of its evaluation in every environment
the box describes. -/
@[trust_claim] theorem rangeOf_sound {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (box : Box context) (environment : Env base context),
      box.Holds environment → ∀ range, rangeOf phrase box = some range →
        RangeHolds range judgment (phrase.eval base pure) environment := by
  induction phrase with
  | var boundVar =>
      intro _ box environment holds range known
      exact Box.get_sound box boundVar environment holds range known
  | real value =>
      intro _ _ _ _ range known
      cases known
      exact Range.Holds.point value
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
          have leftHolds := leftIH (Pure.left (Pure.right pure)) box environment holds
            leftRange leftKnown
          have rightHolds := rightIH (Pure.right (Pure.right pure)) box environment holds
            rightRange rightKnown
          unfold RangeHolds at leftHolds rightHolds ⊢
          simp only [Phrase.eval]
          split
          · exact Range.Bounds.widen (Range.within_hull_left _ _) _ _ leftHolds
          · exact Range.Bounds.widen (Range.within_hull_right _ _) _ _ rightHolds
  | binary op left right leftIH rightIH =>
      intro pure box environment holds range known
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
      cases found : UnaryOp.range? op with
      | none => simp [rangeOf, found] at known
      | some transform =>
        simp [rangeOf, found] at known
        exact UnaryOp.range?_sound op found known
          (childIH pure box environment holds)
  | nnrat value =>
      intro _ _ _ _ range known
      cases known
      exact Range.Holds.point value.val
  | positive value =>
      intro _ _ _ _ range known
      cases known
      exact Range.Holds.point value.val
  | tabulate body bodyIH =>
      intro pure box environment holds range known
      exact fun index => bodyIH pure (.cons none box) (index, environment)
        (And.intro (fun _ absent => nomatch absent) holds) range known
  | tensorIndex tensor index tensorIH _ =>
      intro pure box environment holds range known
      exact tensorIH (Pure.left pure) box environment holds range known
        (index.eval base (Pure.right pure) environment)
  | reduce op numeric tensor tensorIH =>
      intro pure box environment holds range known
      cases op <;> cases numeric <;> try (simp [rangeOf] at known; done)
      cases tensorKnown : rangeOf tensor box with
      | none => simp [rangeOf, tensorKnown] at known
      | some tensorRange =>
        simp only [rangeOf, tensorKnown, Option.map_some, Option.some.injEq] at known
        subst known
        exact Range.Holds.fold (tensor.eval base pure environment)
          (tensorIH pure box environment holds tensorRange tensorKnown) _
  | _ =>
      intro _ _ _ _ _ known
      simp [rangeOf] at known

/-- A real Church weight whose range tops out above zero has a `ChurchBound`:
the top of the range, as a literal. The range is read with nothing known of the
draw or the inputs, so the bound holds everywhere. -/
@[trust_claim] noncomputable def ChurchBound.ofRange {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} (weightPure : Pure weight)
    (weightMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) .real weight
      weightPure)
    {range : Range} (known : rangeOf weight (Box.unknown _) = some range)
    (positive : 0 < range.high) : ChurchBound environment result weight where
  weight_pure := weightPure
  weight_measurable := weightMeasurable
  bound := .real range.high
  bound_pure := rfl
  bound_measurable := ValueMeasurable.real environment range.high
  positive _ := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr positive
  dominates input sampled :=
    (rangeOf_sound weight weightPure (Box.unknown _) (sampled, input)
      (Box.unknown_holds _ _) range known).2

/-- A real Church integrand with a range has an `IntegrandBound`: the range's
magnitude, as a constant. -/
@[trust_claim] noncomputable def IntegrandBound.ofRange {context : Ctx} {ty : Ty}
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) {range : Range}
    (known : rangeOf integrand (Box.unknown _) = some range) : IntegrandBound integrand where
  integrand_pure := integrandPure
  bound _ := selection.ofRat range.magnitude
  below input sample :=
    (Range.Holds.magnitude (rangeOf_sound integrand integrandPure (Box.unknown _)
      (sample, input) (Box.unknown_holds _ _) range known)).1
  above input sample :=
    (Range.Holds.magnitude (rangeOf_sound integrand integrandPure (Box.unknown _)
      (sample, input) (Box.unknown_holds _ _) range known)).2

/-- The expectation of an integrand under a program that ends in a return,
bounded only where the return can land. The program is a prefix followed by
`ret tail`, so its law is the prefix's law pushed through `tail`. The tail's
range, read with nothing known, bounds the returned value; the integrand's range
read with that value known bounds the integrand at every sample the program can
return, although not necessarily at every value of its type. -/
@[trust_claim] noncomputable def ChurchExpectation.throughReturn {context : Ctx} {first ty : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : context ⊢ Prob first}
    (prefixSampler : Interpretation environment firstType source)
    {tail : (context, first) ⊢ ty} {tailPure : Pure tail}
    (tailMeasurable : ValueMeasurable (FirstOrderContext.cons firstType environment) result tail
      tailPure)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (integrandMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) .real
      integrand integrandPure)
    {tailRange range : Range} (tailKnown : rangeOf tail (Box.unknown _) = some tailRange)
    (known : rangeOf integrand (.cons (some tailRange) (Box.unknown _)) = some range) :
    ChurchExpectation (prefixSampler.bind (Interpretation.ret tail tailMeasurable)) integrand
      integrandPure :=
  have bounded := fun (input : Env base context) (sampled : first.denote base) =>
    Range.Holds.magnitude (rangeOf_sound integrand integrandPure
      (.cons (some tailRange) (Box.unknown _))
      (tail.eval base tailPure (sampled, input), input)
      (And.intro
        (fun _ same => by
          cases same
          exact rangeOf_sound tail tailPure (Box.unknown _) (sampled, input)
            (Box.unknown_holds _ _) tailRange tailKnown)
        (Box.unknown_holds _ input))
      range known)
  have integrandAt : ∀ input : Env base context, MeasurableMap result.space borel
      (fun sample => integrand.eval base integrandPure (sample, input)) := fun input =>
    MeasurableMap.comp integrandMeasurable
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant _ _ input))
  have tailAt : ∀ input : Env base context, MeasurableMap firstType.space result.space
      (fun sampled => tail.eval base tailPure (sampled, input)) := fun input =>
    MeasurableMap.comp tailMeasurable
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input))
  have exists_integral := fun input : Env base context =>
    hasRealIntegral_of_bounded (prefixSampler.probability input)
      (MeasurableMap.comp (integrandAt input) (tailAt input))
      (fun sampled => (bounded input sampled).1) (fun sampled => (bounded input sampled).2)
  { value := fun input => Classical.choose (exists_integral input)
    integral := fun input => by
      rw [Interpretation.bind_ret_apply prefixSampler tail tailMeasurable input]
      exact HasRealIntegral.map (tailAt input) (integrandAt input)
        (Classical.choose_spec (exists_integral input)) }

/-- Conditioning on a nonnegative likelihood and on its clamped real reading
give one normalized kernel: at every draw the two score the same weight. A
rejection site spelled with a nonnegative likelihood is delivered through this,
at the real weight `nnrealToReal` reads. -/
@[trust_claim] theorem normalize_condition_clamped {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (likelihood : (context, ty) ⊢ ℝ≥0)
    (left : Interpretation environment result (.normalize (Code.condition source likelihood)))
    (right : Interpretation environment result
      (.normalize (Code.condition source (Val.toNNReal (Val.nnrealToReal likelihood))))) :
    ⟦left⟧ = ⟦right⟧ := by
  obtain ⟨leftSource, leftDerivation, leftReady, leftEqual⟩ := left.derivation
  obtain ⟨rightSource, rightDerivation, rightReady, rightEqual⟩ := right.derivation
  have leftConditioned := leftDerivation
  obtain ⟨_, proposal, _, proposalDerivation, continuationDerivation, _⟩ := leftDerivation
  obtain ⟨_, _, _, scoreDerivation, _, _⟩ := continuationDerivation
  obtain ⟨_, measurable, _⟩ := scoreDerivation
  let proposalInterpretation : Interpretation environment result source :=
    ⟨proposal, proposalDerivation⟩
  have leftKernel : leftSource.kernel =
      (proposalInterpretation.condition likelihood measurable).meaning.kernel :=
    Interpretation.unique ⟨leftSource, leftConditioned⟩ _
  have rightKernel : rightSource.kernel =
      (proposalInterpretation.condition (Val.toNNReal (Val.nnrealToReal likelihood))
        (ValueMeasurable.toNNReal (ValueMeasurable.nnrealToReal measurable))).meaning.kernel :=
    Interpretation.unique ⟨rightSource, rightDerivation⟩ _
  have same : leftSource.kernel = rightSource.kernel := by
    rw [leftKernel, rightKernel]
    apply Kernel.ext
    intro input
    rw [Interpretation.condition_apply, Interpretation.condition_apply]
    congr 1
    funext sampled
    rw [toNNReal_nnrealToReal_eval]
  have normalized : ∀ (first second : Meaning environment result .sfin)
      (firstReady : first.NormalizeReady) (secondReady : second.NormalizeReady),
      first.kernel = second.kernel →
        (first.normalize firstReady).kernel = (second.normalize secondReady).kernel := by
    intro first second firstReady secondReady equal
    cases first
    cases second
    cases equal
    rfl
  show left.meaning.kernel = right.meaning.kernel
  rw [leftEqual, rightEqual]
  exact normalized _ _ _ _ same

section Reading

open Lean Meta

/-- A rational as the expression `Rat.divInt num den`, which kernel reduction
normalizes to the same rational `rangeOf` computes. -/
def ratExpr (value : Rat) : Expr :=
  mkApp2 (mkConst ``Rat.divInt) (toExpr value.num) (toExpr (value.den : Int))

/-- An interval as an expression. -/
def Range.toExpr (range : Range) : Expr :=
  mkApp2 (mkConst ``Range.mk) (ratExpr range.low) (ratExpr range.high)

/-- A natural number a closed term reduces to. -/
private partial def reduceNat? (term : Expr) : MetaM (Option Nat) := do
  match ← whnf term with
  | .lit (.natVal value) => return some value
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) previous => return (← reduceNat? previous).map (· + 1)
  | _ => return none

/-- An integer a closed term reduces to. -/
private def reduceInt? (term : Expr) : MetaM (Option Int) := do
  match (← whnf term).getAppFnArgs with
  | (``Int.ofNat, #[value]) => return (← reduceNat? value).map Int.ofNat
  | (``Int.negSucc, #[value]) => return (← reduceNat? value).map Int.negSucc
  | _ => return none

/-- A rational a closed term reduces to. -/
private def reduceRat? (term : Expr) : MetaM (Option Rat) := do
  let (``Rat.mk', #[num, den, _, _]) := (← whnf term).getAppFnArgs | return none
  let some num ← reduceInt? num | return none
  let some den ← reduceNat? den | return none
  return some (Rat.divInt num den)

/-- Run `rangeOf` on a closed value by definitional reduction. The result is
only a guide: every use restates it as a literal that kernel reduction checks. -/
def reduceRange? (computation : Expr) : MetaM (Option Range) :=
  withTransparency .all do
    match (← whnf computation).getAppFnArgs with
    | (``Option.some, #[_, range]) =>
      let (``Range.mk, #[low, high]) := (← whnf range).getAppFnArgs | return none
      let some low ← reduceRat? low | return none
      let some high ← reduceRat? high | return none
      return some ⟨low, high⟩
    | _ => return none

/-- The range `rangeOf` reads from a closed value under a box, or nothing where
the value is open or leaves the fragment. -/
def readRangeIn? (value box : Expr) : MetaM (Option Range) := do
  let value ← instantiateMVars value
  let box ← instantiateMVars box
  if value.hasFVar || value.hasMVar || box.hasFVar || box.hasMVar then
    return none
  try reduceRange? (← mkAppM ``rangeOf #[value, box]) catch _ => return none

/-- The context a value phrase is typed in. -/
def valueContext? (value : Expr) : MetaM (Option Expr) := do
  let (``Ch.Phrase, #[context, _]) := (← whnf (← inferType value)).getAppFnArgs
    | return none
  return some context

/-- The range of a value with nothing known of its context. -/
def readRange? (value : Expr) : MetaM (Option Range) := do
  let some context ← valueContext? value | return none
  readRangeIn? value (← mkAppM ``Box.unknown #[context])

end Reading

end RePPL.Ag.Continuous
