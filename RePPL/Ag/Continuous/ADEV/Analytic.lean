import RePPL.Ag.Continuous.ADEV.Envelope
import RePPL.Ag.Continuous.ADEV.Integrability
import Problib.Analysis.Real.Leibniz
import Problib.Measure.Uniform.Moment
import Trust.Claim

/-! Envelopes of a value, read off its syntax.

`envelopeOf` reads three symbolic bounds off a real value: a size at every
input, and a value and a slope near zero along related curves. A bound is a sum
or product of rational literals, of a moving coordinate's size `|θ|` (at a dual
input, its value's size `|θ₀|`), and of its speed `|d| + 1`. The fragment is
the bounded polynomial one: real literals, unit-interval literals, variables of
real, nonnegative, positive or unit-interval type, the embeddings between those
types, negation, sums, differences and products. Anything else, a division, an
analytic function, a comparison, an `ite`, a binder, has no envelope, and the
analysis returns `none` rather than a weaker claim.

`envelopeOf_sound` says once, by induction on the phrase, that the bounds hold
(`Envelope.Holds`), and `envelopeOf_admissible` that every value with an
envelope is admissible, since the fragment has no row with a condition of its
own. A bound is a tree in the phrase's nodes. A product node holds its
children's value bounds twice, so a chain of `n` products has bounds with
`O(n²)` nodes; the analysis is otherwise one pass.

At a uniform draw site the draw sits at the head of the context, at
unit-interval type, so it has no coordinate: its bounds are the literal one and
zero. `Envelope.site` turns an envelope of the returned value into a
`SiteEnvelope`, with the neighborhood the moving coordinates give, uniform in
the draw. `Envelope.dominated` is then the uniform rule's premise,
`Envelope.interchange` is the Leibniz rule at the site with no derivative
premise, and `BindIntegrable.ofReturn` builds the bind's five integrability
fields for `u ~ Uniform; return e`. -/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

variable {side : Side}

/-! ### Coordinates and bounds -/

/-- A moving coordinate of a context: a variable whose dual carries a tangent. -/
inductive Coordinate (context : Ctx) : Type
  | real (boundVar : Var context .real)
  | nnreal (boundVar : Var context .nnreal)
  | positive (boundVar : Var context .positive)

namespace Coordinate

variable {context : Ctx}

/-- The real a coordinate names at an input. -/
noncomputable def read : Coordinate context → Env base context → selection.Carrier
  | .real boundVar, input => scalarOf .real (boundVar.get base input)
  | .nnreal boundVar, input => scalarOf .nnreal (boundVar.get base input)
  | .positive boundVar, input => scalarOf .positive (boundVar.get base input)

/-- The real value and tangent a coordinate's dual carries at a dual input. -/
noncomputable def jet : Coordinate context → Env base (dualCtx context) →
    selection.Carrier × selection.Carrier
  | .real boundVar, dual => dualScalar .real ((dualVar boundVar).get base dual)
  | .nnreal boundVar, dual => dualScalar .nnreal ((dualVar boundVar).get base dual)
  | .positive boundVar, dual => dualScalar .positive ((dualVar boundVar).get base dual)

/-- A controlled curve moves a coordinate as `Moves` says. -/
theorem moves {curve : selection.Carrier → Env base context} {dual : Env base (dualCtx context)}
    {step : selection.Carrier} :
    (coordinate : Coordinate context) → Controlled context curve dual step →
      Moves (fun moment => coordinate.read (curve moment)) (coordinate.jet dual) step
  | .real boundVar, controlled => Controlled.get boundVar controlled
  | .nnreal boundVar, controlled => Controlled.get boundVar controlled
  | .positive boundVar, controlled => Controlled.get boundVar controlled

/-- A coordinate beneath a unit-interval draw is a coordinate of the rest: the
draw has no tangent. -/
def untail : Coordinate (.unitInterval :: context) → Coordinate context
  | .real (.tail boundVar) => .real boundVar
  | .nnreal (.tail boundVar) => .nnreal boundVar
  | .positive (.tail boundVar) => .positive boundVar

theorem read_untail (draw : UnitInterval) (input : Env base context) :
    (coordinate : Coordinate (.unitInterval :: context)) →
      coordinate.read ((draw, input) : Env base (.unitInterval :: context)) =
        coordinate.untail.read input
  | .real (.tail _) => rfl
  | .nnreal (.tail _) => rfl
  | .positive (.tail _) => rfl

theorem jet_untail (draw : UnitInterval) (dual : Env base (dualCtx context)) :
    (coordinate : Coordinate (.unitInterval :: context)) →
      coordinate.jet ((draw, dual) : Env base (dualCtx (.unitInterval :: context))) =
        coordinate.untail.jet dual
  | .real (.tail _) => rfl
  | .nnreal (.tail _) => rfl
  | .positive (.tail _) => rfl

end Coordinate

/-- A symbolic nonnegative bound: rational literals, a coordinate's size and
speed, sums and products. -/
inductive Bound (context : Ctx) : Type
  | literal (value : Rat)
  | size (coordinate : Coordinate context)
  | speed (coordinate : Coordinate context)
  | sum (left right : Bound context)
  | product (left right : Bound context)

namespace Bound

variable {context : Ctx}

/-- A bound at an input: a coordinate's size is the size of its real, and its
speed is one. -/
noncomputable def atInput (input : Env base context) : Bound context → selection.Carrier
  | .literal value => abs (selection.ofRat value)
  | .size coordinate => abs (coordinate.read input)
  | .speed _ => one
  | .sum left right => add (left.atInput input) (right.atInput input)
  | .product left right => mul (left.atInput input) (right.atInput input)

/-- A bound at a dual input: a coordinate's size is its dual value's size, and
its speed is its tangent's size plus one. -/
noncomputable def atDual (dual : Env base (dualCtx context)) : Bound context → selection.Carrier
  | .literal value => abs (selection.ofRat value)
  | .size coordinate => abs (coordinate.jet dual).1
  | .speed coordinate => add (abs (coordinate.jet dual).2) one
  | .sum left right => add (left.atDual dual) (right.atDual dual)
  | .product left right => mul (left.atDual dual) (right.atDual dual)

theorem atDual_nonnegative (dual : Env base (dualCtx context)) :
    (bound : Bound context) → le zero (bound.atDual dual)
  | .literal _ => abs_nonnegative _
  | .size _ => abs_nonnegative _
  | .speed _ => add_nonnegative (abs_nonnegative _) one_nonnegative
  | .sum left right =>
      add_nonnegative (left.atDual_nonnegative dual) (right.atDual_nonnegative dual)
  | .product left right =>
      mul_nonnegative (left.atDual_nonnegative dual) (right.atDual_nonnegative dual)

/-- A bound beneath a unit-interval draw as a bound of the rest. -/
def untail : Bound (.unitInterval :: context) → Bound context
  | .literal value => .literal value
  | .size coordinate => .size coordinate.untail
  | .speed coordinate => .speed coordinate.untail
  | .sum left right => .sum left.untail right.untail
  | .product left right => .product left.untail right.untail

theorem atInput_untail (draw : UnitInterval) (input : Env base context) :
    (bound : Bound (.unitInterval :: context)) →
      bound.atInput (context := .unitInterval :: context) (draw, input) =
        bound.untail.atInput input
  | .literal _ => rfl
  | .size coordinate => congrArg abs (coordinate.read_untail draw input)
  | .speed _ => rfl
  | .sum left right => by
      simp only [atInput, untail, left.atInput_untail draw input, right.atInput_untail draw input]
  | .product left right => by
      simp only [atInput, untail, left.atInput_untail draw input, right.atInput_untail draw input]

theorem atDual_untail (draw : UnitInterval) (dual : Env base (dualCtx context)) :
    (bound : Bound (.unitInterval :: context)) →
      bound.atDual (context := .unitInterval :: context) (draw, dual) =
        bound.untail.atDual dual
  | .literal _ => rfl
  | .size coordinate => by simp only [atDual, untail, coordinate.jet_untail draw dual]
  | .speed coordinate => by simp only [atDual, untail, coordinate.jet_untail draw dual]
  | .sum left right => by
      simp only [atDual, untail, left.atDual_untail draw dual, right.atDual_untail draw dual]
  | .product left right => by
      simp only [atDual, untail, left.atDual_untail draw dual, right.atDual_untail draw dual]

end Bound

/-! ### Envelopes -/

/-- Three symbolic bounds on a real value: its size at every input, and its
value and slope near zero along related curves. -/
structure Envelope (context : Ctx) : Type where
  size : Bound context
  value : Bound context
  slope : Bound context

namespace Envelope

variable {context : Ctx}

/-- A rational literal's envelope: its size, with slope zero. -/
def literal (value : Rat) : Envelope context := ⟨.literal value, .literal value, .literal 0⟩

/-- A unit-interval point's envelope: one, with slope zero. -/
def unit : Envelope context := ⟨.literal 1, .literal 1, .literal 0⟩

/-- A moving coordinate's envelope: `|θ|`, then `|θ₀| + |d| + 1` and
`|d| + 1`. -/
def coordinate (coordinate : Coordinate context) : Envelope context :=
  ⟨.size coordinate, .sum (.size coordinate) (.speed coordinate), .speed coordinate⟩

/-- A sum's or a difference's envelope adds the bounds. -/
def sum (left right : Envelope context) : Envelope context :=
  ⟨.sum left.size right.size, .sum left.value right.value, .sum left.slope right.slope⟩

/-- A product's envelope multiplies sizes and values, and its slope is the
product rule's `value·slope' + value'·slope`. -/
def product (left right : Envelope context) : Envelope context :=
  ⟨.product left.size right.size, .product left.value right.value,
    .sum (.product left.value right.slope) (.product right.value left.slope)⟩

/-- An envelope holds of a real reading of environments when its bounds,
evaluated, enclose the reading. -/
def Holds (envelope : Envelope context) (reading : Env base context → selection.Carrier) : Prop :=
  Enclosed context reading (fun input => envelope.size.atInput input)
    (fun dual => envelope.value.atDual dual) (fun dual => envelope.slope.atDual dual)

theorem literal_holds (value : Rat) :
    (literal value : Envelope context).Holds fun _ => selection.ofRat value :=
  Enclosed.constant _ _ _ (le_refl _) (abs_nonnegative _)

/-- A constant unit-interval point holds the unit envelope. -/
theorem unit_constant (point : UnitInterval) :
    (unit : Envelope context).Holds fun _ => point.val := by
  refine Enclosed.constant (context := context) point.val (abs (selection.ofRat 1))
    (abs (selection.ofRat 0)) ?_ (abs_nonnegative _)
  rw [abs_ofRat_one, abs_of_nonnegative point.property.1]
  exact point.property.2

/-- A unit-interval variable holds the unit envelope: a controlled curve holds
it fixed. -/
theorem unit_variable (boundVar : Var context .unitInterval) :
    (unit : Envelope context).Holds fun input => scalarOf .unitInterval (boundVar.get base input) := by
  show Enclosed context _ (fun _ => abs (selection.ofRat 1)) (fun _ => abs (selection.ofRat 1))
    (fun _ => abs (selection.ofRat 0))
  rw [abs_ofRat_one, abs_ofRat_zero]
  refine Enclosed.ofFixed (fun input => ?_) fun curve dual step controlled => ?_
  · show le (abs (boundVar.get base input).val) one
    rw [abs_of_nonnegative (boundVar.get base input).property.1]
    exact (boundVar.get base input).property.2
  · exact congrArg Subtype.val (Controlled.get boundVar controlled)

/-- A coordinate holds its envelope. -/
theorem coordinate_holds (coordinate : Coordinate context) :
    (Envelope.coordinate coordinate).Holds coordinate.read :=
  Enclosed.ofMoves coordinate.jet fun _ _ _ controlled => coordinate.moves controlled

end Envelope

/-! ### The analysis -/

/-- A variable's envelope: a coordinate's at a moving numeric type, the unit
envelope at the unit interval, and none elsewhere. -/
def variableEnvelope {context : Ctx} : (ty : Ty) → Var context ty → Option (Envelope context)
  | .real, boundVar => some (.coordinate (.real boundVar))
  | .nnreal, boundVar => some (.coordinate (.nnreal boundVar))
  | .positive, boundVar => some (.coordinate (.positive boundVar))
  | .unitInterval, _ => some .unit
  | _, _ => none

/-- Whether a unary operation keeps its operand's real up to sign: the
embeddings between numeric types, and negation. The clamp `toNNReal` and the
analytic functions are not in the fragment. -/
def UnaryOp.enveloped : {operand result : Ty} → UnaryOp operand result → Bool
  | _, _, .intervalToReal => true
  | _, _, .nnrealToReal => true
  | _, _, .positiveToReal => true
  | _, _, .positiveToNNReal => true
  | _, _, .intervalToNNReal => true
  | _, _, .realNeg => true
  | _, _, _ => false

/-- How a binary operation's envelope combines its operands'. -/
inductive Combine : Type
  | sum
  | product

/-- The combination a binary operation's envelope takes: sums and differences
add, products multiply. Division and comparison are not in the fragment. -/
def BinaryOp.combine? : {left right result : Ty} → BinaryOp left right result → Option Combine
  | _, _, _, .realAdd => some .sum
  | _, _, _, .realSub => some .sum
  | _, _, _, .realMul => some .product
  | _, _, _, .nnrealAdd => some .sum
  | _, _, _, .nnrealMul => some .product
  | _, _, _, .positiveAdd => some .sum
  | _, _, _, .positiveAddNNReal => some .sum
  | _, _, _, .positiveMul => some .product
  | _, _, _, _ => none

/-- A combination applied to two envelopes. -/
def Combine.apply {context : Ctx} : Combine → Envelope context → Envelope context → Envelope context
  | .sum => Envelope.sum
  | .product => Envelope.product

/-- The envelope of a value phrase, read from its syntax, or nothing where the
phrase leaves the fragment. -/
@[trust_claim] def envelopeOf : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Option (Envelope context)
  | _, _, .var boundVar => variableEnvelope _ boundVar
  | _, _, .real value => some (.literal value)
  | _, _, .interval _ => some .unit
  | _, _, .unary op child => if UnaryOp.enveloped op then envelopeOf child else none
  | _, _, .binary op left right => do
      let combine ← BinaryOp.combine? op
      let left ← envelopeOf left
      let right ← envelopeOf right
      pure (combine.apply left right)
  | _, _, _ => none

/-- What an envelope says of a phrase's denotation: of a value phrase, that it
holds of the real the value names. Other judgments are unconstrained. -/
def EnvelopeHolds {context : Ctx} (envelope : Envelope context) :
    (judgment : Judgment) → JDen base context judgment → Prop
  | .val ty, denotation => envelope.Holds fun input => scalarOf ty (denotation input)
  | _, _ => True

theorem variableEnvelope_sound {context : Ctx} {ty : Ty} (boundVar : Var context ty)
    {envelope : Envelope context} (found : variableEnvelope ty boundVar = some envelope) :
    envelope.Holds fun input => scalarOf ty (boundVar.get base input) := by
  cases ty <;> simp [variableEnvelope] at found <;> subst found
  case real => exact Envelope.coordinate_holds (.real boundVar)
  case nnreal => exact Envelope.coordinate_holds (.nnreal boundVar)
  case positive => exact Envelope.coordinate_holds (.positive boundVar)
  case unitInterval => exact Envelope.unit_variable boundVar

theorem UnaryOp.enveloped_sound {context : Ctx} {operand result : Ty}
    (op : UnaryOp operand result) (keeps : UnaryOp.enveloped op = true) {envelope : Envelope context}
    {child : Env base context → operand.denote base}
    (holds : envelope.Holds fun input => scalarOf operand (child input)) :
    envelope.Holds fun input => scalarOf result (op.eval base (child input)) := by
  cases op <;> simp [UnaryOp.enveloped] at keeps
  case intervalToReal => exact holds
  case nnrealToReal => exact holds
  case positiveToReal => exact holds
  case positiveToNNReal => exact holds
  case intervalToNNReal => exact holds
  case realNeg => exact Enclosed.negation holds

theorem BinaryOp.combine?_sound {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) {combine : Combine} (found : BinaryOp.combine? op = some combine)
    {leftEnvelope rightEnvelope : Envelope context}
    {first : Env base context → left.denote base} {second : Env base context → right.denote base}
    (leftHolds : leftEnvelope.Holds fun input => scalarOf left (first input))
    (rightHolds : rightEnvelope.Holds fun input => scalarOf right (second input)) :
    (combine.apply leftEnvelope rightEnvelope).Holds
      fun input => scalarOf result (op.eval base (first input) (second input)) := by
  cases op <;> cases found
  case realAdd => exact Enclosed.sum leftHolds rightHolds
  case realSub => exact Enclosed.difference leftHolds rightHolds
  case realMul => exact Enclosed.product leftHolds rightHolds
  case nnrealAdd => exact Enclosed.sum leftHolds rightHolds
  case nnrealMul => exact Enclosed.product leftHolds rightHolds
  case positiveAdd => exact Enclosed.sum leftHolds rightHolds
  case positiveAddNNReal => exact Enclosed.sum leftHolds rightHolds
  case positiveMul => exact Enclosed.product leftHolds rightHolds

/-- The envelope read off a phrase holds of its denotation. -/
@[trust_claim] theorem envelopeOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (envelope : Envelope context), envelopeOf phrase = some envelope →
      EnvelopeHolds envelope judgment (phrase.eval base pure) := by
  induction phrase with
  | var boundVar =>
      intro _ _ found
      exact variableEnvelope_sound boundVar found
  | real value =>
      intro _ _ found
      cases found
      exact Envelope.literal_holds value
  | interval value =>
      intro _ _ found
      cases found
      exact Envelope.unit_constant _
  | unary op child childIH =>
      intro pure envelope found
      cases keeps : UnaryOp.enveloped op with
      | false => simp [envelopeOf, keeps] at found
      | true =>
        simp [envelopeOf, keeps] at found
        exact UnaryOp.enveloped_sound op keeps (childIH pure envelope found)
  | binary op left right leftIH rightIH =>
      intro pure envelope found
      cases combineFound : BinaryOp.combine? op with
      | none => simp [envelopeOf, combineFound] at found
      | some combine =>
        cases leftFound : envelopeOf left with
        | none => simp [envelopeOf, combineFound, leftFound] at found
        | some leftEnvelope =>
          cases rightFound : envelopeOf right with
          | none => simp [envelopeOf, combineFound, leftFound, rightFound] at found
          | some rightEnvelope =>
            simp [envelopeOf, combineFound, leftFound, rightFound] at found
            subst found
            exact BinaryOp.combine?_sound op combineFound
              (leftIH (Pure.left pure) leftEnvelope leftFound)
              (rightIH (Pure.right pure) rightEnvelope rightFound)
  | _ =>
      intro _ _ found
      simp [envelopeOf] at found

/-- A phrase with an envelope is admissible everywhere: no row of the fragment
asks anything of its own. -/
@[trust_claim] theorem envelopeOf_admissible {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (envelope : Envelope context), envelopeOf phrase = some envelope →
      ∀ environment, Admissible side phrase pure environment := by
  induction phrase with
  | var _ => intro _ _ _ _; exact True.intro
  | real _ => intro _ _ _ _; exact True.intro
  | interval _ => intro _ _ _ _; exact True.intro
  | unary op child childIH =>
      intro pure envelope found environment
      cases keeps : UnaryOp.enveloped op with
      | false => simp [envelopeOf, keeps] at found
      | true =>
        simp [envelopeOf, keeps] at found
        have childAdmits := childIH pure envelope found environment
        cases op <;> simp [UnaryOp.enveloped] at keeps <;> exact childAdmits
  | binary op left right leftIH rightIH =>
      intro pure envelope found environment
      cases combineFound : BinaryOp.combine? op with
      | none => simp [envelopeOf, combineFound] at found
      | some combine =>
        cases leftFound : envelopeOf left with
        | none => simp [envelopeOf, combineFound, leftFound] at found
        | some leftEnvelope =>
          cases rightFound : envelopeOf right with
          | none => simp [envelopeOf, combineFound, leftFound, rightFound] at found
          | some rightEnvelope =>
            have leftAdmits := leftIH (Pure.left pure) leftEnvelope leftFound environment
            have rightAdmits := rightIH (Pure.right pure) rightEnvelope rightFound environment
            cases op <;> simp [BinaryOp.combine?] at combineFound <;>
              exact ⟨leftAdmits, rightAdmits⟩
  | _ =>
      intro _ _ found
      simp [envelopeOf] at found

/-! ### Uniform draw sites -/

section Site

variable {context : Ctx} {environment : FirstOrderContext context}

/-- An envelope of a reading beneath a unit-interval draw is a site envelope:
along a related curve the moving coordinates give one neighborhood, and the
draw, held at every point, changes nothing there. -/
theorem Envelope.site {envelope : Envelope (.unitInterval :: context)}
    {reading : Env base (.unitInterval :: context) → selection.Carrier}
    (holds : envelope.Holds reading) :
    SiteEnvelope side context (fun input (draw : UnitInterval) => reading (draw, input))
      (fun input => envelope.size.untail.atInput input)
      (fun dual => envelope.value.untail.atDual dual)
      (fun dual => envelope.slope.untail.atDual dual) where
  size_le input draw := by
    show le (abs (reading (draw, input))) (envelope.size.untail.atInput input)
    rw [← Bound.atInput_untail draw input]
    exact holds.1 (draw, input)
  slope_nonnegative dual := Bound.atDual_nonnegative dual _
  near curve dual related := by
    have controlled := EnvRelated.controlled related
    have atZero := NearZeroOn.at_zero controlled
    refine NearZeroOn.mono controlled fun step controlledStep draw => ?_
    obtain ⟨bounded, increment⟩ := holds.2 (fun moment => (draw, curve moment)) (draw, dual) step
      ⟨rfl, controlledStep⟩ ⟨rfl, atZero⟩
    refine ⟨?_, ?_⟩
    · rw [← Bound.atDual_untail draw dual]
      exact bounded
    · rw [← Bound.atDual_untail draw dual]
      exact increment

/-- The draw read beside an input is measurable in the draw. -/
theorem drawn_measurable {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .real value pure)
    (input : Env base context) :
    MeasurableMap unitBorel borel
      fun draw : UnitInterval => value.eval base pure (draw, input) :=
  MeasurableMap.comp measurable
    (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input))

/-- A returned value with an envelope dominates its difference quotients at a
uniform draw: the uniform rule's premise, for any domain. -/
@[trust_claim] theorem Envelope.dominated {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .real value pure)
    {envelope : Envelope (.unitInterval :: context)} (found : envelopeOf value = some envelope)
    (domain : Env base context → Prop) :
    AlongRelated (side := side) context domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = value.eval base pure (draw, curve step)) ∧
          HasDominatedDifferenceQuotients family zero side :=
  (Envelope.site (side := side) (envelopeOf_sound value pure envelope found)).dominated
    uniform01_isProbability (drawn_measurable (environment := environment) measurable) domain

/-- The draw beside a related curve is related to itself beside the dual
input: it is held fixed. -/
theorem drawRelated {curve : selection.Carrier → Env base context}
    {dual : Env base (dualCtx context)} (related : EnvRelated side context curve dual)
    (draw : UnitInterval) :
    EnvRelated side (.unitInterval :: context) (fun moment => (draw, curve moment)) (draw, dual) :=
  ⟨⟨NearZeroOn.of_forall fun _ => rfl, rfl⟩, related⟩

/-- At a uniform draw, a returned value with an envelope differentiates under
the integral: the derivative of its mean along a related curve is the mean of
its dual's tangent. Nothing about the exchange is assumed. -/
@[trust_claim] theorem Envelope.interchange {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .real value pure)
    (dual : ValueEvidence (dual_firstOrderContext (FirstOrderContext.cons .unitInterval environment))
      (dual_firstOrder .real) (dualValue value))
    {envelope : Envelope (.unitInterval :: context)} (found : envelopeOf value = some envelope)
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (related : EnvRelated side context curve dualInput) :
    ∃ family : IntegralFamily uniform01,
      (∀ step draw, family.integrand step draw = value.eval base pure (draw, curve step)) ∧
        ∃ derivative, DifferentiatesUnderIntegral family zero
          (fun draw => ((dualValue value).eval base dual.pure (draw, dualInput)).2) derivative side := by
  obtain ⟨family, agrees, dominated⟩ := Envelope.dominated (side := side)
    (environment := environment) (pure := pure) measurable found (fun _ => True) curve dualInput related (NearZeroOn.of_forall fun _ => True.intro)
  refine ⟨family, agrees, differentiatesUnderIntegral_of_dominated dominated (fun draw => ?_) ?_⟩
  · have jet := dualValue_related value pure (drawRelated related draw)
      (envelopeOf_admissible value pure envelope found _)
    have same : (fun step => family.integrand step draw) =
        fun step => value.eval base pure (draw, curve step) :=
      funext fun step => agrees step draw
    rw [same]
    exact jet.2
  · exact MeasurableMap.comp (Space.second_measurable _ _)
      (MeasurableMap.comp dual.measurable
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ dualInput)))

/-- The generated readouts of a returned value with an envelope, at a draw: the
dual's value is the value at the curve's start, within the value bound, and its
tangent is the derivative there, within the slope bound. -/
theorem Envelope.readouts {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (dual : ValueEvidence (dual_firstOrderContext (FirstOrderContext.cons .unitInterval environment))
      (dual_firstOrder .real) (dualValue value))
    {envelope : Envelope (.unitInterval :: context)} (found : envelopeOf value = some envelope)
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (related : EnvRelated side context curve dualInput) (draw : UnitInterval) :
    le (abs ((dualValue value).eval base dual.pure (draw, dualInput)).1)
        (envelope.value.untail.atDual dualInput) ∧
      le (abs ((dualValue value).eval base dual.pure (draw, dualInput)).2)
        (envelope.slope.untail.atDual dualInput) := by
  have site := Envelope.site (side := side) (envelopeOf_sound value pure envelope found)
  have near := site.near curve dualInput related
  have jet := dualValue_related value pure (drawRelated related draw)
    (envelopeOf_admissible value pure envelope found _)
  refine ⟨?_, ?_⟩
  · rw [← jet.1]
    exact (NearZeroOn.at_zero near draw).1
  · exact derivative_le_of_increment jet.2 (NearZeroOn.mono near fun _ bounds => (bounds draw).2)

/-- The bind of a uniform draw and a returned value with an envelope is
integrable along every related curve. The joint law is the uniform law pushed
through the value, enclosed by its size bound; every generated fiber is a point
mass; and the generated readouts, with the unit weight jet the generated draw
carries, are the dual's value and tangent, enclosed by the value and slope
bounds. -/
@[trust_claim] theorem BindIntegrable.ofReturn {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .real value pure)
    (dual : ValueEvidence (dual_firstOrderContext (FirstOrderContext.cons .unitInterval environment))
      (dual_firstOrder .real) (dualValue value))
    {envelope : Envelope (.unitInterval :: context)} (found : envelopeOf value = some envelope)
    (domain : Env base context → Prop) {curve : selection.Carrier → Env base context}
    {dualInput : Env base (dualCtx context)} (related : EnvRelated side context curve dualInput) :
    BindIntegrable (Interpretation.uniform environment) (Interpretation.ret value measurable)
      (Generated.uniform environment) (Generated.ret value dual)
      (Loss.identity context domain).toLossData curve dualInput side := by
  let loss := (Loss.identity context domain).toLossData
  have site := Envelope.site (side := side) (envelopeOf_sound value pure envelope found)
  have joint : ∀ input, IntegrableEnvelope
      (⟦(Interpretation.uniform environment).bind (Interpretation.ret value measurable)⟧ input)
      fun outcome => outcome := by
    intro input
    show IntegrableEnvelope (((Interpretation.uniform environment).bind
      (Interpretation.ret value measurable)).meaning.kernel input) _
    rw [Interpretation.bind_ret_apply (measurable := measurable)]
    exact IntegrableEnvelope.map uniform01_isProbability _ _ (MeasurableMap.identity borel)
      (envelope.size.untail.atInput input)
      (Measure.ae_of_forall fun draw => site.size_le input draw)
  have unit : (FirstOrder.space (.product (dual_firstOrder .unitInterval)
      jetFirstOrder)).Measurable
      fun point : (dualTy (ty% 𝕀)).denote base × (selection.Carrier × selection.Carrier) =>
        point.2.1 = one ∧ point.2.2 = zero :=
    Space.inter _
      (measurable_eq (MeasurableMap.comp (Space.first_measurable _ _)
        (Space.second_measurable _ _)) (MeasurableMap.constant _ _ one))
      (measurable_eq (MeasurableMap.comp (Space.second_measurable _ _)
        (Space.second_measurable _ _)) (MeasurableMap.constant _ _ zero))
  have drawn := Generated.uniform_ae environment dualInput unit fun _ => ⟨rfl, rfl⟩
  have probability := (Generated.bind (Generated.uniform environment)
    (Generated.ret (result := .real) value dual)).interpretation.meaning.probability rfl dualInput
  refine BindIntegrable.ofEnvelopes
    (NearZeroOn.of_forall fun step => ⟨joint (curve step)⟩)
    ⟨IntegrableEnvelope.const probability (loss.primalReadout_measurable dualInput)
      (envelope.value.untail.atDual dualInput)
      (Generated.bind_ret_ae _ value dual dualInput
        (measurable_abs_le (loss.primalReadout_measurable dualInput) _) drawn
        fun point weight => ?_)⟩
    ⟨IntegrableEnvelope.const probability (loss.tangentReadout_measurable dualInput)
      (envelope.slope.untail.atDual dualInput)
      (Generated.bind_ret_ae _ value dual dualInput
        (measurable_abs_le (loss.tangentReadout_measurable dualInput) _) drawn
        fun point weight => ?_)⟩
    (Measure.ae_of_forall fun _ =>
      ⟨IntegrableEnvelope.dirac _ (loss.primalReadout_measurable dualInput)⟩)
    (Measure.ae_of_forall fun _ =>
      ⟨IntegrableEnvelope.dirac _ (loss.tangentReadout_measurable dualInput)⟩)
  · have bounds := Envelope.readouts (side := side) (environment := environment) (pure := pure)
      dual found related point.1
    show le (abs (mul ((dualValue value).eval base dual.pure (point.1, dualInput)).1
      (mul point.2.1 one))) (envelope.value.untail.atDual dualInput)
    generalize (dualValue value).eval base dual.pure (point.1, dualInput) = jet at bounds ⊢
    rw [weight.1, mul_one, mul_one]
    exact bounds.1
  · have bounds := Envelope.readouts (side := side) (environment := environment) (pure := pure)
      dual found related point.1
    show le (abs (add (mul ((dualValue value).eval base dual.pure (point.1, dualInput)).2
        (mul point.2.1 one))
      (mul ((dualValue value).eval base dual.pure (point.1, dualInput)).1
        (add (mul point.2.2 one) (mul point.2.1 zero)))))
      (envelope.slope.untail.atDual dualInput)
    generalize (dualValue value).eval base dual.pure (point.1, dualInput) = jet at bounds ⊢
    rw [weight.1, weight.2, show add (mul jet.2 (mul one one))
        (mul jet.1 (add (mul zero one) (mul one zero))) = jet.2 by real_grind]
    exact bounds.2

end Site

end RePPL.Ag.Continuous.ADEV
