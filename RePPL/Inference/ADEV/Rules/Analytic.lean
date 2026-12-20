module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Rules.Envelope
public import RePPL.Inference.ADEV.Rules.Integrability
public import Probability.Analysis.Real.Leibniz
public import Probability.Measure.Uniform.Moment
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Envelopes of a value, read off its syntax.

`envelopeOf` reads three symbolic bounds off a real value: a size at every
input, and a value and a slope near zero along related curves. A bound is a sum
or product of rational literals, of a moving coordinate's size `|θ|` (at a dual
input, its value's size `|θ₀|`), and of its speed `|d| + 1`. The fragment is
the bounded polynomial one: real literals at any domain, variables of a moving
real type or of unit-interval type, the widenings between domains, negation,
sums, differences and products. Anything else, a division, an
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

namespace RePPL.Inference.ADEV.Rules.Analytic

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {side : Side}

/-! ### Coordinates and bounds -/

/-- A moving coordinate of a context: a real variable whose dual carries a
tangent, which is a real whose domain has a dual primal. -/
inductive Coordinate (context : Ctx) : Type
  | real {domain primal : Domain} (moving : domain.dualPrimal = some primal)
      (boundVar : Var context (.real domain))

namespace Coordinate

variable {context : Ctx}

/-- The real a coordinate names at an input. -/
noncomputable def read : Coordinate context → Env base context → selection.Carrier
  | .real _ boundVar, input => Envelope.scalarOf _ (boundVar.get base input)

/-- The real value and tangent a coordinate's dual carries at a dual input. -/
noncomputable def jet :
    Coordinate context →
      Env base (Dual.Core.dualCtx context) →
      selection.Carrier × selection.Carrier
  | .real _ boundVar, dual => Envelope.dualScalar _ ((Dual.Core.dualVar boundVar).get base dual)

/-- A controlled curve moves a coordinate as `Moves` says. -/
theorem moves {curve : selection.Carrier → Env base context}
    {dual : Env base (Dual.Core.dualCtx context)} {step : selection.Carrier} :
    (coordinate : Coordinate context) →
      Envelope.Controlled context curve dual step →
      Envelope.Moves (fun moment => coordinate.read (curve moment)) (coordinate.jet dual) step
  | .real moving boundVar, controlled =>
      Envelope.ControlsReal.moves moving (Envelope.Controlled.get boundVar controlled)

/-- A coordinate beneath a unit-interval draw is a coordinate of the rest: the
draw has no tangent. -/
def untail : Coordinate (.real .unitInterval :: context) → Coordinate context
  | .real moving .head => nomatch moving
  | .real moving (.tail boundVar) => .real moving boundVar

theorem read_untail (draw : UnitInterval) (input : Env base context) :
    (coordinate : Coordinate (.real .unitInterval :: context)) →
      coordinate.read ((draw, input) : Env base (.real .unitInterval :: context)) =
        coordinate.untail.read input
  | .real moving .head => nomatch moving
  | .real _ (.tail _) => by rw [untail]; rfl

theorem jet_untail (draw : UnitInterval) (dual : Env base (Dual.Core.dualCtx context)) :
    (coordinate : Coordinate (.real .unitInterval :: context)) →
      coordinate.jet
          ((draw, dual) : Env base (Dual.Core.dualCtx (.real .unitInterval :: context))) =
        coordinate.untail.jet dual
  | .real moving .head => nomatch moving
  | .real _ (.tail _) => by rw [untail]; rfl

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
noncomputable def atDual (dual : Env base (Dual.Core.dualCtx context)) :
    Bound context → selection.Carrier
  | .literal value => abs (selection.ofRat value)
  | .size coordinate => abs (coordinate.jet dual).1
  | .speed coordinate => add (abs (coordinate.jet dual).2) one
  | .sum left right => add (left.atDual dual) (right.atDual dual)
  | .product left right => mul (left.atDual dual) (right.atDual dual)

theorem atDual_nonnegative (dual : Env base (Dual.Core.dualCtx context)) :
    (bound : Bound context) → le zero (bound.atDual dual)
  | .literal _ => abs_nonnegative _
  | .size _ => abs_nonnegative _
  | .speed _ => add_nonnegative (abs_nonnegative _) one_nonnegative
  | .sum left right =>
      add_nonnegative (left.atDual_nonnegative dual) (right.atDual_nonnegative dual)
  | .product left right =>
      mul_nonnegative (left.atDual_nonnegative dual) (right.atDual_nonnegative dual)

/-- A bound beneath a unit-interval draw as a bound of the rest. -/
def untail : Bound (.real .unitInterval :: context) → Bound context
  | .literal value => .literal value
  | .size coordinate => .size coordinate.untail
  | .speed coordinate => .speed coordinate.untail
  | .sum left right => .sum left.untail right.untail
  | .product left right => .product left.untail right.untail

theorem atInput_untail (draw : UnitInterval) (input : Env base context) :
    (bound : Bound (.real .unitInterval :: context)) →
      bound.atInput (context := .real .unitInterval :: context) (draw, input) =
        bound.untail.atInput input
  | .literal _ => rfl
  | .size coordinate => congrArg abs (coordinate.read_untail draw input)
  | .speed _ => rfl
  | .sum left right => by
      simp only [atInput, untail, left.atInput_untail draw input, right.atInput_untail draw input]
  | .product left right => by
      simp only [atInput, untail, left.atInput_untail draw input, right.atInput_untail draw input]

theorem atDual_untail (draw : UnitInterval) (dual : Env base (Dual.Core.dualCtx context)) :
    (bound : Bound (.real .unitInterval :: context)) →
      bound.atDual (context := .real .unitInterval :: context) (draw, dual) =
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
  Envelope.Enclosed context reading (fun input => envelope.size.atInput input)
    (fun dual => envelope.value.atDual dual) (fun dual => envelope.slope.atDual dual)

theorem literal_holds (value : Rat) :
    (literal value : Envelope context).Holds fun _ => selection.ofRat value :=
  Envelope.Enclosed.constant _ _ _ (le_refl _) (abs_nonnegative _)

/-- A unit-interval variable holds the unit envelope: a controlled curve holds
it fixed. -/
theorem unit_variable (boundVar : Var context (.real .unitInterval)) :
    (unit : Envelope context).Holds fun input =>
      Envelope.scalarOf (.real .unitInterval) (boundVar.get base input) := by
  show Envelope.Enclosed context _ (fun _ => abs (selection.ofRat 1))
    (fun _ => abs (selection.ofRat 1)) (fun _ => abs (selection.ofRat 0))
  rw [abs_ofRat_one, abs_ofRat_zero]
  refine Envelope.Enclosed.ofFixed (fun input => ?_) fun curve dual step controlled => ?_
  · show le (abs (boundVar.get base input).val) one
    rw [abs_of_nonnegative (boundVar.get base input).property.1]
    exact (boundVar.get base input).property.2
  · exact congrArg Subtype.val (Envelope.Controlled.get boundVar controlled)

/-- A coordinate holds its envelope. -/
theorem coordinate_holds (coordinate : Coordinate context) :
    (Envelope.coordinate coordinate).Holds coordinate.read :=
  Envelope.Enclosed.ofMoves coordinate.jet fun _ _ _ controlled => coordinate.moves controlled

end Envelope

/-! ### The analysis -/

/-- A variable's envelope: a coordinate's at a moving real, the unit envelope
at the unit interval, and none elsewhere. -/
def variableEnvelope {context : Ctx} : (ty : Ty) → Var context ty → Option (Envelope context)
  | .real domain, boundVar =>
      match moving : domain.dualPrimal with
      | some _ => some (.coordinate (.real moving boundVar))
      | none => if domain = .unitInterval then some .unit else none
  | _, _ => none

/-- Whether a unary operation keeps its operand's real up to sign: the
widenings between domains, and negation. The clamp and the analytic functions
are not in the fragment. -/
def UnaryOp.enveloped : {operand result : Ty} → UnaryOp operand result → Bool
  | _, _, .widen _ => true
  | _, _, .neg => true
  | _, _, _ => false

/-- How a binary operation's envelope combines its operands'. -/
inductive Combine : Type
  | sum
  | product

/-- The combination a binary operation's envelope takes: sums and differences
add, products multiply. Division and comparison are not in the fragment. -/
def BinaryOp.combine? : {left right result : Ty} → BinaryOp left right result → Option Combine
  | _, _, _, .add _ => some .sum
  | _, _, _, .sub => some .sum
  | _, _, _, .mul _ => some .product
  | _, _, _, _ => none

/-- A combination applied to two envelopes. -/
def Combine.apply {context : Ctx} : Combine → Envelope context → Envelope context → Envelope context
  | .sum => Envelope.sum
  | .product => Envelope.product

/-- The envelope of a value phrase, read from its syntax, or nothing where the
phrase leaves the fragment. -/
@[trust_claim] def envelopeOf :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Option (Envelope context)
  | _, _, .var boundVar => variableEnvelope _ boundVar
  | _, _, .literal form value => (form.rat? value).map .literal
  | _, _, .unary op child => if UnaryOp.enveloped op then envelopeOf child else none
  | _, _, .binary op left right =>
      do
        let combine ← BinaryOp.combine? op
        let left ← envelopeOf left
        let right ← envelopeOf right
        pure (combine.apply left right)
  | _, _, _ => none

/-- What an envelope says of a phrase's denotation: of a value phrase, that it
holds of the real the value names. Other judgments are unconstrained. -/
def EnvelopeHolds {context : Ctx} (envelope : Envelope context) :
    (judgment : Judgment) → JDen base context judgment → Prop
  | .val ty, denotation => envelope.Holds fun input => Envelope.scalarOf ty (denotation input)
  | _, _ => True

theorem variableEnvelope_sound {context : Ctx} {ty : Ty} (boundVar : Var context ty)
    {envelope : Envelope context} (found : variableEnvelope ty boundVar = some envelope) :
    envelope.Holds fun input => Envelope.scalarOf ty (boundVar.get base input) := by
  cases ty with
  | real domain =>
      simp only [variableEnvelope] at found
      split at found
      · next moving =>
          cases found
          exact Envelope.coordinate_holds (.real moving boundVar)
      · split at found
        · next isUnit =>
            subst isUnit
            cases found
            exact Envelope.unit_variable boundVar
        · cases found
  | _ => simp [variableEnvelope] at found

theorem UnaryOp.enveloped_sound {context : Ctx} {operand result : Ty} (op : UnaryOp operand result)
    (keeps : UnaryOp.enveloped op = true) {envelope : Envelope context}
    {child : Env base context → operand.denote base}
    (holds : envelope.Holds fun input => Envelope.scalarOf operand (child input)) :
    envelope.Holds fun input => Envelope.scalarOf result (op.eval base (child input)) := by
  cases op <;> simp [UnaryOp.enveloped] at keeps
  case widen => exact holds
  case neg => exact Envelope.Enclosed.negation holds

theorem BinaryOp.combine?_sound {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) {combine : Combine}
    (found : BinaryOp.combine? op = some combine) {leftEnvelope rightEnvelope : Envelope context}
    {first : Env base context → left.denote base} {second : Env base context → right.denote base}
    (leftHolds : leftEnvelope.Holds fun input => Envelope.scalarOf left (first input))
    (rightHolds : rightEnvelope.Holds fun input => Envelope.scalarOf right (second input)) :
    (combine.apply leftEnvelope rightEnvelope).Holds fun input =>
      Envelope.scalarOf result (op.eval base (first input) (second input)) := by
  cases op <;> cases found
  case add => exact Envelope.Enclosed.sum leftHolds rightHolds
  case sub => exact Envelope.Enclosed.difference leftHolds rightHolds
  case mul => exact Envelope.Enclosed.product leftHolds rightHolds

/-- The envelope read off a phrase holds of its denotation. -/
@[trust_claim] theorem envelopeOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (envelope : Envelope context),
      envelopeOf phrase = some envelope →
        EnvelopeHolds envelope judgment (phrase.eval base pure) := by
  induction phrase with
  | var boundVar =>
      intro _ _ found
      show EnvelopeHolds _ (.val _) fun input => Phrase.eval base (Phrase.var boundVar) _ input
      simp only [phrase_eval]
      exact variableEnvelope_sound boundVar found
  | literal form value =>
      intro _ _ found
      cases form <;> simp [envelopeOf, LiteralForm.rat?] at found
      subst found
      show EnvelopeHolds _ (.val _) fun input =>
        Phrase.eval base (Phrase.literal (.real _) value) _ input
      simp only [phrase_eval]
      exact Envelope.literal_holds value.val
  | unary op child childIH =>
      intro pure envelope found
      cases keeps : UnaryOp.enveloped op with
      | false => simp [envelopeOf, keeps] at found
      | true =>
          simp [envelopeOf, keeps] at found
          show EnvelopeHolds _ (.val _) fun input =>
            Phrase.eval base (Phrase.unary op child) _ input
          simp only [phrase_eval]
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
                  show EnvelopeHolds _ (.val _) fun input =>
                    Phrase.eval base (Phrase.binary op left right) _ input
                  simp only [phrase_eval]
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
    ∀ (pure : Pure phrase) (envelope : Envelope context),
      envelopeOf phrase = some envelope →
        ∀ environment, Dual.Admissibility.Admissible side phrase pure environment := by
  induction phrase with
  | var _ => intro _ _ _ _; exact True.intro
  | literal _ _ => intro _ _ _ _; exact True.intro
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
                  cases op <;>
                    simp [BinaryOp.combine?] at combineFound <;>
                    exact ⟨leftAdmits, rightAdmits⟩
  | _ =>
      intro _ _ found
      simp [envelopeOf] at found

/-! ### Uniform draw sites -/

section DrawMeasurable

private def dualPairOf :
    (ty : Ty) → (Dual.Core.dualTy ty).denote base → selection.Carrier × selection.Carrier
  | .real .all, value => (value.1.val, value.2.val)
  | .real .nonneg, value => (value.1.val, value.2.val)
  | .real .positive, value => (value.1.val, value.2.val)
  | .real .nonzero, value => (value.1.val, value.2.val)
  | .real .aboveMinusOne, value => (value.1.val, value.2.val)
  | .real .unitInterval, value => (value.val, zero)
  | _, _ => (zero, zero)

private structure MeasDraw (f : UnitInterval → selection.Carrier) : Prop where
  map : MeasurableMap unitBorel borel f

private theorem MeasDraw.ofEq {f g : UnitInterval → selection.Carrier} (h : ∀ x, f x = g x)
    (hf : MeasDraw f) : MeasDraw g :=
  (funext h) ▸ hf

private theorem MeasDraw.constEq {f : UnitInterval → selection.Carrier} {c : selection.Carrier}
    (h : ∀ x, f x = c) : MeasDraw f :=
  MeasDraw.ofEq (fun x => (h x).symm) ⟨MeasurableMap.constant unitBorel borel c⟩

private theorem envelopeOf_drawn_measurable_gen {ctx : Ctx} {judgment : Judgment}
    (phrase : Phrase ctx judgment) :
    ∀ {context : Ctx} (hCtx : ctx = .real .unitInterval :: context)
      (pure : Pure phrase) (envelope : Envelope ctx),
      envelopeOf phrase = some envelope →
        match judgment, phrase.eval base pure with
        | .val ty, den =>
            ∀ input : Env base context,
              MeasDraw fun draw : UnitInterval =>
                Envelope.scalarOf ty (den (hCtx ▸ (draw, input)))
        | _, _ => True := by
  induction phrase with
  | var boundVar =>
      intro context hCtx _ _ _ input
      subst hCtx
      cases boundVar with
      | head =>
          exact MeasDraw.ofEq (f := unitInclusion)
            (fun _ => by simp only [Envelope.scalarOf, phrase_eval, Var.get])
            ⟨unitInclusion_measurable⟩
      | tail rest =>
          exact MeasDraw.constEq fun _ => by simp only [phrase_eval, Var.get]; rfl
  | literal form value =>
      intro context hCtx _ _ _ input
      subst hCtx
      exact MeasDraw.constEq fun _ => by simp only [phrase_eval]; rfl
  | unary op child childIH =>
      intro context hCtx pure envelope found input
      subst hCtx
      cases keeps : UnaryOp.enveloped op with
      | false => simp [envelopeOf, keeps] at found
      | true =>
          simp [envelopeOf, keeps] at found
          have ih := childIH rfl pure envelope found input
          cases op with
          | widen le =>
              exact MeasDraw.ofEq
                (fun _ => by simp only [Envelope.scalarOf, phrase_eval, UnaryOp.eval]) ih
          | neg =>
              exact MeasDraw.ofEq
                (fun _ => by simp only [Envelope.scalarOf, phrase_eval, UnaryOp.eval, base])
                ⟨MeasurableMap.comp neg_measurable ih.map⟩
          | _ => simp [UnaryOp.enveloped] at keeps
  | binary op left right leftIH rightIH =>
      intro context hCtx pure envelope found input
      subst hCtx
      cases combineFound : BinaryOp.combine? op with
      | none => simp [envelopeOf, combineFound] at found
      | some combine =>
          cases leftFound : envelopeOf left with
          | none => simp [envelopeOf, combineFound, leftFound] at found
          | some leftEnvelope =>
              cases rightFound : envelopeOf right with
              | none => simp [envelopeOf, combineFound, leftFound, rightFound] at found
              | some rightEnvelope =>
                  have ihL := leftIH rfl (Pure.left pure) leftEnvelope leftFound input
                  have ihR := rightIH rfl (Pure.right pure) rightEnvelope rightFound input
                  cases op with
                  | add _ =>
                      exact MeasDraw.ofEq
                        (fun _ => by simp only [Envelope.scalarOf, phrase_eval, BinaryOp.eval, base])
                        ⟨measurable_add ihL.map ihR.map⟩
                  | sub =>
                      exact MeasDraw.ofEq
                        (fun _ => by simp only [Envelope.scalarOf, phrase_eval, BinaryOp.eval, base])
                        ⟨measurable_sub ihL.map ihR.map⟩
                  | mul _ =>
                      exact MeasDraw.ofEq
                        (fun _ => by simp only [Envelope.scalarOf, phrase_eval, BinaryOp.eval, base])
                        ⟨measurable_mul ihL.map ihR.map⟩
                  | _ => cases combineFound
  | _ =>
      intro _ _ _ _ found
      simp [envelopeOf] at found

theorem envelopeOf_drawn_measurable {context : Ctx} {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    {envelope : Envelope (.real .unitInterval :: context)} (found : envelopeOf value = some envelope)
    (input : Env base context) :
    MeasurableMap unitBorel borel fun draw : UnitInterval =>
      (value.eval base pure (draw, input)).val :=
  (envelopeOf_drawn_measurable_gen value rfl pure envelope found input).map

private theorem envelopeOf_dual_measurable_gen {ctx : Ctx} {judgment : Judgment}
    (phrase : Phrase ctx judgment) :
    ∀ {context : Ctx} (hCtx : ctx = .real .unitInterval :: context)
      (_pure : Pure phrase) (envelope : Envelope ctx),
      envelopeOf phrase = some envelope →
        match judgment, phrase with
        | .val ty, value =>
            ∀ (dualPure : Pure (Dual.Core.dualValue value))
              (dualInput : Env base (Dual.Core.dualCtx context)),
              MeasDraw (fun draw : UnitInterval =>
                (dualPairOf ty ((Dual.Core.dualValue value).eval base dualPure
                  (congrArg Dual.Core.dualCtx hCtx ▸ (draw, dualInput)))).1) ∧
              MeasDraw (fun draw : UnitInterval =>
                (dualPairOf ty ((Dual.Core.dualValue value).eval base dualPure
                  (congrArg Dual.Core.dualCtx hCtx ▸ (draw, dualInput)))).2)
        | _, _ => True := by
  induction phrase with
  | var boundVar =>
      intro context hCtx _ _ _ _ dualInput
      subst hCtx
      cases boundVar with
      | head =>
          exact ⟨MeasDraw.ofEq (f := unitInclusion)
              (fun _ => by simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.dualVar,
                dualPairOf, phrase_eval, Var.get])
              ⟨unitInclusion_measurable⟩,
            MeasDraw.constEq fun _ => rfl⟩
      | tail rest =>
          exact ⟨MeasDraw.constEq fun _ => by
              simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval, Dual.Core.dualVar,
                Var.get]; rfl,
            MeasDraw.constEq fun _ => by
              simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval, Dual.Core.dualVar,
                Var.get]; rfl⟩
  | literal form value =>
      intro context hCtx _ _ found _ dualInput
      subst hCtx
      cases form with
      | real domain =>
          cases domain <;>
            exact ⟨MeasDraw.constEq fun _ => by
                simp only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                  LiteralForm.dualValue, dualPairOf, phrase_eval]; rfl,
              MeasDraw.constEq fun _ => by
                simp only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                  LiteralForm.dualValue, dualPairOf, phrase_eval]; rfl⟩
      | _ => simp [envelopeOf, LiteralForm.rat?] at found
  | unary op child childIH =>
      intro context hCtx pure envelope found dualPure dualInput
      subst hCtx
      cases keeps : UnaryOp.enveloped op with
      | false => simp [envelopeOf, keeps] at found
      | true =>
          simp [envelopeOf, keeps] at found
          have ih := childIH rfl pure envelope found (Dual.Core.dualValue_pure pure) dualInput
          cases op with
          | widen le =>
              rename_i d e
              cases d <;> cases e <;> (try exact absurd le (by decide))
              all_goals
                refine ⟨?_, ?_⟩
                · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
                    Dual.Core.unary, Dual.Core.Body.widen, dualPairOf, phrase_eval, Var.get,
                    UnaryOp.eval, id] using ih.1
                · first
                    | simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
                        Dual.Core.unary, Dual.Core.Body.widen, dualPairOf, phrase_eval, Var.get,
                        UnaryOp.eval, id] using ih.2
                    | exact MeasDraw.constEq fun _ => by
                        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
                          dualPairOf, phrase_eval, UnaryOp.eval]
                        rfl
          | neg =>
              refine ⟨?_, ?_⟩
              · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
                  Dual.Core.unary, Dual.Core.Body.neg, dualPairOf, phrase_eval, Var.get,
                  UnaryOp.eval, base] using
                  (⟨MeasurableMap.comp neg_measurable ih.1.map⟩ : MeasDraw _)
              · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
                  Dual.Core.unary, Dual.Core.Body.neg, dualPairOf, phrase_eval, Var.get,
                  UnaryOp.eval, base] using
                  (⟨MeasurableMap.comp neg_measurable ih.2.map⟩ : MeasDraw _)
          | _ => simp [UnaryOp.enveloped] at keeps
  | binary op left right leftIH rightIH =>
      intro context hCtx pure envelope found dualPure dualInput
      subst hCtx
      cases combineFound : BinaryOp.combine? op with
      | none => simp [envelopeOf, combineFound] at found
      | some combine =>
          cases leftFound : envelopeOf left with
          | none => simp [envelopeOf, combineFound, leftFound] at found
          | some leftEnvelope =>
              cases rightFound : envelopeOf right with
              | none => simp [envelopeOf, combineFound, leftFound, rightFound] at found
              | some rightEnvelope =>
                  have ihL := leftIH rfl (Pure.left pure) leftEnvelope leftFound
                    (Dual.Core.dualValue_pure (Pure.left pure)) dualInput
                  have ihR := rightIH rfl (Pure.right pure) rightEnvelope rightFound
                    (Dual.Core.dualValue_pure (Pure.right pure)) dualInput
                  cases op with
                  | add row =>
                      rename_i d e r
                      cases d <;> cases e <;> cases r <;> cases row
                      all_goals
                        refine ⟨?_, ?_⟩
                        · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                            Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                            Dual.Core.Body.add, Dual.Core.dualCast, dualPairOf, phrase_eval,
                            Var.get, BinaryOp.eval, UnaryOp.eval, base] using
                            (⟨measurable_add ihL.1.map ihR.1.map⟩ : MeasDraw _)
                        · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                            Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                            Dual.Core.Body.add, Dual.Core.dualCast, dualPairOf, phrase_eval,
                            Var.get, BinaryOp.eval, UnaryOp.eval, base] using
                            (⟨measurable_add ihL.2.map ihR.2.map⟩ : MeasDraw _)
                  | sub =>
                      refine ⟨?_, ?_⟩
                      · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                          Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                          Dual.Core.Body.sub, dualPairOf, phrase_eval, Var.get, BinaryOp.eval,
                          base] using
                          (⟨measurable_sub ihL.1.map ihR.1.map⟩ : MeasDraw _)
                      · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                          Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                          Dual.Core.Body.sub, dualPairOf, phrase_eval, Var.get, BinaryOp.eval,
                          base] using
                          (⟨measurable_sub ihL.2.map ihR.2.map⟩ : MeasDraw _)
                  | mul row =>
                      rename_i d e r
                      cases d <;> cases e <;> cases r <;> cases row
                      all_goals
                        refine ⟨?_, ?_⟩
                        · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                            Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                            Dual.Core.Body.mul, Dual.Core.dualCast, Dual.Core.widenValue_eval_val,
                            dualPairOf, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
                            base] using
                            (⟨measurable_mul ihL.1.map ihR.1.map⟩ : MeasDraw _)
                        · simpa only [Dual.Core.dualValue, Dual.Core.dualPhrase,
                            Dual.Core.BinaryOp.dual, Dual.Core.binary, Dual.Core.unary,
                            Dual.Core.Body.mul, Dual.Core.dualCast, Dual.Core.widenValue_eval_val,
                            dualPairOf, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
                            base] using
                            (⟨measurable_add (measurable_mul ihL.2.map ihR.1.map)
                              (measurable_mul ihL.1.map ihR.2.map)⟩ : MeasDraw _)
                  | _ => cases combineFound
  | _ =>
      intro _ _ _ _ found
      simp [envelopeOf] at found

theorem envelopeOf_dual_tangent_measurable {context : Ctx} {value : (context, 𝕀) ⊢ ℝ}
    {pure : Pure value} {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) (dualInput : Env base (Dual.Core.dualCtx context)) :
    MeasurableMap unitBorel borel fun draw : UnitInterval =>
      ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (draw, dualInput)).2.val :=
  (envelopeOf_dual_measurable_gen value rfl pure envelope found (Dual.Core.dualValue_pure pure)
    dualInput).2.map

end DrawMeasurable

section Site

variable {context : Ctx}

/-- An envelope of a reading beneath a unit-interval draw is a site envelope:
along a related curve the moving coordinates give one neighborhood, and the
draw, held at every point, changes nothing there. -/
theorem Envelope.site {envelope : Envelope (.real .unitInterval :: context)}
    {reading : Env base (.real .unitInterval :: context) → selection.Carrier}
    (holds : envelope.Holds reading) :
    Envelope.SiteEnvelope side context (fun input (draw : UnitInterval) => reading (draw, input))
      (fun input => envelope.size.untail.atInput input)
      (fun dual => envelope.value.untail.atDual dual)
      (fun dual => envelope.slope.untail.atDual dual) where
  size_le input draw := by
    show le (abs (reading (draw, input))) (envelope.size.untail.atInput input)
    rw [← Bound.atInput_untail draw input]
    exact holds.1 (draw, input)
  slope_nonnegative dual := Bound.atDual_nonnegative dual _
  near curve dual related := by
    have controlled := Dual.Relation.EnvRelated.controlled related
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
theorem drawn_measurable {environment : FirstOrderContext context} {value : (context, 𝕀) ⊢ ℝ}
    {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .all) value pure)
    (input : Env base context) :
    MeasurableMap unitBorel borel fun draw : UnitInterval =>
      (value.eval base pure (draw, input)).val :=
  MeasurableMap.comp (real_inclusion_measurable .all)
    (MeasurableMap.comp measurable
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input)))

/-- A returned value with an envelope dominates its difference quotients at a
uniform draw, with no first-order premise on the surrounding context. -/
@[trust_claim] theorem Envelope.dominatedAt {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) (domain : Env base context → Prop) :
    AlongRelated (side := side) context domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = (value.eval base pure (draw, curve step)).val) ∧
          HasDominatedDifferenceQuotients family zero side :=
  (Envelope.site (side := side) (envelopeOf_sound value pure envelope found)).dominated
    uniform01_isProbability (envelopeOf_drawn_measurable found) domain

/-- A returned value with an envelope dominates its difference quotients at a
uniform draw: the uniform rule's premise, for any domain. -/
@[trust_claim] theorem Envelope.dominated {environment : FirstOrderContext context}
    {value : (context, 𝕀) ⊢ ℝ} {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .all) value pure)
    {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) (domain : Env base context → Prop) :
    AlongRelated (side := side) context domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = (value.eval base pure (draw, curve step)).val) ∧
          HasDominatedDifferenceQuotients family zero side :=
  (Envelope.site (side := side) (envelopeOf_sound value pure envelope found)).dominated
    uniform01_isProbability (drawn_measurable (environment := environment) measurable) domain

/-- The draw beside a related curve is related to itself beside the dual
input: it is held fixed. -/
theorem drawRelated {curve : selection.Carrier → Env base context}
    {dual : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dual) (draw : UnitInterval) :
    Dual.Relation.EnvRelated side (.real .unitInterval :: context)
      (fun moment => (draw, curve moment)) (draw, dual) :=
  ⟨⟨NearZeroOn.of_forall fun _ => rfl, rfl⟩, related⟩

/-- At a uniform draw, a returned value with an envelope differentiates under
the integral: the derivative of its mean along a related curve is the mean of
its dual's tangent. Nothing about the exchange or context order is assumed. -/
@[trust_claim] theorem Envelope.interchange
    {value : (context, 𝕀) ⊢ ℝ} (pure : Pure value)
    {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dualInput) :
    ∃ family : IntegralFamily uniform01,
      (∀ step draw, family.integrand step draw = (value.eval base pure (draw, curve step)).val) ∧
        ∃ derivative,
          DifferentiatesUnderIntegral family zero
            (fun draw => ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (draw, dualInput)).2.val)
            derivative side := by
  obtain ⟨family, agrees, dominated⟩ := Envelope.dominatedAt (side := side)
    (pure := pure) found (fun _ => True) curve dualInput related (NearZeroOn.of_forall fun _ => True.intro)
  refine ⟨family, agrees, differentiatesUnderIntegral_of_dominated dominated (fun draw => ?_)
    (envelopeOf_dual_tangent_measurable (pure := pure) found dualInput)⟩
  have jet := Dual.dualValue_related value pure (drawRelated related draw)
    (envelopeOf_admissible value pure envelope found _)
  have same : (fun step => family.integrand step draw) =
      fun step => (value.eval base pure (draw, curve step)).val := funext fun step =>
    agrees step draw
  rw [same]
  exact jet.2

/-- The generated readouts of a returned value with an envelope, at a draw: the
dual's value is the value at the curve's start, within the value bound, and its
tangent is the derivative there, within the slope bound. -/
theorem Envelope.readouts {value : (context, 𝕀) ⊢ ℝ} (pure : Pure value)
    {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dualInput) (draw : UnitInterval) :
    le (abs ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (draw, dualInput)).1.val)
        (envelope.value.untail.atDual dualInput) ∧
      le (abs ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (draw, dualInput)).2.val)
        (envelope.slope.untail.atDual dualInput) := by
  have site := Envelope.site (side := side) (envelopeOf_sound value pure envelope found)
  have near := site.near curve dualInput related
  have jet := Dual.dualValue_related value pure (drawRelated related draw)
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
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.BindIntegrable.ofReturn
    {environment : FirstOrderContext context} {value : (context, 𝕀) ⊢ ℝ}
    (pure : Pure value)
    {envelope : Envelope (.real .unitInterval :: context)}
    (found : envelopeOf value = some envelope) (domain : Env base context → Prop)
    {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dualInput) :
    BindIntegrable (FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval))
      (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)
      (Code.Generated.uniform environment) (Code.Generated.ret value pure)
      (Loss.identity context domain).toLossData curve dualInput side := by
  let loss := (Loss.identity context domain).toLossData
  have site := Envelope.site (side := side) (envelopeOf_sound value pure envelope found)
  have joint : ∀ input,
      Integrability.IntegrableEnvelope
        (((FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval)).bind
            (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)).kernel
          input)
        fun outcome => outcome.val := by
    intro input
    show Integrability.IntegrableEnvelope
      (((FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval)).bind
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)).kernel
        input)
      _
    rw [bind_return_apply (.real .unitInterval) value pure,
      FirstOrderInterpretation.kernel_uniform_apply (e := environment)]
    exact Integrability.IntegrableEnvelope.map uniform01_isProbability _ _
      (real_inclusion_measurable .all) (envelope.size.untail.atInput input)
      (Measure.ae_of_forall fun draw => site.size_le input draw)
  have unit :
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder (.real .unitInterval))
            Code.jetFirstOrder)).Measurable
          fun point : (Dual.Core.dualTy (ty% 𝕀)).denote base × Dual.Core.Jet.denote base =>
            point.2.1.val = one ∧ point.2.2.val = zero :=
    Space.inter _
      (measurable_eq
        (MeasurableMap.comp (real_inclusion_measurable .all)
          (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
        (MeasurableMap.constant _ _ one))
      (measurable_eq
        (MeasurableMap.comp (real_inclusion_measurable .all)
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
        (MeasurableMap.constant _ _ zero))
  have drawn := Code.Generated.uniform_ae environment dualInput unit fun _ => ⟨rfl, rfl⟩
  have probability :=
    (Code.Generated.bind (Code.Generated.uniform environment)
        (Code.Generated.ret (result := .real .all) value pure)).interpretation.kernel_isProbability
      dualInput
  refine BindIntegrable.ofEnvelopes (NearZeroOn.of_forall fun step => ⟨joint (curve step)⟩)
    ⟨Integrability.IntegrableEnvelope.const probability (loss.primalReadout_measurable dualInput)
        (envelope.value.untail.atDual dualInput)
        (Code.Generated.bind_ret_ae _ value pure dualInput
          (Integrability.measurable_abs_le (loss.primalReadout_measurable dualInput) _) drawn
          fun point weight => ?_)⟩
    ⟨Integrability.IntegrableEnvelope.const probability (loss.tangentReadout_measurable dualInput)
        (envelope.slope.untail.atDual dualInput)
        (Code.Generated.bind_ret_ae _ value pure dualInput
          (Integrability.measurable_abs_le (loss.tangentReadout_measurable dualInput) _) drawn
          fun point weight => ?_)⟩
    (Measure.ae_of_forall fun _ => by
      rw [Code.Generated.ret_kernel]
      exact ⟨Integrability.IntegrableEnvelope.dirac _ (loss.primalReadout_measurable dualInput)⟩)
    (Measure.ae_of_forall fun _ => by
      rw [Code.Generated.ret_kernel]
      exact ⟨Integrability.IntegrableEnvelope.dirac _ (loss.tangentReadout_measurable dualInput)⟩)
  · have bounds := Envelope.readouts (side := side) pure
      found related point.1
    show le
      (abs (mul ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput)).1.val
        (mul point.2.1.val one)))
      (envelope.value.untail.atDual dualInput)
    generalize (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput) = jet at bounds ⊢
    rw [weight.1, mul_one, mul_one]
    exact bounds.1
  · have bounds := Envelope.readouts (side := side) pure
      found related point.1
    show le
      (abs (add
        (mul ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput)).2.val
          (mul point.2.1.val one))
        (mul ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput)).1.val
          (add (mul point.2.2.val one) (mul point.2.1.val zero)))))
      (envelope.slope.untail.atDual dualInput)
    generalize (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput) = jet at bounds ⊢
    rw [weight.1, weight.2,
      show add (mul jet.2.val (mul one one)) (mul jet.1.val (add (mul zero one) (mul one zero))) =
        jet.2.val by real_grind]
    exact bounds.2

end Site

end RePPL.Inference.ADEV.Rules.Analytic

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
