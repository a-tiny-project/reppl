module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.ADEV.Plan
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.ADEV.Requests.Directional
public import RePPL.Inference.ADEV.Dual.Line
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The directional answer of the continuous ADEV fold.

A real family `θ ⊢ p` built by the fold against the identity loss answers the
directional request. The delivered estimator runs in the context of a direction
over a parameter. It zips the two into the dual of the parameter, one tangent
per real coordinate, and runs the fold's generated program there. Then it
returns the product of the result's jet and the weight's jet. Its two
coordinates are the identity loss's primal and tangent readouts.

Soundness gives the rest. The line through the parameter in the direction is a
curve of environments, and the zipped dual is related to it, so the generated
law estimates the family's expectation at the parameter and its derivative
along the line. The expectation is the signed integral of the family's kernel,
extended to every parameter, and it agrees with the certified objective near
every point of the line.

A derivative along a line reads the family on a stretch of the line, so the
answer needs every line through a valid parameter to stay valid for a while.
That is `DirectionalNeighborhood`, and it is the one premise `adevPlan` adds to
the fold's own. The fold is asked about the identity loss on the valid domain,
and along each line the neighborhood is exactly the domain hypothesis
soundness takes, so a rewrite or a summary that holds only on valid parameters
serves the answer.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Sound

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Inference.Derivative.Continuous (Estimates)

/-! ### Zipping a line into a dual -/

/-- A variable of a Euclidean type is pure. -/
theorem var_pure {context : Ctx} {ty : Ty}
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (boundVar : Var context ty) :
    Pure (Phrase.var boundVar) :=
  euclidean.firstOrder.total

/-- The first projection of a pure pair of Euclidean coordinates is pure. -/
theorem first_pure {context : Ctx} {left right : Ty}
    (leftSpace : ADEV.Requests.Directional.Euclidean left)
    (rightSpace : ADEV.Requests.Directional.Euclidean right) {pair : context ⊢ left × right}
    (pure : Pure pair) : Pure (Phrase.projectFirst pair) := by
  show (left.total && (right.total && pair.admitted)) = true
  rw [leftSpace.firstOrder.total, rightSpace.firstOrder.total, pure]
  rfl

/-- The second projection of a pure pair of Euclidean coordinates is pure. -/
theorem second_pure {context : Ctx} {left right : Ty}
    (leftSpace : ADEV.Requests.Directional.Euclidean left)
    (rightSpace : ADEV.Requests.Directional.Euclidean right) {pair : context ⊢ left × right}
    (pure : Pure pair) : Pure (Phrase.projectSecond pair) := by
  show (left.total && (right.total && pair.admitted)) = true
  rw [leftSpace.firstOrder.total, rightSpace.firstOrder.total, pure]
  rfl

/-- One lane of a tensor, read beneath a new binder for its index. -/
abbrev lane {context : Ctx} {shape : Shape} {element : Ty}
    (tensor : Phrase context (.val (.tensor shape element))) :
    Phrase (.index shape :: context) (.val element) :=
  ch% laneIndex ⊢ (tensor.weaken (.index shape))[laneIndex]

/-- A lane of a pure tensor is pure. -/
theorem lane_pure {context : Ctx} {shape : Shape} {element : Ty}
    {tensor : Phrase context (.val (.tensor shape element))} (pure : Pure tensor) :
    Pure (lane tensor) :=
  Bool.and_eq_true_iff.mpr ⟨(tensor.admitted_rename _).trans pure, (FirstOrder.index shape).total⟩

/-- A lane reads the tensor at the bound index. -/
@[trust_claim] theorem lane_eval {context : Ctx} {shape : Shape} {element : Ty}
    (tensor : Phrase context (.val (.tensor shape element))) (pure : Pure (lane tensor))
    (tensorPure : Pure tensor) (index : Shape.Index shape) (input : Env base context) :
    (lane tensor).eval base pure (index, input) = tensor.eval base tensorPure input index := by
  simp only [phrase_eval, Var.get]
  show (tensor.rename (Renaming.weaken (.index shape))).eval base _ (index, input) index = _
  rw [Phrase.eval_rename]
  show tensor.eval base _ (Renaming.eval base (Renaming.weaken (.index shape)) (index, input))
      index = _
  rw [Renaming.eval_weaken]

/-- A point and a direction as one dual value: each real coordinate of the
point paired with the direction's coordinate as its tangent. A tensor's lanes
are zipped one at a time. -/
def lineValue :
    {context : Ctx} →
      {ty : Ty} →
      ADEV.Requests.Directional.Euclidean ty →
      (context ⊢ ty) →
      (context ⊢ ty) →
      (context ⊢ Dual.Core.dualTy ty)
  | _, _, .real, point, direction => ch% (point, direction)
  | _, _, .product left right, point, direction =>
      ch% ((show Val _ _ from lineValue left (ch% point.1) (ch% direction.1)),
        (show Val _ _ from lineValue right (ch% point.2) (ch% direction.2)))
  | _, _, .tensor _ element, point, direction =>
      ch% tabulate fun _index =>
        (show Val _ _ from lineValue element (lane point) (lane direction))

/-- The zipped value denotes the line's jet. -/
@[trust_claim] theorem lineValue_eval :
    {context : Ctx} →
      {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point direction : context ⊢ ty) →
      (pure : Pure (lineValue euclidean point direction)) →
      (pointPure : Pure point) →
      (directionPure : Pure direction) →
      (input : Env base context) →
      (lineValue euclidean point direction).eval base pure input =
        Dual.lineJet euclidean (point.eval base pointPure input)
          (direction.eval base directionPure input)
  | _, _, .real, point, direction, _, _, _, input => by
      show Phrase.eval base (Phrase.pair point direction) _ input = _
      simp only [phrase_eval] <;> rfl
  | _, _, .tensor _ element, point, direction, pure, pointPure, directionPure, input =>
      funext fun index => by
        show Phrase.eval base (Phrase.tabulate (lineValue element (lane point) (lane direction))) _
            input index = _
        simp only [phrase_eval]
        show (lineValue element (lane point) (lane direction)).eval base pure (index, input) =
          Dual.lineJet element (point.eval base pointPure input index)
            (direction.eval base directionPure input index)
        rw [lineValue_eval element _ _ pure (lane_pure pointPure) (lane_pure directionPure),
          lane_eval point _ pointPure, lane_eval direction _ directionPure]
  | _, _, .product left right, point, direction, pure, pointPure, directionPure, input => by
      show Phrase.eval base
          (Phrase.pair (lineValue left (.projectFirst point) (.projectFirst direction))
            (lineValue right (.projectSecond point) (.projectSecond direction)))
          _ input = _
      simp only [phrase_eval]
      show ((lineValue left _ _).eval base (Pure.left pure) input,
          (lineValue right _ _).eval base (Pure.right pure) input) = _
      rw [lineValue_eval left _ _ (Pure.left pure) (first_pure left right pointPure)
          (first_pure left right directionPure) input,
        lineValue_eval right _ _ (Pure.right pure) (second_pure left right pointPure)
          (second_pure left right directionPure) input]
      simp only [phrase_eval] <;> rfl

/-- The zipped value is pure when the point and direction are. -/
theorem lineValue_pure :
    {context : Ctx} →
      {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      {point direction : context ⊢ ty} →
      Pure point →
      Pure direction →
      Pure (lineValue euclidean point direction)
  | _, _, .real, _, _, pointPure, directionPure => ValueMeasurable.both pointPure directionPure
  | _, _, .tensor _ element, _, _, pointPure, directionPure =>
      lineValue_pure element (lane_pure pointPure) (lane_pure directionPure)
  | _, _, .product left right, _, _, pointPure, directionPure =>
      ValueMeasurable.both
        (lineValue_pure left (first_pure left right pointPure) (first_pure left right directionPure))
        (lineValue_pure right (second_pure left right pointPure)
          (second_pure left right directionPure))

/-- The zipped value of the estimator's parameter and direction is pure. -/
theorem lined_pure {ty : Ty} (euclidean : ADEV.Requests.Directional.Euclidean ty) :
    Pure (lineValue euclidean (Phrase.var (Var.tail Var.head) : Phrase [ty, ty] (.val ty))
      (Phrase.var Var.head)) :=
  lineValue_pure euclidean (var_pure euclidean _) (var_pure euclidean _)

/-! ### The estimator -/

variable {ty : Ty}

/-- The empty context renames into every context. -/
def emptyRenaming (target : Ctx) : Renaming [] target := fun boundVar => nomatch boundVar

/-- The renaming that reads a one-variable dual context beneath the direction
and the parameter. -/
def lineRenaming (bound ty : Ty) : Renaming [bound] [bound, ty, ty] :=
  Renaming.lift (emptyRenaming [ty, ty])

/-- Reading the one-variable dual context keeps its head. -/
theorem lineRenaming_eval {bound : Ty} (value : bound.denote base) (rest : Env base [ty, ty]) :
    Renaming.eval base (lineRenaming bound ty) (value, rest) = (value, ()) :=
  Renaming.eval_lift base _ value rest

/-- An entry's jet times its weight's, by the product rule: the identity
loss's two readouts of the entry. -/
def readEntry {context : Ctx} (entry : context ⊢ Code.entryTy (.real .all)) :
    context ⊢ Dual.Core.Jet :=
  Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) rfl) (ch% entry.1) (ch% entry.2)

/-- An entry's read jet is the identity loss's two readouts of the entry. -/
theorem readEntry_eval {context identity : Ctx} (entry : context ⊢ Code.entryTy (.real .all))
    (pure : Pure (readEntry entry)) (entryPure : Pure entry) (input : Env base context)
    (dualInput : Env base (Dual.Core.dualCtx identity)) :
    (readEntry entry).eval base pure input =
      (Dual.embedJet
        ((Rules.Loss.identity identity).primalReadout dualInput (entry.eval base entryPure input),
          (Rules.Loss.identity identity).tangentReadout dualInput
            (entry.eval base entryPure input))) := by
  simp only [readEntry, Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval,
      Dual.Core.widenValue_eval_val] <;> rfl

/-- The sum of a row's entry readouts. -/
def readEntries {context : Ctx} :
    (count : Nat) →
      (context ⊢ Code.entriesTy (Code.entryTy (.real .all)) count) →
      (context ⊢ Dual.Core.Jet)
  | 0, _ => ch% ((0 : ℝ), (0 : ℝ))
  | count + 1, entries =>
      Dual.Core.binary (Dual.Core.Body.add (d := .all) (e := .all) rfl) (readEntry (ch% entries.1))
        (readEntries count (ch% entries.2))

/-- What a shape delivers, read as one jet: the identity loss's two readings. -/
def readOutput {context : Ctx} :
    (shape : Code.ReadoutShape) →
      (context ⊢ shape.outputTy (.real .all)) →
      (context ⊢ Dual.Core.Jet)
  | .point, output => readEntry output
  | .terms count, output => readEntries count output

theorem readEntry_pure {context : Ctx} {entry : context ⊢ Code.entryTy (.real .all)}
    (entryPure : Pure entry) : Pure (readEntry entry) :=
  Code.binary_pure rfl rfl rfl (Code.Body.mul_pure rfl) (Code.projectFirst_pure rfl rfl entryPure)
    (Code.projectSecond_pure rfl rfl entryPure)

theorem readEntries_pure {context : Ctx} :
    (count : Nat) →
      {entries : context ⊢ Code.entriesTy (Code.entryTy (.real .all)) count} →
      Pure entries →
      Pure (readEntries count entries)
  | 0, _, _ => rfl
  | count + 1, _, entriesPure =>
      Code.binary_pure rfl rfl rfl (Code.Body.add_pure rfl)
        (readEntry_pure (Code.projectFirst_pure rfl (Code.entriesTy_total rfl count) entriesPure))
        (readEntries_pure count
          (Code.projectSecond_pure rfl (Code.entriesTy_total rfl count) entriesPure))

theorem readOutput_pure {context : Ctx} :
    (shape : Code.ReadoutShape) →
      {output : context ⊢ shape.outputTy (.real .all)} →
      Pure output →
      Pure (readOutput shape output)
  | .point, _, outputPure => readEntry_pure outputPure
  | .terms count, _, outputPure => readEntries_pure count outputPure

/-- What the estimator reads of the output bound at its head is pure. -/
theorem readHead_pure {context : Ctx} (shape : Code.ReadoutShape) :
    Pure (readOutput shape
      (Phrase.var Var.head : Phrase (shape.outputTy (.real .all) :: context)
        (.val (shape.outputTy (.real .all))))) :=
  readOutput_pure shape (Code.var_pure (Code.ReadoutShape.outputTy_total rfl shape) _)

/-- A row's read jet is the identity loss's two readings of the row. -/
theorem readEntries_eval {context identity : Ctx}
    (input : Env base context) (dualInput : Env base (Dual.Core.dualCtx identity)) :
    (count : Nat) →
      {entries : context ⊢ Code.entriesTy (Code.entryTy (.real .all)) count} →
      (entriesPure : Pure entries) →
      (pure : Pure (readEntries count entries)) →
      (readEntries count entries).eval base pure input =
        (Dual.embedJet
          ((Rules.Loss.identity identity).entriesPrimal dualInput count
              (entries.eval base entriesPure input),
            (Rules.Loss.identity identity).entriesTangent dualInput count
              (entries.eval base entriesPure input)))
  | 0, _, _, _ => by
      have nothing : base.rat 0 = zero := ofRat_zero
      show Phrase.eval base (Phrase.pair (.rat .all ⟨0, rfl⟩) (.rat .all ⟨0, rfl⟩)) _ input = _
      simp only [phrase_eval, LiteralForm.denote]
      change (⟨base.rat 0, _⟩, ⟨base.rat 0, _⟩) = Dual.embedJet (zero, zero)
      apply Prod.ext <;> apply Subtype.ext <;> exact nothing
  | count + 1, entries, entriesPure, _ => by
      have firstPure : Pure (Phrase.projectFirst entries) :=
        Code.projectFirst_pure rfl (Code.entriesTy_total rfl count) entriesPure
      have restPure : Pure (Phrase.projectSecond entries) :=
        Code.projectSecond_pure rfl (Code.entriesTy_total rfl count) entriesPure
      change Phrase.eval base (Dual.Core.binary (Dual.Core.Body.add rfl) (readEntry (.projectFirst entries))
        (readEntries count (.projectSecond entries))) _ input = _
      simp only [Dual.Core.binary, Dual.Core.Body.add, phrase_eval, Var.get, BinaryOp.eval,
        readEntry_eval (identity := identity) _ _ firstPure input dualInput,
        readEntries_eval input dualInput count restPure]
      rfl

/-- What a shape delivers reads as the identity loss's two readings of it. -/
theorem readOutput_eval {context identity : Ctx}
    (input : Env base context) (dualInput : Env base (Dual.Core.dualCtx identity)) :
    (shape : Code.ReadoutShape) →
      {output : context ⊢ shape.outputTy (.real .all)} →
      (outputPure : Pure output) →
      (pure : Pure (readOutput shape output)) →
      (readOutput shape output).eval base pure input =
        (Dual.embedJet
          ((Rules.Loss.identity identity).primalReading dualInput shape
              (output.eval base outputPure input),
            (Rules.Loss.identity identity).tangentReading dualInput shape
              (output.eval base outputPure input)))
  | .point, output, outputPure, pure => readEntry_eval output pure outputPure input dualInput
  | .terms count, _, outputPure, pure => readEntries_eval input dualInput count outputPure pure

/-- The delivered estimator: zip the parameter and the direction into the
parameter's dual, run the generated program there, and read what it delivers:
the sum, over its entries, of the product of an entry's jet and its weight's
jet. -/
def estimator (euclidean : ADEV.Requests.Directional.Euclidean ty) {shape : Code.ReadoutShape}
    (generated : Code.Generated euclidean.parameter_context (.real .all) shape) :
    [ty, ty] ⊢ Prob (ℝ × ℝ) :=
  let lined : [ty, ty] ⊢ Dual.Core.dualTy ty :=
    ch% point, direction ⊢ lineValue euclidean point direction
  ch% do
    let dualInput ← pure lined
    let output ← generated.program.rename (lineRenaming (Dual.Core.dualTy ty) ty)
    pure (readOutput shape output)

/-- The estimator's interpretation. -/
theorem estimatorInterpretation (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {shape : Code.ReadoutShape}
    (generated : Code.Generated euclidean.parameter_context (.real .all) shape) :
    FirstOrderInterpretation euclidean.estimator_context ADEV.Requests.Directional.pair_type
      (estimator euclidean generated) :=
  let lined := FirstOrderContext.cons (Dual.Core.dual_firstOrder euclidean.firstOrder)
    euclidean.estimator_context
  FirstOrderInterpretation.bind (a := Dual.Core.dual_firstOrder euclidean.firstOrder)
    (FirstOrderInterpretation.ret (value := _)
      (lined_pure euclidean))
    (FirstOrderInterpretation.bind (a := shape.output_firstOrder (FirstOrder.real .all))
      (generated.interpretation.rename (lineRenaming (Dual.Core.dualTy ty) ty) lined)
      (FirstOrderInterpretation.ret (value := _)
        (readHead_pure shape)))

/-- The estimator's law at a direction over a parameter is the generated law at
the line's jet, read through the identity loss's two readings. -/
@[trust_claim] theorem estimator_estimates
    (euclidean : ADEV.Requests.Directional.Euclidean ty) {shape : Code.ReadoutShape}
    (generated : Code.Generated euclidean.parameter_context (.real .all) shape)
    (point direction : ty.denote base) {value slope : selection.Carrier}
    (estimates : Estimates
      ((generated.interpretation).kernel (Dual.lineJet euclidean point direction, ()))
      ((Rules.Loss.identity [ty]).primalReading (Dual.lineJet euclidean point direction, ()) shape)
      ((Rules.Loss.identity [ty]).tangentReading (Dual.lineJet euclidean point direction, ()) shape)
      value slope) :
    Estimates ((estimatorInterpretation euclidean generated).kernel (direction, point, ()))
      (fun pair => pair.1.val) (fun pair => pair.2.val) value slope := by
  erw [FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder euclidean.firstOrder)
    (lined_pure euclidean),
    Rules.bind_return_apply (shape.output_firstOrder (FirstOrder.real .all)) _
      (readHead_pure shape)]
  refine (Estimates.map_iff _ _ _
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _))).mpr
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _ generated.interpretation, lineRenaming_eval,
    lineValue_eval euclidean (.var (.tail .head)) (.var .head) _ (var_pure euclidean _)
      (var_pure euclidean _)]
  simp only [phrase_eval, Var.get]
  refine estimates.congr (fun outcome => ?_) (fun outcome => ?_)
  · rw [readOutput_eval (context := Code.ReadoutShape.outputTy (.real .all) shape :: _) (identity := [ty]) (outcome, _)
        (Dual.lineJet euclidean point direction, ()) shape (Code.var_pure (Code.ReadoutShape.outputTy_total rfl shape) _) _]
    simp only [phrase_eval, Var.get, Dual.embedJet]
  · rw [readOutput_eval (context := Code.ReadoutShape.outputTy (.real .all) shape :: _) (identity := [ty]) (outcome, _)
        (Dual.lineJet euclidean point direction, ()) shape (Code.var_pure (Code.ReadoutShape.outputTy_total rfl shape) _) _]
    simp only [phrase_eval, Var.get, Dual.embedJet]
  case k =>
    exact FirstOrderInterpretation.bind (a := shape.output_firstOrder (FirstOrder.real .all))
      (generated.interpretation.rename (lineRenaming (Dual.Core.dualTy ty) ty)
        (FirstOrderContext.cons (Dual.Core.dual_firstOrder euclidean.firstOrder)
          euclidean.estimator_context))
      (FirstOrderInterpretation.ret (value := _)
        (readHead_pure shape))

/-! ### The answer -/

variable {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- The environments of a valid parameter, the domain the answer asks the fold
about. -/
@[trust_claim] def validDomain (valid : ty.denote base → Prop) : Env base [ty] → Prop :=
  fun input => valid input.1

variable {side : Side}

/-- The family's expectation, extended to every parameter as a signed integral. -/
noncomputable def foldExpectation (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) side))
    (point : ty.denote base) : selection.Carrier :=
  Rules.signedIntegral ((built.interpretation).kernel (point, ())) fun sample => sample.val

/-- The mean of the generated tangent readout at the line's jet. -/
noncomputable def foldSlope (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) side))
    (point direction : ty.denote base) : selection.Carrier :=
  Rules.signedIntegral
    ((built.generated.interpretation).kernel (Dual.lineJet euclidean point direction, ()))
    ((Rules.Loss.identity [ty]).tangentReadout (Dual.lineJet euclidean point direction, ()))

/-- The directional jet the fold delivers. -/
noncomputable def foldJet (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) side)) :
    ADEV.Requests.Directional.DirectionalJet valid where
  value point := foldExpectation euclidean built point.val
  derivative point direction := foldSlope euclidean built point.val direction

/-- Soundness along the line through a parameter: the family's expectation is
certified there, it is differentiable along the line with the fold's slope, and
the generated law estimates both. It needs the line to stay valid near the
parameter. -/
@[trust_claim] theorem built_line (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) side))
    (point direction : ty.denote base)
    (inside : NearZeroOn side fun step => valid (euclidean.line point direction step)) :
    HasRealIntegral ((built.interpretation).kernel (point, ())) (fun sample => sample.val)
        (foldExpectation euclidean built point) ∧
      HasDerivativeOn side
        (fun step => foldExpectation euclidean built (euclidean.line point direction step)) zero
        (foldSlope euclidean built point direction) ∧
      Estimates
        ((built.generated.interpretation).kernel (Dual.lineJet euclidean point direction, ()))
        ((Rules.Loss.identity [ty]).primalReadout (Dual.lineJet euclidean point direction, ()))
        ((Rules.Loss.identity [ty]).tangentReadout (Dual.lineJet euclidean point direction, ()))
        (foldExpectation euclidean built point) (foldSlope euclidean built point direction) := by
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    built.sound (fun step => (euclidean.line point direction step, ()))
      (Dual.lineJet euclidean point direction, ()) ⟨Dual.line_related euclidean point direction, trivial⟩
      inside
  have measurable : MeasurableMap (FirstOrder.real .all).space borel fun sample => sample.val :=
    (Rules.Loss.identity [ty]).value_measurable (point, ())
  have atZero : HasRealIntegral
      ((built.interpretation).kernel (euclidean.line point direction zero, ()))
      (fun sample => sample.val) (objective zero) := near.at_zero
  rw [euclidean.line_zero] at atZero
  have valueEqual : foldExpectation euclidean built point = objective zero :=
    Rules.signedIntegral_eq measurable atZero
  have slopeEqual : foldSlope euclidean built point direction = slope := Rules.signedIntegral_eq
    ((Rules.Loss.identity [ty]).tangentReadout_measurable _) estimates.tangentMean
  have agree : Dual.Relation.AgreeNear side
      (fun step => foldExpectation euclidean built (euclidean.line point direction step))
      objective :=
    let ⟨radius, positive, holds⟩ := near
    ⟨radius, positive, fun step small => Rules.signedIntegral_eq measurable (holds step small)⟩
  refine ⟨valueEqual ▸ atZero, ?_, ?_⟩
  · rw [slopeEqual]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)
  · rw [valueEqual, slopeEqual]
    exact estimates

/-- The delivered mean slope reverses sign on the opposite parameter line.
Given sound right derivatives on ValueMeasurable.both lines, this is equivalent to two-sided
along-line differentiability with that slope. It asserts neither additivity
across directions nor samplewise linearity. -/
@[trust_claim] def TargetRegular (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (slope : { point // valid point } → ty.denote base → selection.Carrier) : Prop :=
  ∀ point direction, slope point (euclidean.negateDirection direction) = neg (slope point direction)

/-- Compatible delivered right mean slopes join on a complete parameter line.
The proof uses ValueMeasurable.both valid neighborhoods and never divides by a direction. -/
@[trust_claim] theorem built_line_regular (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) .right))
    (point : { point // valid point }) (direction : ty.denote base)
    (neighborhood : ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid
      point.val)
    (regular : TargetRegular euclidean valid (foldJet euclidean valid built).derivative) :
    HasDirectionalDerivative (foldExpectation euclidean built) (euclidean.line point.val direction)
      (foldSlope euclidean built point.val direction) := by
  have right :=
    (built_line euclidean built point.val direction
      (NearZeroOn.of_nearZero (neighborhood direction))).2.1
  have opposite :=
    (built_line euclidean built point.val (euclidean.negateDirection direction)
      (NearZeroOn.of_nearZero (neighborhood (euclidean.negateDirection direction)))).2.1
  have slopeEqual := regular point direction
  change foldSlope euclidean built point.val (euclidean.negateDirection direction) =
    neg (foldSlope euclidean built point.val direction) at slopeEqual
  rw [slopeEqual] at opposite
  apply hasDerivative_of_opposite_right right
  simpa only [euclidean.line_negateDirection] using opposite

/-- Given the fold's two certified right mean slopes, their antisymmetry is
exactly two-sided along-line differentiability with the delivered slope. -/
@[trust_claim] theorem targetRegular_iff (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) .right))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val) :
    TargetRegular euclidean valid (foldJet euclidean valid built).derivative ↔
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        HasDirectionalDerivative (foldExpectation euclidean built)
          (euclidean.line point.val direction) (foldSlope euclidean built point.val direction) := by
  constructor
  · intro regular point direction
    exact built_line_regular euclidean valid built point direction (neighborhood point) regular
  · intro differentiable point direction
    have outer : HasDerivative
        (fun step => foldExpectation euclidean built (euclidean.line point.val direction step))
        (neg zero) (foldSlope euclidean built point.val direction) := by
      rw [neg_zero]
      exact differentiable point direction
    have reflected := hasDerivative_comp outer (hasDerivative_neg (hasDerivative_identity zero))
    simp only [mul_neg, mul_one] at reflected
    have opposite := differentiable point (euclidean.negateDirection direction)
    simp only [HasDirectionalDerivative, euclidean.line_negateDirection] at opposite
    exact approaches_unique opposite reflected

/-- A right fold answers the two-sided directional request when its delivered
mean slopes are antisymmetric. Its own soundness has no regularity premise. -/
@[trust_claim] noncomputable def adevRightSound
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid) .right))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (foldJet euclidean valid built).derivative) :
    ADEV.Requests.Directional.DirectionalAnswer euclidean valid program :=
  ADEV.Requests.Directional.directionalAnswer euclidean valid built.interpretation
    (jet := foldJet euclidean valid built)
    ⟨foldExpectation euclidean built,
      fun point =>
        (built_line euclidean built point.val point.val
          (NearZeroOn.of_nearZero (neighborhood point point.val))).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            built_line_regular euclidean valid built point direction (neighborhood point) regular⟩⟩
    (estimator euclidean built.generated) (estimatorInterpretation euclidean built.generated)
    (fun point direction =>
      estimator_estimates euclidean built.generated point.val direction
        (built_line euclidean built point.val direction
          (NearZeroOn.of_nearZero (neighborhood point direction))).2.2)

/-- The fold's directional answer. A family built against the identity loss
answers the directional request wherever every line through a valid parameter
stays valid for a while. -/
@[trust_claim] noncomputable def adevSound
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (built : Plan.Built euclidean.parameter_context (.real .all) program
      (Rules.Loss.identity [ty] (validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val) :
    ADEV.Requests.Directional.DirectionalAnswer euclidean valid program :=
  ADEV.Requests.Directional.directionalAnswer euclidean valid built.interpretation
    (jet := foldJet euclidean valid built)
    ⟨foldExpectation euclidean built,
      fun point =>
        (built_line euclidean built point.val point.val (neighborhood point point.val)).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            (built_line euclidean built point.val direction (neighborhood point direction)).2.1⟩⟩
    (estimator euclidean built.generated) (estimatorInterpretation euclidean built.generated)
    (fun point direction =>
      estimator_estimates euclidean built.generated point.val direction
        (built_line euclidean built point.val direction (neighborhood point direction)).2.2)

/-- The directional plan: the fold's plan against the identity loss, then the
valid domain's neighborhoods. -/
@[trust_claim] noncomputable def adevPlan (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (ADEV.Requests.Directional.DirectionalAnswer euclidean valid program) :=
  (Plan.andThen
      (Plan.adevBuild program euclidean.parameter_context (.real .all)
        (Rules.Loss.identity [ty] (validDomain valid)))
      fun built =>
        Plan.assume
          (∀ point : { point // valid point },
            ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
          fun neighborhood => adevSound euclidean valid built neighborhood).map
    fun answer => answer.2

/-- The same fold at the right side, with delivered mean regularity exposed
at the answer boundary. Legacy request dispatch keeps its two-sided entry. -/
@[trust_claim] noncomputable def adevRightPlan
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (ADEV.Requests.Directional.DirectionalAnswer euclidean valid program) :=
  (Plan.andThen
      (Plan.adevBuild program euclidean.parameter_context (.real .all)
        (Rules.Loss.identity [ty] (validDomain valid) .right))
      fun built =>
        Plan.given
          fun (neighborhood : PLift (∀ point : { point // valid point },
            ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)) =>
              Plan.assume (TargetRegular euclidean valid (foldJet euclidean valid built).derivative)
                fun regular => adevRightSound euclidean valid built neighborhood.down regular).map
    fun answer => answer.2

/-! ### The answer over an encoded parameter

A program can take a typed parameter through a `ParameterEncoding`. The fold
builds it against the identity loss on every input, since the carrier states
validity. The estimator builds the carrier's dual from the encoded direction and
point through the encoding's line dual, and runs the generated program there.
The expectation is extended to every ambient point by zero off the valid ones.
A derivative along a line reads it only near a valid point, where it is the
fold's objective along the line dual's curve. -/

section Encoded

variable {carrier tangent : Ty} {euclidean : ADEV.Requests.Directional.Euclidean ty}
  {valid : ty.denote base → Prop}
  {encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent}

/-- The identity encoding's line dual: the zipped line value, related along the
line itself. -/
@[trust_claim] noncomputable def identityLineDual
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (side : Side := .two) :
    (ADEV.Requests.Parameters.identityEncoding euclidean valid).LineDual side where
  value := ch% point, direction ⊢ lineValue euclidean point direction
  pure := lined_pure euclidean
  related point direction _ :=
    ⟨euclidean.line point.val direction, NearZeroOn.of_forall fun _ _ => rfl, by
      rw [lineValue_eval euclidean _ _ _ (var_pure euclidean _) (var_pure euclidean _)]
      simp only [phrase_eval, Var.get]
      exact Dual.line_related euclidean point.val direction⟩

noncomputable instance (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) :
    (ADEV.Requests.Parameters.identityEncoding euclidean valid).HasLineDual side :=
  ⟨identityLineDual euclidean valid side⟩

/-- The renaming that reads a one-variable dual context beneath an encoded
direction and point. -/
def encodedRenaming (bound tangent carrier : Ty) : Renaming [bound] [bound, tangent, carrier] :=
  Renaming.lift (emptyRenaming [tangent, carrier])

/-- Reading the one-variable dual context keeps its head. -/
@[trust_claim] theorem encodedRenaming_eval {bound : Ty} (value : bound.denote base)
    (rest : Env base [tangent, carrier]) :
    Renaming.eval base (encodedRenaming bound tangent carrier) (value, rest) = (value, ()) :=
  Renaming.eval_lift base _ value rest

/-- The dual the line dual builds at an encoded direction over an encoded
point. -/
noncomputable def encodedDual (lineDual : encoding.LineDual side) (direction : tangent.denote base)
    (point : carrier.denote base) : (Dual.Core.dualTy carrier).denote base :=
  lineDual.value.eval base lineDual.pure (direction, point, ())

/-- The delivered estimator over an encoding: build the carrier's dual from the
encoded direction and point, run the generated program there, and return the
product of the result's jet and the weight's jet. -/
def estimatorAt (lineDual : encoding.LineDual side) {shape : Code.ReadoutShape}
    (generated : Code.Generated encoding.context (.real .all) shape) :
    [carrier, tangent] ⊢ Prob (ℝ × ℝ) :=
  ch% do
    let dualInput ← pure lineDual.value
    let output ← generated.program.rename (encodedRenaming (Dual.Core.dualTy carrier) tangent carrier)
    pure (readOutput shape output)

/-- The estimator's interpretation over an encoding. -/
theorem estimatorAtInterpretation (lineDual : encoding.LineDual side) {shape : Code.ReadoutShape}
    (generated : Code.Generated encoding.context (.real .all) shape) :
    FirstOrderInterpretation encoding.estimatorContext ADEV.Requests.Directional.pair_type
      (estimatorAt lineDual generated) :=
  let lined := FirstOrderContext.cons (Dual.Core.dual_firstOrder encoding.carrierType)
    encoding.estimatorContext
  FirstOrderInterpretation.bind (a := Dual.Core.dual_firstOrder encoding.carrierType)
    (FirstOrderInterpretation.ret (value := _) lineDual.pure)
    (FirstOrderInterpretation.bind (a := shape.output_firstOrder (FirstOrder.real .all))
      (generated.interpretation.rename (encodedRenaming (Dual.Core.dualTy carrier) tangent carrier)
        lined)
      (FirstOrderInterpretation.ret (value := _)
        (readHead_pure shape)))

/-- The estimator's law at an encoded direction over an encoded point is the
generated law at the line dual, read through the identity loss's two
readings. -/
@[trust_claim] theorem estimatorAt_estimates (lineDual : encoding.LineDual side)
    {shape : Code.ReadoutShape} (generated : Code.Generated encoding.context (.real .all) shape)
    (direction : tangent.denote base) (point : carrier.denote base)
    {value slope : selection.Carrier}
    (estimates : Estimates
      ((generated.interpretation).kernel (encodedDual lineDual direction point, ()))
      ((Rules.Loss.identity [carrier]).primalReading (encodedDual lineDual direction point, ())
        shape)
      ((Rules.Loss.identity [carrier]).tangentReading (encodedDual lineDual direction point, ())
        shape)
      value slope) :
    Estimates ((estimatorAtInterpretation lineDual generated).kernel (direction, point, ()))
      (fun pair => pair.1.val) (fun pair => pair.2.val) value slope := by
  erw [FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder encoding.carrierType)
    lineDual.pure,
    Rules.bind_return_apply (shape.output_firstOrder (FirstOrder.real .all)) _
      (readHead_pure shape)]
  refine (Estimates.map_iff _ _ _
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _))).mpr
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _ generated.interpretation, encodedRenaming_eval]
  refine estimates.congr (fun outcome => ?_) (fun outcome => ?_)
  · rw [readOutput_eval (context := Code.ReadoutShape.outputTy (.real .all) shape :: _) (identity := [carrier]) (outcome, _)
        (encodedDual lineDual direction point, ()) shape (Code.var_pure (Code.ReadoutShape.outputTy_total rfl shape) _) _]
    simp only [phrase_eval, Var.get, Dual.embedJet]
  · rw [readOutput_eval (context := Code.ReadoutShape.outputTy (.real .all) shape :: _) (identity := [carrier]) (outcome, _)
        (encodedDual lineDual direction point, ()) shape (Code.var_pure (Code.ReadoutShape.outputTy_total rfl shape) _) _]
    simp only [phrase_eval, Var.get, Dual.embedJet]
  case k =>
    exact FirstOrderInterpretation.bind (a := shape.output_firstOrder (FirstOrder.real .all))
      (generated.interpretation.rename (encodedRenaming (Dual.Core.dualTy carrier) tangent carrier)
        (FirstOrderContext.cons (Dual.Core.dual_firstOrder encoding.carrierType) encoding.estimatorContext))
      (FirstOrderInterpretation.ret (value := _)
        (readHead_pure shape))

variable {source : Code [carrier] grade (ty% ℝ)}

/-- The family's expectation at an ambient point: the signed integral at the
encoded point where the point is valid, and zero elsewhere. -/
@[trust_claim] noncomputable def encodedExpectation
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := side)))
    (point : ty.denote base) : selection.Carrier :=
  @dite _ (valid point) (Classical.propDecidable _)
    (fun inside =>
      Rules.signedIntegral ((built.interpretation).kernel (encoding.point ⟨point, inside⟩, ()))
        fun sample => sample.val)
    (fun _ => zero)

/-- The mean of the generated tangent readout at the line dual. -/
noncomputable def encodedSlope (lineDual : encoding.LineDual side)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := side)))
    (point : { point // valid point }) (direction : ty.denote base) : selection.Carrier :=
  Rules.signedIntegral
    ((built.generated.interpretation).kernel
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
    ((Rules.Loss.identity [carrier]).tangentReadout
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))

/-- The directional jet the fold delivers over an encoding. -/
noncomputable def encodedJet (lineDual : encoding.LineDual side)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := side))) :
    ADEV.Requests.Directional.DirectionalJet valid where
  value point := encodedExpectation encoding built point.val
  derivative point direction := encodedSlope lineDual built point direction

/-- Soundness along the line through a valid point, read through the line
dual's curve: the expectation is certified at the encoded point, it is
differentiable along the line with the fold's slope, and the generated law
estimates both. It needs the line to stay valid near the point. -/
@[trust_claim] theorem built_encoded_line (lineDual : encoding.LineDual side)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := side)))
    (point : { point // valid point }) (direction : ty.denote base)
    (inside : NearZeroOn side fun step => valid (euclidean.line point.val direction step)) :
    HasRealIntegral ((built.interpretation).kernel (encoding.point point, ()))
        (fun sample => sample.val) (encodedExpectation encoding built point.val) ∧
      HasDerivativeOn side
        (fun step => encodedExpectation encoding built (euclidean.line point.val direction step))
        zero (encodedSlope lineDual built point direction) ∧
      Estimates
        ((built.generated.interpretation).kernel
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        ((Rules.Loss.identity [carrier]).primalReadout
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        ((Rules.Loss.identity [carrier]).tangentReadout
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        (encodedExpectation encoding built point.val)
        (encodedSlope lineDual built point direction) := by
  obtain ⟨curve, agreeCurve, related⟩ := lineDual.related point direction inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    built.sound (fun step => (curve step, ()))
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ())
      ⟨related, trivial⟩ (NearZeroOn.of_forall fun _ => trivial)
  have measurable : MeasurableMap (FirstOrder.real .all).space borel fun sample => sample.val :=
    (Rules.Loss.identity [carrier]).value_measurable (encoding.point point, ())
  have agree : NearZeroOn side fun step =>
    encodedExpectation encoding built (euclidean.line point.val direction step) = objective step :=
    ((inside.and agreeCurve).and near).mono fun step holds => by
      obtain ⟨⟨valid, agrees⟩, integral⟩ := holds
      rw [encodedExpectation, @dite_eq_left _ (Classical.propDecidable _) valid, ← agrees valid]
      exact Rules.signedIntegral_eq measurable integral
  have atZero : curve zero = encoding.point point :=
    (agreeCurve.at_zero ((euclidean.line_zero point.val direction).symm ▸ point.property)).trans
      (congrArg encoding.point (Subtype.ext (euclidean.line_zero point.val direction)))
  have valueEqual : encodedExpectation encoding built point.val = objective zero := by
    have value := agree.at_zero
    rwa [euclidean.line_zero] at value
  have slopeEqual : encodedSlope lineDual built point direction = slope := Rules.signedIntegral_eq
    ((Rules.Loss.identity [carrier]).tangentReadout_measurable _) estimates.tangentMean
  refine ⟨?_, ?_, ?_⟩
  · rw [valueEqual, ← atZero]
    exact near.at_zero
  · rw [slopeEqual]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)
  · rw [valueEqual, slopeEqual]
    exact estimates

/-- The same delivered mean condition joins right encoded lines, including
the zero direction and the expectation's extension off the valid domain. -/
@[trust_claim] theorem built_encoded_line_regular (lineDual : encoding.LineDual .right)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := .right)))
    (point : { point // valid point }) (direction : ty.denote base)
    (neighborhood : ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid
      point.val)
    (regular : TargetRegular euclidean valid (encodedJet lineDual built).derivative) :
    HasDirectionalDerivative (encodedExpectation encoding built)
      (euclidean.line point.val direction) (encodedSlope lineDual built point direction) := by
  have right :=
    (built_encoded_line lineDual built point direction
      (NearZeroOn.of_nearZero (neighborhood direction))).2.1
  have opposite :=
    (built_encoded_line lineDual built point (euclidean.negateDirection direction)
      (NearZeroOn.of_nearZero (neighborhood (euclidean.negateDirection direction)))).2.1
  have slopeEqual := regular point direction
  change encodedSlope lineDual built point (euclidean.negateDirection direction) =
    neg (encodedSlope lineDual built point direction) at slopeEqual
  rw [slopeEqual] at opposite
  apply hasDerivative_of_opposite_right right
  simpa only [euclidean.line_negateDirection] using opposite

/-- A right fold's encoded directional answer exposes regularity only on the
certified delivered mean; it adds no sample derivative or linearity premise. -/
@[trust_claim] noncomputable def adevRightSoundAt
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    (lineDual : encoding.LineDual .right)
    (built : Plan.Built encoding.context (.real .all) source
      (Rules.Loss.identity [carrier] (side := .right)))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (encodedJet lineDual built).derivative) :
    ADEV.Requests.Parameters.DirectionalAnswerAt encoding source :=
  ADEV.Requests.Parameters.directionalAnswerAt encoding built.interpretation
    (jet := encodedJet lineDual built)
    ⟨encodedExpectation encoding built,
      fun point =>
        (built_encoded_line lineDual built point point.val
          (NearZeroOn.of_nearZero (neighborhood point point.val))).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            built_encoded_line_regular lineDual built point direction (neighborhood point) regular⟩⟩
    (estimatorAt lineDual built.generated) (estimatorAtInterpretation lineDual built.generated)
    (fun point direction =>
      estimatorAt_estimates lineDual built.generated _ _
        (built_encoded_line lineDual built point direction
          (NearZeroOn.of_nearZero (neighborhood point direction))).2.2)

/-- The fold's directional answer over an encoded parameter. A family built
against the identity loss answers the request through the encoding's line dual
wherever every line through a valid point stays valid for a while. -/
@[trust_claim] noncomputable def adevSoundAt
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    (lineDual : encoding.LineDual)
    (built : Plan.Built encoding.context (.real .all) source (Rules.Loss.identity [carrier]))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val) :
    ADEV.Requests.Parameters.DirectionalAnswerAt encoding source :=
  ADEV.Requests.Parameters.directionalAnswerAt encoding built.interpretation
    (jet := encodedJet lineDual built)
    ⟨encodedExpectation encoding built,
      fun point =>
        (built_encoded_line lineDual built point point.val (neighborhood point point.val)).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            (built_encoded_line lineDual built point direction (neighborhood point direction)).2.1⟩⟩
    (estimatorAt lineDual built.generated) (estimatorAtInterpretation lineDual built.generated)
    (fun point direction =>
      estimatorAt_estimates lineDual built.generated _ _
        (built_encoded_line lineDual built point direction (neighborhood point direction)).2.2)

/-- The directional plan over an encoded parameter: the fold's plan against
the identity loss, then the valid domain's neighborhoods. Instance search
supplies the line dual. -/
@[trust_claim] noncomputable def adevPlanAt
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    [lineDual : encoding.HasLineDual] (program : Code [carrier] grade (ty% ℝ)) :
    Refinement.{1, 1} (ADEV.Requests.Parameters.DirectionalAnswerAt encoding program) :=
  (Plan.andThen
      (Plan.adevBuild program encoding.context (.real .all) (Rules.Loss.identity [carrier]))
      fun built =>
        Plan.assume
          (∀ point : { point // valid point },
            ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
          fun neighborhood => adevSoundAt encoding lineDual.lineDual built neighborhood).map
    fun answer => answer.2

/-- The same encoded fold at the right side, then validity neighborhoods
and the shared delivered mean-slope condition. -/
@[trust_claim] noncomputable def adevRightPlanAt
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    [lineDual : encoding.HasLineDual .right] (program : Code [carrier] grade (ty% ℝ)) :
    Refinement.{1, 1} (ADEV.Requests.Parameters.DirectionalAnswerAt encoding program) :=
  (Plan.andThen
      (Plan.adevBuild program encoding.context (.real .all)
        (Rules.Loss.identity [carrier] (side := .right)))
      fun built =>
        Plan.given
          fun (neighborhood : PLift (∀ point : { point // valid point },
            ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)) =>
              Plan.assume
                (TargetRegular euclidean valid (encodedJet lineDual.lineDual built).derivative)
                fun regular =>
                  adevRightSoundAt encoding lineDual.lineDual built neighborhood.down regular).map
    fun answer => answer.2

end Encoded

attribute [qualified_plan lineDual] adevPlanAt
attribute [qualified_plan] adevPlan

section LawEntry

/-- Build a directional answer directly from a law-level `BuiltAt` against the
lifted identity loss. -/
@[trust_claim] noncomputable def adevSoundLaw (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Plan.BuiltAt program
      (Rules.LossAt.ofLoss (env := euclidean.parameter_context)
        (Rules.Loss.identity [ty] (validDomain valid))))
    (neighborhood : ∀ point : { point // valid point },
      ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val) :
    ADEV.Requests.Directional.DirectionalAnswer euclidean valid program :=
  adevSound euclidean valid built.toBuilt neighborhood

/-- Law-level directional plan refining directly through `BuiltAt`. -/
@[trust_claim] noncomputable def adevPlanLaw (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (ADEV.Requests.Directional.DirectionalAnswer euclidean valid program) :=
  (Plan.andThen
      (Refinement.identity
        (Plan.BuiltAt program
          (Rules.LossAt.ofLoss (env := euclidean.parameter_context)
            (Rules.Loss.identity [ty] (validDomain valid)))))
      fun built =>
        Plan.assume
          (∀ point : { point // valid point },
            ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
          fun neighborhood => adevSoundLaw euclidean valid built neighborhood).map
    fun answer => answer.2

end LawEntry

end RePPL.Inference.ADEV.Sound

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
