import RePPL.Ag.Continuous.ADEV.Plan
import RePPL.Ag.Continuous.Differentiation
import RePPL.Ag.Continuous.Parameters
import RePPL.Ch.TypeNotation
import Trust.Claim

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

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics
open Problib.Inference.Derivative.Continuous (Estimates)

/-! ### Zipping a line into a dual -/

/-- A variable of a Euclidean type is pure. -/
theorem var_pure {context : Ctx} {ty : Ty} (euclidean : Euclidean ty) (boundVar : Var context ty) :
    Pure (Phrase.var boundVar) :=
  euclidean.firstOrder.total

/-- The first projection of a pure pair of Euclidean coordinates is pure. -/
theorem first_pure {context : Ctx} {left right : Ty} (leftSpace : Euclidean left)
    (rightSpace : Euclidean right) {pair : context ⊢ left × right} (pure : Pure pair) :
    Pure (Phrase.projectFirst pair) := by
  show (left.total && (right.total && pair.admitted)) = true
  rw [leftSpace.firstOrder.total, rightSpace.firstOrder.total, pure]
  rfl

/-- The second projection of a pure pair of Euclidean coordinates is pure. -/
theorem second_pure {context : Ctx} {left right : Ty} (leftSpace : Euclidean left)
    (rightSpace : Euclidean right) {pair : context ⊢ left × right} (pure : Pure pair) :
    Pure (Phrase.projectSecond pair) := by
  show (left.total && (right.total && pair.admitted)) = true
  rw [leftSpace.firstOrder.total, rightSpace.firstOrder.total, pure]
  rfl

/-- A point and a direction as one dual value: each real coordinate of the
point paired with the direction's coordinate as its tangent. -/
def lineValue {context : Ctx} : {ty : Ty} → Euclidean ty → (context ⊢ ty) → (context ⊢ ty) →
    (context ⊢ dualTy ty)
  | _, .real, point, direction => .pair point direction
  | _, .product left right, point, direction =>
      .pair (lineValue left (.projectFirst point) (.projectFirst direction))
        (lineValue right (.projectSecond point) (.projectSecond direction))

/-- The zipped value denotes the line's jet. -/
@[trust_claim] theorem lineValue_eval {context : Ctx} : {ty : Ty} → (euclidean : Euclidean ty) →
    (point direction : context ⊢ ty) → (pure : Pure (lineValue euclidean point direction)) →
    (pointPure : Pure point) → (directionPure : Pure direction) → (input : Env base context) →
    (lineValue euclidean point direction).eval base pure input =
      lineJet euclidean (point.eval base pointPure input) (direction.eval base directionPure input)
  | _, .real, _, _, _, _, _, _ => rfl
  | _, .product left right, point, direction, pure, pointPure, directionPure, input => by
      show ((lineValue left _ _).eval base (Pure.left pure) input,
          (lineValue right _ _).eval base (Pure.right pure) input) = _
      rw [lineValue_eval left _ _ (Pure.left pure) (first_pure left right pointPure)
          (first_pure left right directionPure) input,
        lineValue_eval right _ _ (Pure.right pure) (second_pure left right pointPure)
          (second_pure left right directionPure) input]
      rfl

/-- The zipped value is measurable when the point and direction are. -/
noncomputable def lineEvidence {context : Ctx} (environment : FirstOrderContext context) :
    {ty : Ty} → (euclidean : Euclidean ty) → {point direction : context ⊢ ty} →
    ValueEvidence environment euclidean.firstOrder point →
    ValueEvidence environment euclidean.firstOrder direction →
    ValueEvidence environment (dual_firstOrder euclidean.firstOrder)
      (lineValue euclidean point direction)
  | _, .real, _, _, pointEvidence, directionEvidence =>
      ⟨_, ValueMeasurable.pair pointEvidence.measurable directionEvidence.measurable⟩
  | _, .product left right, _, _, pointEvidence, directionEvidence =>
      ⟨_, ValueMeasurable.pair
        (lineEvidence environment left
          ⟨_, ValueMeasurable.fst (leftType := left.firstOrder) (rightType := right.firstOrder)
            pointEvidence.measurable⟩
          ⟨_, ValueMeasurable.fst (leftType := left.firstOrder) (rightType := right.firstOrder)
            directionEvidence.measurable⟩).measurable
        (lineEvidence environment right
          ⟨_, ValueMeasurable.snd (leftType := left.firstOrder) (rightType := right.firstOrder)
            pointEvidence.measurable⟩
          ⟨_, ValueMeasurable.snd (leftType := left.firstOrder) (rightType := right.firstOrder)
            directionEvidence.measurable⟩).measurable⟩

/-! ### The estimator -/

variable {ty : Ty}

/-- The empty context renames into every context. -/
def emptyRenaming (target : Ctx) : Renaming [] target :=
  fun boundVar => nomatch boundVar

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
def readEntry {context : Ctx} (entry : context ⊢ entryTy .real) : context ⊢ Jet :=
  binary Body.mul (.projectFirst entry) (.projectSecond entry)

/-- The sum of a row's entry readouts. -/
def readEntries {context : Ctx} :
    (count : Nat) → (context ⊢ entriesTy (entryTy .real) count) → (context ⊢ Jet)
  | 0, _ => .pair (.real 0) (.real 0)
  | count + 1, entries =>
      binary Body.add (readEntry (.projectFirst entries)) (readEntries count (.projectSecond entries))

/-- What a shape delivers, read as one jet: the identity loss's two readings. -/
def readOutput {context : Ctx} :
    (shape : ReadoutShape) → (context ⊢ shape.outputTy .real) → (context ⊢ Jet)
  | .point, output => readEntry output
  | .terms count, output => readEntries count output

noncomputable def readEntryEvidence {context : Ctx} {environment : FirstOrderContext context}
    {entry : context ⊢ entryTy .real}
    (entryEvidence : ValueEvidence environment (entry_firstOrder FirstOrder.real) entry) :
    ValueEvidence environment jetFirstOrder (readEntry entry) :=
  binaryEvidence (Body.mulEvidence environment)
    ⟨_, ValueMeasurable.fst (leftType := jetFirstOrder) (rightType := jetFirstOrder)
      entryEvidence.measurable⟩
    ⟨_, ValueMeasurable.snd (leftType := jetFirstOrder) (rightType := jetFirstOrder)
      entryEvidence.measurable⟩

noncomputable def readEntriesEvidence {context : Ctx} {environment : FirstOrderContext context} :
    (count : Nat) → {entries : context ⊢ entriesTy (entryTy .real) count} →
    ValueEvidence environment (entries_firstOrder (entry_firstOrder FirstOrder.real) count)
      entries →
    ValueEvidence environment jetFirstOrder (readEntries count entries)
  | 0, _, _ =>
      ⟨_, ValueMeasurable.pair (ValueMeasurable.real environment 0)
        (ValueMeasurable.real environment 0)⟩
  | count + 1, _, entriesEvidence =>
      binaryEvidence (Body.addEvidence environment)
        (readEntryEvidence ⟨_, ValueMeasurable.fst (leftType := entry_firstOrder FirstOrder.real)
          (rightType := entries_firstOrder (entry_firstOrder FirstOrder.real) count)
          entriesEvidence.measurable⟩)
        (readEntriesEvidence count ⟨_, ValueMeasurable.snd
          (leftType := entry_firstOrder FirstOrder.real)
          (rightType := entries_firstOrder (entry_firstOrder FirstOrder.real) count)
          entriesEvidence.measurable⟩)

noncomputable def readOutputEvidence {context : Ctx} {environment : FirstOrderContext context} :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy .real} →
    ValueEvidence environment (shape.output_firstOrder FirstOrder.real) output →
    ValueEvidence environment jetFirstOrder (readOutput shape output)
  | .point, _, outputEvidence => readEntryEvidence outputEvidence
  | .terms count, _, outputEvidence => readEntriesEvidence count outputEvidence

/-- A row's read jet is the identity loss's two readings of the row. -/
theorem readEntries_eval {context identity : Ctx} {environment : FirstOrderContext context}
    (input : Env base context) (dualInput : Env base (dualCtx identity)) :
    (count : Nat) → {entries : context ⊢ entriesTy (entryTy .real) count} →
    (entriesEvidence : ValueEvidence environment
      (entries_firstOrder (entry_firstOrder FirstOrder.real) count) entries) →
    (pure : Pure (readEntries count entries)) →
    (readEntries count entries).eval base pure input =
      ((Loss.identity identity).entriesPrimal dualInput count
          (entries.eval base entriesEvidence.pure input),
        (Loss.identity identity).entriesTangent dualInput count
          (entries.eval base entriesEvidence.pure input))
  | 0, _, _, _ => by
      have nothing : base.realLiteral 0 = zero := ofRat_zero
      show (base.realLiteral 0, base.realLiteral 0) = (zero, zero)
      rw [nothing]
  | count + 1, _, entriesEvidence, _ =>
      congrArg (fun rest : selection.Carrier × selection.Carrier =>
          (add ((Loss.identity identity).primalReadout dualInput
              (_ : (entryTy .real).denote base)) rest.1,
            add ((Loss.identity identity).tangentReadout dualInput
              (_ : (entryTy .real).denote base)) rest.2))
        (readEntries_eval input dualInput count ⟨_, ValueMeasurable.snd
          (leftType := entry_firstOrder FirstOrder.real)
          (rightType := entries_firstOrder (entry_firstOrder FirstOrder.real) count)
          entriesEvidence.measurable⟩ _)

/-- What a shape delivers reads as the identity loss's two readings of it. -/
theorem readOutput_eval {context identity : Ctx} {environment : FirstOrderContext context}
    (input : Env base context) (dualInput : Env base (dualCtx identity)) :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy .real} →
    (outputEvidence : ValueEvidence environment (shape.output_firstOrder FirstOrder.real) output) →
    (pure : Pure (readOutput shape output)) →
    (readOutput shape output).eval base pure input =
      ((Loss.identity identity).primalReading dualInput shape
          (output.eval base outputEvidence.pure input),
        (Loss.identity identity).tangentReading dualInput shape
          (output.eval base outputEvidence.pure input))
  | .point, _, _, _ => rfl
  | .terms count, _, outputEvidence, pure =>
      readEntries_eval input dualInput count outputEvidence pure

/-- The delivered estimator: zip the parameter and the direction into the
parameter's dual, run the generated program there, and read what it delivers:
the sum, over its entries, of the product of an entry's jet and its weight's
jet. -/
def estimator (euclidean : Euclidean ty) {shape : ReadoutShape}
    (generated : Generated euclidean.parameter_context .real shape) :
    [ty, ty] ⊢ Prob (ℝ × ℝ) :=
  .bind (.ret (lineValue euclidean (.var (.tail .head)) (.var .head)))
    (.bind (generated.program.rename (lineRenaming (dualTy ty) ty))
      (.ret (readOutput shape (.var .head))))

/-- The estimator's interpretation. -/
noncomputable def estimatorInterpretation (euclidean : Euclidean ty) {shape : ReadoutShape}
    (generated : Generated euclidean.parameter_context .real shape) :
    Interpretation euclidean.estimator_context pair_type (estimator euclidean generated) :=
  let lined := FirstOrderContext.cons (dual_firstOrder euclidean.firstOrder)
    euclidean.estimator_context
  let returned := FirstOrderContext.cons (shape.output_firstOrder FirstOrder.real) lined
  Interpretation.bind
    (Interpretation.ret _ (lineEvidence euclidean.estimator_context euclidean
      ⟨_, ValueMeasurable.var euclidean.estimator_context (.tail .head)⟩
      ⟨_, ValueMeasurable.var euclidean.estimator_context .head⟩).measurable)
    (Interpretation.bind (generated.interpretation.rename lined (lineRenaming (dualTy ty) ty))
      (Interpretation.ret _ (readOutputEvidence shape
        ⟨_, ValueMeasurable.var returned .head⟩).measurable))

/-- The estimator's law at a direction over a parameter is the generated law at
the line's jet, read through the identity loss's two readings. -/
@[trust_claim] theorem estimator_estimates (euclidean : Euclidean ty) {shape : ReadoutShape}
    (generated : Generated euclidean.parameter_context .real shape)
    (point direction : ty.denote base) {value slope : selection.Carrier}
    (estimates : Estimates (⟦generated.interpretation⟧ (lineJet euclidean point direction, ()))
      ((Loss.identity [ty]).primalReading (lineJet euclidean point direction, ()) shape)
      ((Loss.identity [ty]).tangentReading (lineJet euclidean point direction, ()) shape)
      value slope) :
    Estimates (⟦estimatorInterpretation euclidean generated⟧ (direction, point, ()))
      (fun pair => pair.1) (fun pair => pair.2) value slope := by
  simp only [Interpretation.kernel, estimatorInterpretation, Interpretation.bind,
    Interpretation.ret]
  rw [Meaning.ret_bind_apply, bind_return_apply]
  refine (Estimates.map_iff _ _ _ (Space.first_measurable _ _)
    (Space.second_measurable _ _)).mpr ?_
  rw [Interpretation.rename_apply, lineRenaming_eval,
    lineValue_eval euclidean (.var (.tail .head)) (.var .head) _ (var_pure euclidean _)
      (var_pure euclidean _)]
  let returned := FirstOrderContext.cons (shape.output_firstOrder FirstOrder.real)
    (FirstOrderContext.cons (dual_firstOrder euclidean.firstOrder) euclidean.estimator_context)
  refine estimates.congr (fun outcome => ?_) (fun outcome => ?_)
  · exact (congrArg Prod.fst (readOutput_eval (environment := returned) (identity := [ty]) (outcome, _)
      (lineJet euclidean point direction, ()) shape ⟨_, ValueMeasurable.var returned .head⟩
      _)).symm
  · exact (congrArg Prod.snd (readOutput_eval (environment := returned) (identity := [ty]) (outcome, _)
      (lineJet euclidean point direction, ()) shape ⟨_, ValueMeasurable.var returned .head⟩
      _)).symm

/-! ### The answer -/

variable {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- The environments of a valid parameter, the domain the answer asks the fold
about. -/
@[trust_claim] def validDomain (valid : ty.denote base → Prop) : Env base [ty] → Prop :=
  fun input => valid input.1

variable {side : Side}

/-- The family's expectation, extended to every parameter as a signed integral. -/
noncomputable def foldExpectation (euclidean : Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) side))
    (point : ty.denote base) : selection.Carrier :=
  signedIntegral (⟦built.interpretation⟧ (point, ())) fun sample => sample

/-- The mean of the generated tangent readout at the line's jet. -/
noncomputable def foldSlope (euclidean : Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) side))
    (point direction : ty.denote base) : selection.Carrier :=
  signedIntegral (⟦built.generated.interpretation⟧ (lineJet euclidean point direction, ()))
    ((Loss.identity [ty]).tangentReadout (lineJet euclidean point direction, ()))

/-- The directional jet the fold delivers. -/
noncomputable def foldJet (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) side)) :
    DirectionalJet valid where
  value point := foldExpectation euclidean built point.val
  derivative point direction := foldSlope euclidean built point.val direction

/-- Soundness along the line through a parameter: the family's expectation is
certified there, it is differentiable along the line with the fold's slope, and
the generated law estimates both. It needs the line to stay valid near the
parameter. -/
@[trust_claim] theorem built_line (euclidean : Euclidean ty)
    {valid : ty.denote base → Prop}
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) side))
    (point direction : ty.denote base)
    (inside : NearZeroOn side fun step => valid (euclidean.line point direction step)) :
    HasRealIntegral (⟦built.interpretation⟧ (point, ())) (fun sample => sample)
        (foldExpectation euclidean built point) ∧
      HasDerivativeOn side (fun step => foldExpectation euclidean built
        (euclidean.line point direction step)) zero (foldSlope euclidean built point direction) ∧
      Estimates (⟦built.generated.interpretation⟧ (lineJet euclidean point direction, ()))
        ((Loss.identity [ty]).primalReadout (lineJet euclidean point direction, ()))
        ((Loss.identity [ty]).tangentReadout (lineJet euclidean point direction, ()))
        (foldExpectation euclidean built point) (foldSlope euclidean built point direction) := by
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    built.sound (fun step => (euclidean.line point direction step, ()))
      (lineJet euclidean point direction, ()) ⟨line_related euclidean point direction, trivial⟩
      inside
  have measurable : MeasurableMap FirstOrder.real.space borel fun sample : selection.Carrier =>
      sample :=
    (Loss.identity [ty]).value_measurable (point, ())
  have atZero : HasRealIntegral (⟦built.interpretation⟧ (euclidean.line point direction zero, ()))
      (fun sample => sample) (objective zero) :=
    near.at_zero
  rw [euclidean.line_zero] at atZero
  have valueEqual : foldExpectation euclidean built point = objective zero :=
    signedIntegral_eq measurable atZero
  have slopeEqual : foldSlope euclidean built point direction = slope :=
    signedIntegral_eq ((Loss.identity [ty]).tangentReadout_measurable _) estimates.tangentMean
  have agree : AgreeNear side (fun step => foldExpectation euclidean built
      (euclidean.line point direction step)) objective :=
    let ⟨radius, positive, holds⟩ := near
    ⟨radius, positive, fun step small => signedIntegral_eq measurable (holds step small)⟩
  refine ⟨valueEqual ▸ atZero, ?_, ?_⟩
  · rw [slopeEqual]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)
  · rw [valueEqual, slopeEqual]
    exact estimates

/-- The delivered mean slope reverses sign on the opposite parameter line.
Given sound right derivatives on both lines, this is equivalent to two-sided
along-line differentiability with that slope. It asserts neither additivity
across directions nor samplewise linearity. -/
@[trust_claim] def TargetRegular (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (slope : { point // valid point } → ty.denote base → selection.Carrier) : Prop :=
  ∀ point direction,
    slope point (euclidean.negateDirection direction) = neg (slope point direction)

/-- Compatible delivered right mean slopes join on a complete parameter line.
The proof uses both valid neighborhoods and never divides by a direction. -/
@[trust_claim] theorem built_line_regular (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) .right))
    (point : { point // valid point }) (direction : ty.denote base)
    (neighborhood : DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (foldJet euclidean valid built).derivative) :
    HasDirectionalDerivative (foldExpectation euclidean built)
      (euclidean.line point.val direction) (foldSlope euclidean built point.val direction) := by
  have right := (built_line euclidean built point.val direction
    (NearZeroOn.of_nearZero (neighborhood direction))).2.1
  have opposite := (built_line euclidean built point.val (euclidean.negateDirection direction)
    (NearZeroOn.of_nearZero (neighborhood (euclidean.negateDirection direction)))).2.1
  have slopeEqual := regular point direction
  change foldSlope euclidean built point.val (euclidean.negateDirection direction) =
    neg (foldSlope euclidean built point.val direction) at slopeEqual
  rw [slopeEqual] at opposite
  apply hasDerivative_of_opposite_right right
  simpa only [euclidean.line_negateDirection] using opposite

/-- Given the fold's two certified right mean slopes, their antisymmetry is
exactly two-sided along-line differentiability with the delivered slope. -/
@[trust_claim] theorem targetRegular_iff (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) .right))
    (neighborhood : ∀ point : { point // valid point },
      DirectionalNeighborhood euclidean valid point.val) :
    TargetRegular euclidean valid (foldJet euclidean valid built).derivative ↔
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        HasDirectionalDerivative (foldExpectation euclidean built)
          (euclidean.line point.val direction) (foldSlope euclidean built point.val direction) := by
  constructor
  · intro regular point direction
    exact built_line_regular euclidean valid built point direction (neighborhood point) regular
  · intro differentiable point direction
    have outer : HasDerivative (fun step => foldExpectation euclidean built
        (euclidean.line point.val direction step)) (neg zero)
        (foldSlope euclidean built point.val direction) := by
      rw [neg_zero]
      exact differentiable point direction
    have reflected := hasDerivative_comp outer (hasDerivative_neg (hasDerivative_identity zero))
    simp only [mul_neg, mul_one] at reflected
    have opposite := differentiable point (euclidean.negateDirection direction)
    simp only [HasDirectionalDerivative, euclidean.line_negateDirection] at opposite
    exact approaches_unique opposite reflected

/-- A right fold answers the two-sided directional request when its delivered
mean slopes are antisymmetric. Its own soundness has no regularity premise. -/
@[trust_claim] noncomputable def adevRightSound (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid) .right))
    (neighborhood : ∀ point : { point // valid point },
      DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (foldJet euclidean valid built).derivative) :
    DirectionalAnswer euclidean valid program :=
  directionalAnswer euclidean valid built.interpretation (jet := foldJet euclidean valid built)
    ⟨foldExpectation euclidean built,
      fun point => (built_line euclidean built point.val point.val
        (NearZeroOn.of_nearZero (neighborhood point point.val))).1,
      fun point => ⟨rfl, neighborhood point,
        fun direction => built_line_regular euclidean valid built point direction
          (neighborhood point) regular⟩⟩
    (estimator euclidean built.generated) (estimatorInterpretation euclidean built.generated)
      (fun point direction =>
        estimator_estimates euclidean built.generated point.val direction
          (built_line euclidean built point.val direction
            (NearZeroOn.of_nearZero (neighborhood point direction))).2.2)

/-- The fold's directional answer. A family built against the identity loss
answers the directional request wherever every line through a valid parameter
stays valid for a while. -/
@[trust_claim] noncomputable def adevSound (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (built : Built euclidean.parameter_context .real program
      (Loss.identity [ty] (validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      DirectionalNeighborhood euclidean valid point.val) :
    DirectionalAnswer euclidean valid program :=
  directionalAnswer euclidean valid built.interpretation (jet := foldJet euclidean valid built)
    ⟨foldExpectation euclidean built,
      fun point => (built_line euclidean built point.val point.val (neighborhood point point.val)).1,
      fun point => ⟨rfl, neighborhood point,
        fun direction => (built_line euclidean built point.val direction (neighborhood point direction)).2.1⟩⟩
    (estimator euclidean built.generated) (estimatorInterpretation euclidean built.generated)
      (fun point direction =>
        estimator_estimates euclidean built.generated point.val direction
          (built_line euclidean built point.val direction
            (neighborhood point direction)).2.2)

/-- The directional plan: the fold's plan against the identity loss, then the
valid domain's neighborhoods. -/
@[trust_claim] noncomputable def adevPlan (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (DirectionalAnswer euclidean valid program) :=
  (andThen (adevBuild program euclidean.parameter_context .real
      (Loss.identity [ty] (validDomain valid)))
    fun built =>
      assume (∀ point : { point // valid point },
          DirectionalNeighborhood euclidean valid point.val)
        fun neighborhood => adevSound euclidean valid built neighborhood).map
    fun answer => answer.2

/-- The same fold at the right side, with delivered mean regularity exposed
at the answer boundary. Legacy request dispatch keeps its two-sided entry. -/
@[trust_claim] noncomputable def adevRightPlan (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (DirectionalAnswer euclidean valid program) :=
  (andThen (adevBuild program euclidean.parameter_context .real
      (Loss.identity [ty] (validDomain valid) .right))
    fun built =>
      given fun (neighborhood : PLift (∀ point : { point // valid point },
          DirectionalNeighborhood euclidean valid point.val)) =>
        assume (TargetRegular euclidean valid (foldJet euclidean valid built).derivative)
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

variable {carrier tangent : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
  {encoding : ParameterEncoding euclidean valid carrier tangent}

/-- The identity encoding's line dual: the zipped line value, related along the
line itself. -/
@[trust_claim] noncomputable def identityLineDual (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (side : Side := .two) : (identityEncoding euclidean valid).LineDual side where
  value := lineValue euclidean (.var (.tail .head)) (.var .head)
  evidence := lineEvidence euclidean.estimator_context euclidean
    ⟨_, ValueMeasurable.var euclidean.estimator_context (.tail .head)⟩
    ⟨_, ValueMeasurable.var euclidean.estimator_context .head⟩
  related point direction _ :=
    ⟨euclidean.line point.val direction, NearZeroOn.of_forall fun _ _ => rfl, by
      rw [lineValue_eval euclidean _ _ _ (var_pure euclidean _) (var_pure euclidean _)]
      exact line_related euclidean point.val direction⟩

noncomputable instance (euclidean : Euclidean ty) (valid : ty.denote base → Prop) :
    (identityEncoding euclidean valid).HasLineDual side :=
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
    (point : carrier.denote base) : (dualTy carrier).denote base :=
  lineDual.value.eval base lineDual.evidence.pure (direction, point, ())

/-- The delivered estimator over an encoding: build the carrier's dual from the
encoded direction and point, run the generated program there, and return the
product of the result's jet and the weight's jet. -/
def estimatorAt (lineDual : encoding.LineDual side) {shape : ReadoutShape}
    (generated : Generated encoding.context .real shape) : [carrier, tangent] ⊢ Prob (ℝ × ℝ) :=
  .bind (.ret lineDual.value)
    (.bind (generated.program.rename (encodedRenaming (dualTy carrier) tangent carrier))
      (.ret (readOutput shape (.var .head))))

/-- The estimator's interpretation over an encoding. -/
noncomputable def estimatorAtInterpretation (lineDual : encoding.LineDual side)
    {shape : ReadoutShape} (generated : Generated encoding.context .real shape) :
    Interpretation encoding.estimatorContext pair_type (estimatorAt lineDual generated) :=
  let lined := FirstOrderContext.cons (dual_firstOrder encoding.carrierType)
    encoding.estimatorContext
  let returned := FirstOrderContext.cons (shape.output_firstOrder FirstOrder.real) lined
  Interpretation.bind (Interpretation.ret _ lineDual.evidence.measurable)
    (Interpretation.bind
      (generated.interpretation.rename lined (encodedRenaming (dualTy carrier) tangent carrier))
      (Interpretation.ret _ (readOutputEvidence shape
        ⟨_, ValueMeasurable.var returned .head⟩).measurable))

/-- The estimator's law at an encoded direction over an encoded point is the
generated law at the line dual, read through the identity loss's two
readings. -/
@[trust_claim] theorem estimatorAt_estimates (lineDual : encoding.LineDual side)
    {shape : ReadoutShape} (generated : Generated encoding.context .real shape)
    (direction : tangent.denote base) (point : carrier.denote base)
    {value slope : selection.Carrier}
    (estimates : Estimates (⟦generated.interpretation⟧ (encodedDual lineDual direction point, ()))
      ((Loss.identity [carrier]).primalReading (encodedDual lineDual direction point, ()) shape)
      ((Loss.identity [carrier]).tangentReading (encodedDual lineDual direction point, ()) shape)
      value slope) :
    Estimates (⟦estimatorAtInterpretation lineDual generated⟧ (direction, point, ()))
      (fun pair => pair.1) (fun pair => pair.2) value slope := by
  simp only [Interpretation.kernel, estimatorAtInterpretation, Interpretation.bind,
    Interpretation.ret]
  rw [Meaning.ret_bind_apply, bind_return_apply]
  refine (Estimates.map_iff _ _ _ (Space.first_measurable _ _)
    (Space.second_measurable _ _)).mpr ?_
  rw [Interpretation.rename_apply, encodedRenaming_eval]
  let returned := FirstOrderContext.cons (shape.output_firstOrder FirstOrder.real)
    (FirstOrderContext.cons (dual_firstOrder encoding.carrierType) encoding.estimatorContext)
  refine estimates.congr (fun outcome => ?_) (fun outcome => ?_)
  · exact (congrArg Prod.fst (readOutput_eval (environment := returned) (identity := [carrier]) (outcome, _)
      (encodedDual lineDual direction point, ()) shape ⟨_, ValueMeasurable.var returned .head⟩
      _)).symm
  · exact (congrArg Prod.snd (readOutput_eval (environment := returned) (identity := [carrier]) (outcome, _)
      (encodedDual lineDual direction point, ()) shape ⟨_, ValueMeasurable.var returned .head⟩
      _)).symm

variable {source : Code [carrier] grade (ty% ℝ)}

/-- The family's expectation at an ambient point: the signed integral at the
encoded point where the point is valid, and zero elsewhere. -/
@[trust_claim] noncomputable def encodedExpectation (encoding : ParameterEncoding euclidean valid carrier tangent)
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := side)))
    (point : ty.denote base) : selection.Carrier :=
  @dite _ (valid point) (Classical.propDecidable _)
    (fun inside =>
      signedIntegral (⟦built.interpretation⟧ (encoding.point ⟨point, inside⟩, ()))
        fun sample => sample)
    (fun _ => zero)

/-- The mean of the generated tangent readout at the line dual. -/
noncomputable def encodedSlope (lineDual : encoding.LineDual side)
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := side)))
    (point : { point // valid point }) (direction : ty.denote base) : selection.Carrier :=
  signedIntegral
    (⟦built.generated.interpretation⟧
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
    ((Loss.identity [carrier]).tangentReadout
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))

/-- The directional jet the fold delivers over an encoding. -/
noncomputable def encodedJet (lineDual : encoding.LineDual side)
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := side))) :
    DirectionalJet valid where
  value point := encodedExpectation encoding built point.val
  derivative point direction := encodedSlope lineDual built point direction

/-- Soundness along the line through a valid point, read through the line
dual's curve: the expectation is certified at the encoded point, it is
differentiable along the line with the fold's slope, and the generated law
estimates both. It needs the line to stay valid near the point. -/
@[trust_claim] theorem built_encoded_line (lineDual : encoding.LineDual side)
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := side)))
    (point : { point // valid point }) (direction : ty.denote base)
    (inside : NearZeroOn side fun step => valid (euclidean.line point.val direction step)) :
    HasRealIntegral (⟦built.interpretation⟧ (encoding.point point, ())) (fun sample => sample)
        (encodedExpectation encoding built point.val) ∧
      HasDerivativeOn side (fun step => encodedExpectation encoding built
        (euclidean.line point.val direction step)) zero (encodedSlope lineDual built point direction) ∧
      Estimates
        (⟦built.generated.interpretation⟧
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        ((Loss.identity [carrier]).primalReadout
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        ((Loss.identity [carrier]).tangentReadout
          (encodedDual lineDual (encoding.direction direction) (encoding.point point), ()))
        (encodedExpectation encoding built point.val)
        (encodedSlope lineDual built point direction) := by
  obtain ⟨curve, agreeCurve, related⟩ := lineDual.related point direction inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    built.sound (fun step => (curve step, ()))
      (encodedDual lineDual (encoding.direction direction) (encoding.point point), ())
      ⟨related, trivial⟩ (NearZeroOn.of_forall fun _ => trivial)
  have measurable : MeasurableMap FirstOrder.real.space borel fun sample : selection.Carrier =>
      sample :=
    (Loss.identity [carrier]).value_measurable (encoding.point point, ())
  have agree : NearZeroOn side fun step =>
      encodedExpectation encoding built (euclidean.line point.val direction step) =
        objective step :=
    ((inside.and agreeCurve).and near).mono fun step holds => by
      obtain ⟨⟨valid, agrees⟩, integral⟩ := holds
      rw [encodedExpectation, @dite_eq_left _ (Classical.propDecidable _) valid, ← agrees valid]
      exact signedIntegral_eq measurable integral
  have atZero : curve zero = encoding.point point :=
    (agreeCurve.at_zero ((euclidean.line_zero point.val direction).symm ▸ point.property)).trans
      (congrArg encoding.point (Subtype.ext (euclidean.line_zero point.val direction)))
  have valueEqual : encodedExpectation encoding built point.val = objective zero := by
    have value := agree.at_zero
    rwa [euclidean.line_zero] at value
  have slopeEqual : encodedSlope lineDual built point direction = slope :=
    signedIntegral_eq ((Loss.identity [carrier]).tangentReadout_measurable _)
      estimates.tangentMean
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
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := .right)))
    (point : { point // valid point }) (direction : ty.denote base)
    (neighborhood : DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (encodedJet lineDual built).derivative) :
    HasDirectionalDerivative (encodedExpectation encoding built)
      (euclidean.line point.val direction) (encodedSlope lineDual built point direction) := by
  have right := (built_encoded_line lineDual built point direction
    (NearZeroOn.of_nearZero (neighborhood direction))).2.1
  have opposite := (built_encoded_line lineDual built point (euclidean.negateDirection direction)
    (NearZeroOn.of_nearZero (neighborhood (euclidean.negateDirection direction)))).2.1
  have slopeEqual := regular point direction
  change encodedSlope lineDual built point (euclidean.negateDirection direction) =
    neg (encodedSlope lineDual built point direction) at slopeEqual
  rw [slopeEqual] at opposite
  apply hasDerivative_of_opposite_right right
  simpa only [euclidean.line_negateDirection] using opposite

/-- A right fold's encoded directional answer exposes regularity only on the
certified delivered mean; it adds no sample derivative or linearity premise. -/
@[trust_claim] noncomputable def adevRightSoundAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    (lineDual : encoding.LineDual .right)
    (built : Built encoding.context .real source (Loss.identity [carrier] (side := .right)))
    (neighborhood : ∀ point : { point // valid point },
      DirectionalNeighborhood euclidean valid point.val)
    (regular : TargetRegular euclidean valid (encodedJet lineDual built).derivative) :
    DirectionalAnswerAt encoding source :=
  directionalAnswerAt encoding built.interpretation (jet := encodedJet lineDual built)
    ⟨encodedExpectation encoding built,
      fun point => (built_encoded_line lineDual built point point.val
        (NearZeroOn.of_nearZero (neighborhood point point.val))).1,
      fun point => ⟨rfl, neighborhood point, fun direction =>
        built_encoded_line_regular lineDual built point direction (neighborhood point) regular⟩⟩
    (estimatorAt lineDual built.generated) (estimatorAtInterpretation lineDual built.generated)
      (fun point direction =>
        estimatorAt_estimates lineDual built.generated _ _
          (built_encoded_line lineDual built point direction
            (NearZeroOn.of_nearZero (neighborhood point direction))).2.2)

/-- The fold's directional answer over an encoded parameter. A family built
against the identity loss answers the request through the encoding's line dual
wherever every line through a valid point stays valid for a while. -/
@[trust_claim] noncomputable def adevSoundAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    (lineDual : encoding.LineDual)
    (built : Built encoding.context .real source (Loss.identity [carrier]))
    (neighborhood : ∀ point : { point // valid point },
      DirectionalNeighborhood euclidean valid point.val) :
    DirectionalAnswerAt encoding source :=
  directionalAnswerAt encoding built.interpretation (jet := encodedJet lineDual built)
    ⟨encodedExpectation encoding built,
      fun point =>
        (built_encoded_line lineDual built point point.val (neighborhood point point.val)).1,
      fun point => ⟨rfl, neighborhood point, fun direction =>
        (built_encoded_line lineDual built point direction (neighborhood point direction)).2.1⟩⟩
    (estimatorAt lineDual built.generated) (estimatorAtInterpretation lineDual built.generated)
      (fun point direction =>
        estimatorAt_estimates lineDual built.generated _ _
          (built_encoded_line lineDual built point direction (neighborhood point direction)).2.2)

/-- The directional plan over an encoded parameter: the fold's plan against
the identity loss, then the valid domain's neighborhoods. Instance search
supplies the line dual. -/
@[trust_claim] noncomputable def adevPlanAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    [lineDual : encoding.HasLineDual] (program : Code [carrier] grade (ty% ℝ)) :
    Refinement.{1, 1} (DirectionalAnswerAt encoding program) :=
  (andThen (adevBuild program encoding.context .real (Loss.identity [carrier]))
    fun built =>
      assume (∀ point : { point // valid point },
          DirectionalNeighborhood euclidean valid point.val)
        fun neighborhood => adevSoundAt encoding lineDual.lineDual built neighborhood).map
    fun answer => answer.2

/-- The same encoded fold at the right side, then validity neighborhoods
and the shared delivered mean-slope condition. -/
@[trust_claim] noncomputable def adevRightPlanAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    [lineDual : encoding.HasLineDual .right] (program : Code [carrier] grade (ty% ℝ)) :
    Refinement.{1, 1} (DirectionalAnswerAt encoding program) :=
  (andThen (adevBuild program encoding.context .real (Loss.identity [carrier] (side := .right)))
    fun built =>
      given fun (neighborhood : PLift (∀ point : { point // valid point },
          DirectionalNeighborhood euclidean valid point.val)) =>
        assume (TargetRegular euclidean valid (encodedJet lineDual.lineDual built).derivative)
          fun regular => adevRightSoundAt encoding lineDual.lineDual built neighborhood.down regular).map
    fun answer => answer.2

end Encoded

end RePPL.Ag.Continuous.ADEV
