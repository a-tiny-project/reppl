module
meta import RePPL.Inference.Core.Rules
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.ADEV.Reverse.Linear
public import RePPL.Inference.ADEV.Reverse.Linear.Phrase
public import RePPL.Inference.ADEV.Reverse.Request
meta import Trust.Claim

@[expose] public section

/-! Staged answers and the transpose route.

A Staged estimator draws one latent sample at each parameter and reads two
things off it: a primal estimate and a covector. The latent law takes no
direction. The tangent along a direction is the covector paired with it, so it
is linear in the direction on every sample. `StagedFamily` is the candidate: a
tape type, the latent law of the primal and the tape at every valid parameter,
and the covector each sample delivers. `stagedEstimates` is the relation: in
every direction, J's estimates hold on that one law. The law may be any measure,
so the estimates are integrals. On a realized answer the primal is a probability
program, whose kernel is a probability (`kernel_isProbability`), and there they
are expectations.

The transpose route reads a gradient off a Staged family. `transposeLaw` pushes
each latent law forward along `transposeMap`, which keeps the primal and
encodes the covector. `transposeLaw_unbiased` proves the result an unbiased
covector. A covector's coordinate is its pairing with that coordinate's axis
(`chart_axis`), so each coordinate has the derivative along that axis for its
integral. Those integrals are the coordinates of one covector. Its pairing with
any direction is a dot product with the direction's coordinates, so it is the
integral of the sampled pairing, which is the derivative along the direction.
The covector on a sample may depend on the sample in any integrable way.
Pairing moves a fixed direction through the integral, and the root cotangent of
a scalar objective is the constant one.

Measurability of the pushforward needs no premise of its own. Each coordinate
of the covector is a certified integrand, and the covector is read back from
its coordinates (`stagedEstimates.measurable`).

In Church a Staged exhibit is a primal and a residual (`StagedExhibit`). The
primal takes the parameter alone and returns its estimate beside a tape. The
residual is linear from the parameter's tangent to the estimate's, and it runs
at the sample and the parameter. The exhibit's family keeps the primal's law
and reads the covector off the residual's transpose at one, so the covector
paired with a direction is the residual's value there (`family_pairing`).
`StagedAnswer` is J's jet qualified by such an exhibit, and `stagedAnswer`
packages one from any builder: a user's hand-written exhibit, a law over its
parts' answers, or a compiler that stages J's fold. Only the first is here.

The adjoint routes take a Staged answer and a gradient program. What a direct
adjoint builder proves is `equal`: at every valid parameter its program's joint
law of primal and covector is the transpose's. `gradientOfAdjoint` then answers
along lines. `exactGradientOfAdjoint` answers exactly when the Staged law is a
point mass at every parameter, tape included, and the source is regular. Both
are explicit cuts, so `derive` applies neither by itself. A user names one with
`apply_rule` and fills `equal` by name. That proof is about one Staged answer, so
it fixes the Staged hole too. At a Staged goal of its own, `derive` takes the
registered Staged answer of highest priority.

Every Church exhibit also carries a gradient program of its own
(`StagedExhibit.transposeProgram`). It runs the primal and returns the estimate
beside the covector code: the residual's transpose, written as Church code by
`Lin.toPhrase` from the exhibit's reads, at the cotangent one. Its law is the
transpose's at every valid parameter (`StagedAnswer.transposeProgram_equal`),
so it meets `equal` for every Staged answer. `gradientOfStaged` is the adjoint
route with that program. It asks for the Staged answer alone, so it is a
template, which `derive` tries after `lineOfExact`. `exactGradientOfStaged` is
the exact route with the same program. It also asks that the source be
`Regular` under an interpretation, and that the primal's law, tape included, be
a point mass at every valid parameter. Those are premises about laws, so it
stays an explicit cut.

Probability's `FirstOrder.ADEV.Program` has the same shape: one finite law, a
primal, and a residual linear in the tangent. It is a structural precedent and
not this contract. It is one rational model at one parameter, and its
unbiasedness compares the residual's mean with a given matrix, not with a
source's derivative.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Staged

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Inference.Derivative.Continuous (Estimates hasRealIntegral_map)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {ty : Ty}

/-! ### The Staged relation -/

/-- A Staged candidate: at every valid parameter, one latent law of a primal
estimate beside a tape, and the covector each sample delivers. -/
structure StagedFamily (valid : ty.denote base → Prop) : Type where
  /-- What a sample keeps beside its primal estimate. -/
  tape : Ty
  tapeType : FirstOrder tape
  /-- The latent law, which takes no direction. -/
  law : { point // valid point } → Measure (FirstOrder.product (.real .all) tapeType).space
  /-- The covector a sample delivers. -/
  covector : (point : { point // valid point }) → (Ty.product (.real .all) tape).denote base →
    Interface.Cotangent ty point.val

/-- Staged delivery: at every valid parameter and in every direction, the
latent law's primal readout has the jet's value for its integral, and the
covector paired with the direction has the jet's derivative along it. -/
def stagedEstimates (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop} :
    Core.Guarantee (ADEV.Requests.Directional.DirectionalJet valid) (StagedFamily valid) :=
  fun jet staged =>
    ∀ (point : { point // valid point }) (direction : ty.denote base),
      Estimates (staged.law point) (fun sample => sample.1.val)
        (fun sample =>
          Interface.pairing (staged.covector point sample) (euclidean.toFiber point.val direction))
        (jet.value point) (jet.derivative point direction)

/-! ### Coordinates -/

/-- A certified integral scales by a constant on the right. -/
private theorem hasRealIntegral_mul_right {α : Type} {space : Space α} {law : Measure space}
    {integrand : α → selection.Carrier} {value : selection.Carrier}
    (integral : HasRealIntegral law integrand value) (scalar : selection.Carrier) :
    HasRealIntegral law (fun outcome => mul (integrand outcome) scalar) (mul value scalar) := by
  have scaled := integral.smul scalar
  rw [mul_comm scalar value] at scaled
  exact scaled.congr fun outcome => mul_comm scalar (integrand outcome)

/-- A dot product with fixed weights has the dot product of the coordinates'
integrals for its integral. The probe settles the case without coordinates,
where the dot product is zero. -/
private theorem hasRealIntegral_dotVector {α : Type} {space : Space α} {law : Measure space}
    {probe : α → selection.Carrier} {probeValue : selection.Carrier}
    (probeIntegral : HasRealIntegral law probe probeValue) :
    {dimension : Nat} →
      {vector : α → FiniteVector.carrier dimension} →
      {integrals : FiniteVector.carrier dimension} →
      (∀ coordinate,
        HasRealIntegral law (fun outcome => vector outcome coordinate) (integrals coordinate)) →
      (weights : FiniteVector.carrier dimension) →
      HasRealIntegral law (fun outcome => FiniteVector.dotVector (vector outcome) weights)
        (FiniteVector.dotVector integrals weights)
  | 0, _, _, _, _ => by
      have vanishes := probeIntegral.smul zero
      rw [zero_mul] at vanishes
      exact vanishes.congr fun outcome => zero_mul (probe outcome)
  | dimension + 1, vector, integrals, coordinates, weights =>
      (hasRealIntegral_dotVector probeIntegral
          (vector := fun outcome other => vector outcome other.castSucc)
          (integrals := fun other => integrals other.castSucc)
          (fun other => coordinates other.castSucc) (fun other => weights other.castSucc)).add
        (hasRealIntegral_mul_right (coordinates (Fin.last dimension))
          (weights (Fin.last dimension)))

section Transpose

variable {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}

/-- A covector paired with a value read as a direction is the dot product of
their coordinates. -/
private theorem pairing_toFiber (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (point : ty.denote base) (cotangent : Interface.Cotangent ty point)
    (direction : ty.denote base) :
    Interface.pairing cotangent (euclidean.toFiber point direction) =
      FiniteVector.dotVector (euclidean.chart point cotangent) (euclidean.flatten direction) := by
  rw [euclidean.pairing_chart point cotangent, euclidean.chart_toFiber]

/-- The covector whose coordinates are the jet's derivatives along the
coordinates' axes. -/
private noncomputable def coordinateGradient
    (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (jet : ADEV.Requests.Directional.DirectionalJet valid)
    (point : { point // valid point }) : Interface.Cotangent ty point.val :=
  euclidean.toFiber point.val
    (euclidean.unflatten fun coordinate => jet.derivative point (Request.axis euclidean coordinate))

private theorem chart_coordinateGradient (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (jet : ADEV.Requests.Directional.DirectionalJet valid)
    (point : { point // valid point }) :
    euclidean.chart point.val (coordinateGradient euclidean jet point) =
      fun coordinate => jet.derivative point (Request.axis euclidean coordinate) := by
  show euclidean.chart point.val (euclidean.toFiber point.val _) = _
  rw [euclidean.chart_toFiber, euclidean.flatten_unflatten]

/-- Each coordinate of a Staged covector has a certified integral: the jet's
derivative along that coordinate's axis. -/
private theorem coordinate_mean {jet : ADEV.Requests.Directional.DirectionalJet valid}
    {staged : StagedFamily valid} (estimates : stagedEstimates euclidean jet staged)
    (point : { point // valid point }) (coordinate : Fin euclidean.dimension) :
    HasRealIntegral (staged.law point)
      (fun sample => euclidean.chart point.val (staged.covector point sample) coordinate)
      (euclidean.chart point.val (coordinateGradient euclidean jet point) coordinate) := by
  rw [chart_coordinateGradient]
  exact (estimates point (Request.axis euclidean coordinate)).tangentMean.congr fun sample =>
    (Request.chart_axis euclidean point.val (staged.covector point sample) coordinate).symm

/-- The coordinate gradient pairs with every direction as the jet's derivative
along it. The sampled pairing is the dot product of the covector's coordinates
with the direction's, so its integral is that dot product on the coordinate
integrals, and a certified integral is unique. -/
private theorem coordinateGradient_pairing
    {jet : ADEV.Requests.Directional.DirectionalJet valid} {staged : StagedFamily valid}
    (estimates : stagedEstimates euclidean jet staged) (point : { point // valid point })
    (direction : ty.denote base) :
    Interface.pairing (coordinateGradient euclidean jet point)
        (euclidean.toFiber point.val direction) = jet.derivative point direction := by
  rw [pairing_toFiber]
  exact HasRealIntegral.unique
    (hasRealIntegral_dotVector (estimates point direction).primalMean
      (coordinate_mean estimates point) (euclidean.flatten direction))
    ((estimates point direction).tangentMean.congr fun sample =>
      pairing_toFiber euclidean point.val (staged.covector point sample) direction)

/-- Reading a value as a direction at `point` and encoding it is measurable. -/
private theorem encode_toFiber_measurable :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      MeasurableMap euclidean.firstOrder.space (Interface.fiberTy_firstOrder ty).space
        (fun value => Interface.Fiber.encode (euclidean.toFiber point value))
  | _, .real, _ => MeasurableMap.identity _
  | _, .product left right, point =>
      Space.pair_measurable
        (MeasurableMap.comp (encode_toFiber_measurable left point.1) (Space.first_measurable _ _))
        (MeasurableMap.comp (encode_toFiber_measurable right point.2) (Space.second_measurable _ _))
  | _, @ADEV.Requests.Directional.Euclidean.tensor shape _ element, point =>
      Space.pi_measurable fun index =>
        MeasurableMap.comp (encode_toFiber_measurable element (point index))
          (Space.coordinate_measurable (fun _ : Shape.Index shape => element.firstOrder.space)
            index)

/-! ### The transpose route -/

/-- A sample's primal estimate beside its covector's code. -/
def transposeMap (staged : StagedFamily valid) (point : { point // valid point })
    (sample : (Ty.product (.real .all) staged.tape).denote base) :
    (Interface.covectorResult ty).denote base :=
  (sample.1, Interface.Fiber.encode (staged.covector point sample))

/-- The transpose route's laws: each latent law pushed forward to the primal
and the covector's code. -/
noncomputable def transposeLaw (staged : StagedFamily valid)
    (measurable : ∀ point : { point // valid point },
      MeasurableMap (FirstOrder.product (.real .all) staged.tapeType).space
        (Interface.covectorResult_firstOrder ty).space (transposeMap staged point)) :
    Request.CovectorFamily valid :=
  fun point => (staged.law point).map (transposeMap staged point) (measurable point)

/-- A Staged family's transpose map is measurable at every valid parameter.
Each coordinate of the covector is a certified integrand, and the covector is
read back from its coordinates. -/
@[trust_claim] theorem stagedEstimates.measurable
    {jet : ADEV.Requests.Directional.DirectionalJet valid} {staged : StagedFamily valid}
    (estimates : stagedEstimates euclidean jet staged) (point : { point // valid point }) :
    MeasurableMap (FirstOrder.product (.real .all) staged.tapeType).space
      (Interface.covectorResult_firstOrder ty).space (transposeMap staged point) := by
  have coordinates : MeasurableMap (FirstOrder.product (.real .all) staged.tapeType).space
      (FiniteVector.vectorBorel euclidean.dimension)
      (fun sample => euclidean.chart point.val (staged.covector point sample)) :=
    Space.pi_measurable fun coordinate => (coordinate_mean estimates point coordinate).measurable
  have readBack : (fun sample => Interface.Fiber.encode (staged.covector point sample)) =
      fun sample =>
        Interface.Fiber.encode (euclidean.toFiber point.val
          (euclidean.unflatten (euclidean.chart point.val (staged.covector point sample)))) :=
    funext
      fun sample => by
        rw [ADEV.Requests.Directional.Euclidean.chart, euclidean.unflatten_flatten,
          euclidean.toFiber_ofFiber]
  have code : MeasurableMap (FirstOrder.product (.real .all) staged.tapeType).space
      (Interface.fiberTy_firstOrder ty).space fun sample =>
        Interface.Fiber.encode (staged.covector point sample) := by
    rw [readBack]
    exact MeasurableMap.comp (encode_toFiber_measurable euclidean point.val)
      (MeasurableMap.comp euclidean.unflatten_measurable coordinates)
  show MeasurableMap _ _ fun sample =>
    (sample.1, Interface.Fiber.encode (staged.covector point sample))
  exact Space.pair_measurable (Space.first_measurable _ _) code

/-- The transpose route delivers an unbiased covector. The primal readout keeps
its integral through the pushforward, each coordinate of the delivered covector
has the derivative along its direction for its integral, and those integrals
pair with every direction as the jet's derivative. -/
@[trust_claim] theorem transposeLaw_unbiased
    {jet : ADEV.Requests.Directional.DirectionalJet valid} {staged : StagedFamily valid}
    (estimates : stagedEstimates euclidean jet staged) :
    Request.unbiasedCovector euclidean jet (transposeLaw staged estimates.measurable) := by
  intro point
  have measurable : MeasurableMap (FirstOrder.product (.real .all) staged.tapeType).space
      (Interface.covectorResult_firstOrder ty).space (transposeMap staged point) :=
    estimates.measurable point
  refine ⟨hasRealIntegral_map (staged.law point) (transposeMap staged point) measurable
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
      (estimates point point.val).primalMean,
    coordinateGradient euclidean jet point, fun coordinate => ?_,
    coordinateGradient_pairing estimates point⟩
  exact hasRealIntegral_map (staged.law point) (transposeMap staged point) measurable
    (Request.delivered_measurable euclidean point.val coordinate)
    ((coordinate_mean estimates point coordinate).congr fun sample =>
      (congrArg (fun covector => euclidean.chart point.val covector coordinate)
        (Request.delivered_encode euclidean point.val sample.1
          (staged.covector point sample))).symm)

end Transpose

/-! ### Church exhibits -/

/-- A Staged exhibit in Church: a primal that takes the parameter alone and
returns its estimate beside a tape, and a residual that is linear from the
parameter's tangent to the estimate's. The residual runs at the sample and the
parameter. Its reads say how the tape gives each point the residual's code
needs, so the transpose can run as code. Nothing else reads them. -/
structure StagedExhibit (ty : Ty) : Type where
  tape : Ty
  tapeType : FirstOrder tape
  primal : Code [ty] .prob (.product (.real .all) tape)
  residual : Linear.Lin [.product (.real .all) tape, ty] ty (fun recorded => recorded.2.1) (.real .all)
    (fun recorded => recorded.1.1)
  reads : residual.Reads

namespace StagedExhibit

variable {valid : ty.denote base → Prop} {environment : FirstOrderContext [ty]}

/-- The family an interpretation of the primal gives: the primal's law at each
valid parameter, and on each sample the residual's transpose at the
cotangent one. -/
noncomputable def family (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation environment
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal) : StagedFamily valid where
  tape := exhibit.tape
  tapeType := exhibit.tapeType
  law point := (primal).kernel (point.val, ())
  covector point sample := exhibit.residual.transpose.denote (sample, point.val, ())
    (Linear.Fiber.ofReal .real one)

/-- The family's covector pairs with a tangent as the residual's value on it.
The transpose is the residual's adjoint, and the cotangent one pairs with a
real as that real. -/
@[trust_claim] theorem family_pairing (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation environment
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal)
    (point : { point // valid point }) (sample : (Ty.product (.real .all) exhibit.tape).denote base)
    (tangent : Interface.Tangent ty point.val) :
    Interface.pairing ((exhibit.family primal).covector point sample) tangent =
      Linear.Fiber.toReal .real (exhibit.residual.denote (sample, point.val, ()) tangent) := by
  show Interface.pairing
      (exhibit.residual.transpose.denote (sample, point.val, ()) (Linear.Fiber.ofReal .real one))
      tangent = _
  rw [Interface.pairing_comm, ← exhibit.residual.transpose_adjoint (sample, point.val, ()) tangent]
  exact mul_one _

/-- Staged delivery for an exhibit's family, read off the residual: in every
direction, the primal's law, a probability, has the jet's value for the
estimate's mean and the jet's derivative for the residual's. -/
@[trust_claim] theorem stagedEstimates_family
    {euclidean : ADEV.Requests.Directional.Euclidean ty}
    {jet : ADEV.Requests.Directional.DirectionalJet valid} (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation environment
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal)
    (estimates : ∀ (point : { point // valid point }) (direction : ty.denote base),
      Estimates ((primal).kernel (point.val, ())) (fun sample => sample.1.val)
        (fun sample =>
          Linear.Fiber.toReal .real
            (exhibit.residual.denote (sample, point.val, ())
              (euclidean.toFiber point.val direction)))
        (jet.value point) (jet.derivative point direction)) :
    stagedEstimates euclidean jet (exhibit.family primal) :=
  fun point direction =>
    ⟨(estimates point direction).primalMean,
      (estimates point direction).tangentMean.congr fun sample =>
        (exhibit.family_pairing primal point sample _).symm⟩

/-! ### The transpose program -/

/-- The covector on a sample, as code: the residual's transpose, written by
`Lin.toPhrase` from the exhibit's reads, at the cotangent one. It is
noncomputable because `Lin.Reads.transpose` is, and it unfolds by reduction.
This does not itself establish lowerability. `squareStagedLowered` proves it for
the square's program. -/
noncomputable def covectorCode (exhibit : StagedExhibit ty) :
    Val [.product (.real .all) exhibit.tape, ty] (Interface.fiberTy ty) :=
  (exhibit.residual.transpose.toPhrase exhibit.reads.transpose).instantiate (ch% 1)

/-- The covector code is pure: the transpose's code is, and so is the literal
it is instantiated at. -/
theorem covectorCode_pure (exhibit : StagedExhibit ty) : Pure exhibit.covectorCode :=
  Phrase.admitted_subst _ (Substitution.Admits.single fun _ => rfl) (Linear.Lin.toPhrase_pure _ _)

/-- On a sample at a parameter, the covector code evaluates to the code of the
transpose at one. -/
@[trust_claim] theorem covectorCode_eval (exhibit : StagedExhibit ty)
    (recorded : Env base [.product (.real .all) exhibit.tape, ty]) :
    exhibit.covectorCode.eval base exhibit.covectorCode_pure recorded =
      Interface.Fiber.encode
        (exhibit.residual.transpose.denote recorded (Linear.Fiber.ofReal .real one)) := by
  have agrees : Substitution.Agrees base
      (Substitution.single (context := [.product (.real .all) exhibit.tape, ty])
        (bound := Interface.fiberTy (.real .all)) (Phrase.rat .all ⟨1, rfl⟩))
      (Carrier.Stock.Real.realLift one, recorded) recorded := by
    intro _ boundVar _
    cases boundVar with
    | head =>
        show Phrase.eval base (Phrase.rat .all ⟨1, rfl⟩) _ recorded = _
        simp only [phrase_eval, Var.get]
        exact Subtype.ext ofRat_one
    | tail boundVar =>
        show Phrase.eval base (Phrase.var boundVar) _ recorded = _
        simp only [phrase_eval, Var.get]
  refine Eq.trans
    (Phrase.eval_subst base _ _ _ _ agrees (Linear.Lin.toPhrase_pure _ _) exhibit.covectorCode_pure)
    ?_
  exact Linear.Lin.toPhrase_denote_encode _ _ recorded
    (Linear.Fiber.ofReal (.real (domain := .all)) one)

/-- What the transpose program returns on a sample: its estimate beside the
covector code. -/
noncomputable abbrev returned (exhibit : StagedExhibit ty) :
    Val [.product (.real .all) exhibit.tape, ty] (Interface.covectorResult ty) :=
  ch% parameter, recorded ⊢ (recorded.1, exhibit.covectorCode)

/-- The returned value is pure: the sample has a first-order type, which is
total, and the covector code is pure. -/
theorem returned_pure (exhibit : StagedExhibit ty) : Pure exhibit.returned := by
  have tape := FirstOrder.total exhibit.tapeType
  have code := exhibit.covectorCode_pure
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, tape, code]

/-- The returned value evaluates to the estimate beside the code of the
transpose at one. -/
theorem returned_eval (exhibit : StagedExhibit ty)
    (recorded : Env base [.product (.real .all) exhibit.tape, ty]) :
    exhibit.returned.eval base exhibit.returned_pure recorded =
      (recorded.1.1,
        Interface.Fiber.encode
          (exhibit.residual.transpose.denote recorded (Linear.Fiber.ofReal .real one))) := by
  simp only [returned, phrase_eval, Var.get]
  exact Prod.ext rfl (exhibit.covectorCode_eval recorded)

/-- The transpose route's program: run the primal, and return its estimate
beside the covector code on the same sample. It is noncomputable because
`covectorCode` is, and it unfolds by reduction as that code does. The primal is
any program, so this does not itself establish lowerability.
`squareStagedLowered` proves it for the square. -/
noncomputable def transposeProgram (exhibit : StagedExhibit ty) : Interface.Program ty :=
  ch% do
    let recorded ← exhibit.primal
    pure exhibit.returned

/-- The transpose program is first order wherever its primal is. -/
theorem transposeProgram_interpretation (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation environment
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal) :
    FirstOrderInterpretation environment (Interface.covectorResult_firstOrder ty)
      exhibit.transposeProgram :=
  primal.bind (FirstOrderInterpretation.ret exhibit.returned_pure)

/-- Two pushforwards along equal maps are equal. -/
private theorem map_congr {α β : Type} {source : Space α} {target : Space β}
    (measure : Measure source) {first second : α → β} (same : first = second)
    (firstMeasurable : MeasurableMap source target first)
    (secondMeasurable : MeasurableMap source target second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst same
  rfl

/-- The transpose program's law at a parameter is the primal's, pushed forward
along the estimate beside the code of the transpose at one. The map is
measurable at a Staged answer's valid parameters
(`StagedAnswer.transpose_measurable`). -/
@[trust_claim] theorem transposeProgram_kernel (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation environment
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal)
    (program : FirstOrderInterpretation environment (Interface.covectorResult_firstOrder ty)
      exhibit.transposeProgram)
    (parameter : ty.denote base)
    (measurable : MeasurableMap (FirstOrder.product (.real .all) exhibit.tapeType).space
      (Interface.covectorResult_firstOrder ty).space fun sample =>
        (sample.1,
          Interface.Fiber.encode (exhibit.residual.transpose.denote (sample, parameter, ())
            (Linear.Fiber.ofReal .real one)))) :
    (program).kernel (parameter, ()) =
      ((primal).kernel (parameter, ())).map
        (fun sample =>
          (sample.1,
            Interface.Fiber.encode (exhibit.residual.transpose.denote (sample, parameter, ())
              (Linear.Fiber.ofReal .real one))))
        measurable := by
  have evaluation : (fun sample =>
        exhibit.returned.eval base exhibit.returned_pure (sample, parameter, ())) =
      fun sample =>
        (sample.1,
          Interface.Fiber.encode (exhibit.residual.transpose.denote (sample, parameter, ())
            (Linear.Fiber.ofReal .real one))) := funext fun sample =>
    exhibit.returned_eval (sample, parameter, ())
  refine Eq.trans
    (FirstOrderInterpretation.kernel_bind_ret (FirstOrder.product (.real .all) exhibit.tapeType)
      exhibit.returned_pure program (FirstOrderInterpretation.ret exhibit.returned_pure)
      (parameter, ()) (evaluation ▸ measurable))
    ?_
  exact map_congr _ evaluation _ _

end StagedExhibit

/-- Delivery as a Church Staged exhibit, which realizes the family its
primal's interpretation gives. -/
@[implicit_reducible, trust_claim] def churchStaged
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop) :
    Core.Request.Interface (StagedFamily valid) where
  Exhibit := StagedExhibit ty
  realizes exhibit staged :=
    ∃ primal : FirstOrderInterpretation euclidean.parameter_context
        (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal,
      exhibit.family primal = staged

/-- A Staged answer: J's jet, qualified by a Church Staged exhibit whose family
delivers it on one law in every direction. -/
abbrev StagedAnswer (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (ADEV.Requests.Directional.directionalRequest euclidean valid
          (Exact.Requests.semanticValue _))
        (churchStaged euclidean valid) (stagedEstimates euclidean)).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context
        (.real .all) (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    program

/-- Package the source interpretation, the directional law of its kernel, and a
Staged exhibit whose family delivers the jet. -/
@[trust_claim] noncomputable def stagedAnswer
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : ADEV.Requests.Directional.DirectionalLaw euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      jet)
    (exhibit : StagedExhibit ty)
    (primal : FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) exhibit.tapeType) exhibit.primal)
    (estimates : stagedEstimates euclidean jet (exhibit.family primal)) :
    StagedAnswer euclidean valid program where
  exhibit := exhibit
  holds := Exact.Plan.law_view_of interpretation ⟨_, ⟨jet, law, estimates⟩, primal, rfl⟩

/-! ### The adjoint route -/

/-- A Staged answer's transpose map is measurable at every valid parameter, on
the family its primal's interpretation gives. -/
@[trust_claim] theorem StagedAnswer.transpose_measurable
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program)
    (primal : FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
    (point : { point // valid point }) :
    MeasurableMap (FirstOrder.product (.real .all) staged.exhibit.tapeType).space
      (Interface.covectorResult_firstOrder ty).space
      (transposeMap (staged.exhibit.family (valid := valid) primal) point) := by
  obtain ⟨_, _, _, satisfaction, _, rfl⟩ := staged.holds
  obtain ⟨_, _, estimates⟩ := (Core.Request.pullback_sat _ _ _ _).mp satisfaction
  exact estimates.measurable point

/-- A Staged answer's covector has a certified integral in each coordinate under
its law, on the family its primal's interpretation gives. -/
@[trust_claim] theorem StagedAnswer.coefficients_integrable
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program)
    (primal : FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
    (point : { point // valid point }) (coordinate : Fin euclidean.dimension) :
    ∃ value,
      HasRealIntegral ((staged.exhibit.family (valid := valid) primal).law point)
        (fun sample =>
          euclidean.chart point.val ((staged.exhibit.family primal).covector point sample)
            coordinate)
        value := by
  obtain ⟨_, _, _, satisfaction, _, rfl⟩ := staged.holds
  obtain ⟨_, _, estimates⟩ := (Core.Request.pullback_sat _ _ _ _).mp satisfaction
  exact ⟨_, coordinate_mean estimates point coordinate⟩

/-- A Staged answer's transpose program is first order: the answer interprets
its primal. -/
@[trust_claim] theorem StagedAnswer.transposeProgram_interpretation
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program) :
    FirstOrderInterpretation euclidean.parameter_context (Interface.covectorResult_firstOrder ty)
      staged.exhibit.transposeProgram := by
  obtain ⟨primal, _⟩ := staged.realization
  exact staged.exhibit.transposeProgram_interpretation primal

/-- A Staged answer's transpose program has the transpose's law at every valid
parameter. This is the adjoint routes' `equal`, proved once for every Staged
answer. -/
@[trust_claim] theorem StagedAnswer.transposeProgram_equal
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program)
    (primal : FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
    (point : { point // valid point }) :
    (staged.transposeProgram_interpretation).kernel (point.val, ()) =
      transposeLaw (staged.exhibit.family primal) (staged.transpose_measurable primal) point :=
  staged.exhibit.transposeProgram_kernel primal _ point.val
    (staged.transpose_measurable primal point)

/-- The adjoint route: a gradient program whose law at each valid parameter is
the transpose route's law on a Staged answer's family answers the same source
along lines. What a direct adjoint builder proves is `equal`: its program's
joint law of primal and covector is the transpose's, at every valid parameter.
It is asked nothing else. The Staged answer is a premise, so a user can
discharge it for their own estimator. -/
@[explicit_cut, trust_claim] noncomputable def gradientOfAdjoint
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program) (reverse : Interface.Program ty)
    (reverseInterpretation : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) reverse)
    (equal :
      ∀ (primal : FirstOrderInterpretation euclidean.parameter_context
        (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
        (point : { point // valid point }),
        (reverseInterpretation).kernel (point.val, ()) =
          transposeLaw (staged.exhibit.family primal) (staged.transpose_measurable primal) point) :
    Request.LineUnbiasedGradientAnswer euclidean valid program where
  exhibit := reverse
  holds := by
    obtain ⟨target, _, denotation, satisfaction, primal, rfl⟩ := staged.holds
    obtain ⟨jet, law, estimates⟩ := (Core.Request.pullback_sat _ _ _ _).mp satisfaction
    refine ⟨target, fun point => (reverseInterpretation).kernel (point.val, ()), denotation,
      (Core.Request.pullback_sat _ _ _ _).mpr ⟨jet, law, ?_⟩, reverseInterpretation, fun _ => rfl⟩
    rw [show (fun point : { point // valid point } =>
          (reverseInterpretation).kernel (point.val, ())) =
        transposeLaw (staged.exhibit.family primal) estimates.measurable
        from funext (equal primal)]
    exact transposeLaw_unbiased estimates

/-- The adjoint route to an exact gradient. When every Staged law is a point
mass, tape included, the transpose's law at each valid parameter is a point
mass at the jet's value and one covector, and that covector pairs with each
direction as the jet's derivative. A regular source then has an exact answer.
The premise covers the tape, since the covector is read off the whole sample. -/
@[explicit_cut, trust_claim] noncomputable def exactGradientOfAdjoint
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program) (reverse : Interface.Program ty)
    (reverseInterpretation : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) reverse)
    (equal :
      ∀ (primal : FirstOrderInterpretation euclidean.parameter_context
        (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
        (point : { point // valid point }),
        (reverseInterpretation).kernel (point.val, ()) =
          transposeLaw (staged.exhibit.family primal) (staged.transpose_measurable primal) point)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (regular : Request.Regular euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (pointMass :
      ∀ (primal : FirstOrderInterpretation euclidean.parameter_context
        (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
        (point : { point // valid point }),
        ∃ sample, (primal).kernel (point.val, ()) = Measure.dirac _ sample) :
    Request.GradientAnswer euclidean valid program where
  exhibit := reverse
  holds := by
    obtain ⟨jet, law, estimates⟩ := (Core.Request.pullback_sat _ _ _ _).mp staged.satisfaction
    rw [Exact.Plan.law_target_reading staged interpretation] at law
    obtain ⟨primal, realized⟩ := staged.realization
    rw [← realized] at estimates
    refine Exact.Plan.law_view_of interpretation
      ⟨fun point => (reverseInterpretation).kernel (point.val, ()),
        ⟨jet, ⟨law, regular⟩, fun point => ?_⟩, reverseInterpretation, fun _ => rfl⟩
    obtain ⟨sample, mass⟩ := pointMass primal point
    have atSample :
        ∀ {integrand : (Ty.product (.real .all) staged.exhibit.tape).denote base →
          selection.Carrier}
            {value : selection.Carrier},
            HasRealIntegral ((staged.exhibit.family primal).law point) integrand value →
              value = integrand sample := fun integral => by
      have pointed : HasRealIntegral ((primal).kernel (point.val, ())) _ _ := integral
      rw [mass] at pointed
      exact pointed.unique (Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _
        sample pointed.measurable)
    refine ⟨(staged.exhibit.family primal).covector point sample, ?_,
      fun direction => (atSample (estimates point direction).tangentMean).symm⟩
    refine (equal primal point).trans ?_
    show ((primal).kernel (point.val, ())).map (transposeMap (staged.exhibit.family primal) point)
        (staged.transpose_measurable primal point) = _
    refine (congrArg (fun measure => Measure.map measure _ _) mass).trans
      ((Measure.map_dirac _ _ sample).trans ?_)
    exact congrArg (Measure.dirac _)
      (Prod.ext (Subtype.ext (atSample (estimates point point.val).primalMean).symm) rfl)

/-- The transpose route: a Staged answer answers its source along lines by its
exhibit's own transpose program, whose law is the transpose's. The route asks
for nothing but the Staged answer, so `derive` applies it. -/
@[conversion 500, trust_claim] noncomputable def gradientOfStaged
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program) :
    Request.LineUnbiasedGradientAnswer euclidean valid program :=
  gradientOfAdjoint staged staged.exhibit.transposeProgram staged.transposeProgram_interpretation
    staged.transposeProgram_equal

/-- The transpose route to an exact gradient. When every Staged law is a point
mass, tape included, and the source is regular, the exhibit's transpose
program answers exactly. The point masses are a premise about laws, so the
route is an explicit cut. -/
@[explicit_cut, trust_claim] noncomputable def exactGradientOfStaged
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (staged : StagedAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (regular : Request.Regular euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (pointMass :
      ∀ (primal : FirstOrderInterpretation euclidean.parameter_context
        (FirstOrder.product (.real .all) staged.exhibit.tapeType) staged.exhibit.primal)
        (point : { point // valid point }),
        ∃ sample, (primal).kernel (point.val, ()) = Measure.dirac _ sample) :
    Request.GradientAnswer euclidean valid program :=
  exactGradientOfAdjoint staged staged.exhibit.transposeProgram
    staged.transposeProgram_interpretation staged.transposeProgram_equal interpretation regular
    pointMass

end RePPL.Inference.ADEV.Reverse.Staged
