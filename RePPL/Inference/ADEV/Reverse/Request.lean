module

public import RePPL.Inference.ADEV.Reverse.Euclidean
import RePPL.Inference.Core.RequestMetadata
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
public import Probability.Analysis.Real.FiniteVector.Derivative
public import Probability.Inference.Derivative.Continuous.Integral
meta import Trust.Claim

@[expose] public section

/-! Gradient requests for a real family of a Euclidean parameter.

A gradient program `θ ⊢ G : Prob (ℝ × fiberTy ty)` returns a primal estimate
and one covector per sample. The candidate is the family of its laws, one at
every valid parameter, and `churchGradient` realizes it by the program's
first-order kernel. The delivered covector is read back at the parameter by
`delivered`, which needs no tag because a Euclidean type has no sums.

Two deliveries are stated, and each is a guarantee of its own:
- `exactCovector`: the delivered pair is a point mass at the objective's value
  and gradient. A source with draws may also have an exact answer.
- `unbiasedCovector`: the primal readout's mean is the jet's value, and each
  coordinate of the covector has a certified mean. Those means are the
  coordinates of a covector that pairs as the derivative does.

`Delivery.almostEverywhere` has no request here.

The anchor says how strong the derivative is. `directionalRequest` asks for
the derivative along every line, as J does. `fullRequest` adds `Regular`: a
function on the flattened coordinates carries the kernel's certified integral
at every valid parameter, and each valid parameter has a ball of valid
coordinates and a derivative in the full sense there. `Regular` names no
derivative. `DirectionalLaw.derivative_eq_map` shows that every such
derivative agrees with the line derivative, so a covector whose mean pairs as
the line derivative represents the full derivative.

`GradientAnswer` is exact over the full anchor, `UnbiasedGradientAnswer` is
unbiased over it, and `LineUnbiasedGradientAnswer` is unbiased over the line
anchor. An exact answer gives both unbiased ones (`unbiasedOfExact` and
`lineOfExact`). An unbiased answer gives the line answer
(`lineOfUnbiased`). A line answer gives the unbiased one once the source is
regular (`unbiasedOfLine`), and that premise stays a visible obligation.
`lineOfUnbiased` is not a template, since with `unbiasedOfLine` it would
cycle.

Until unit 8c, the generic regularity builder is unavailable. Individual
random programs can already have full answers through a proved `Regular`
certificate.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Request

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space

variable {ty : Ty}

/-! ### The delivered covector -/

/-- The covector a gradient result carries, read at `point`. A Euclidean type
has no sums, so every code is a covector at every point. -/
def delivered (euclidean : ADEV.Requests.Directional.Euclidean ty) (point : ty.denote base)
    (result : (Interface.covectorResult ty).denote base) : Interface.Cotangent ty point :=
  Interface.Fiber.ofCode euclidean.reals.sumFree result.2

/-- Reading a code at `point` as a value of the parameter type is
measurable. -/
private theorem ofCode_measurable :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      MeasurableMap (Interface.fiberTy_firstOrder ty).space euclidean.firstOrder.space
        (fun code => euclidean.ofFiber point (Interface.Fiber.ofCode euclidean.reals.sumFree code))
  | _, .real, _ => MeasurableMap.identity _
  | _, .product left right, point =>
      Space.pair_measurable
        (MeasurableMap.comp (ofCode_measurable left point.1) (Space.first_measurable _ _))
        (MeasurableMap.comp (ofCode_measurable right point.2) (Space.second_measurable _ _))
  | _, @ADEV.Requests.Directional.Euclidean.tensor shape elementTy element, point =>
      Space.pi_measurable fun index =>
        MeasurableMap.comp (ofCode_measurable element (point index))
          (Space.coordinate_measurable
            (fun _ : Shape.Index shape => (Interface.fiberTy_firstOrder elementTy).space) index)

/-- Each coordinate of the delivered covector is a measurable readout of the
result. -/
@[trust_claim] theorem delivered_measurable
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (point : ty.denote base)
    (coordinate : Fin euclidean.dimension) :
    MeasurableMap (Interface.covectorResult_firstOrder ty).space borel
      (fun result => euclidean.chart point (delivered euclidean point result) coordinate) :=
  MeasurableMap.comp
    (Space.coordinate_measurable (fun _ : Fin euclidean.dimension => borel) coordinate)
    (MeasurableMap.comp euclidean.flatten_measurable
      (MeasurableMap.comp (ofCode_measurable euclidean point) (Space.second_measurable _ _)))

/-- The encoded covector is delivered back unchanged. -/
@[trust_claim] theorem delivered_encode (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (point : ty.denote base) (primal : (Ty.real .all).denote base)
    (covector : Interface.Cotangent ty point) :
    delivered euclidean point (primal, Interface.Fiber.encode covector) = covector :=
  Interface.Fiber.ofCode_encode euclidean.reals.sumFree covector

/-! ### Delivery -/

/-- The laws of a gradient program's result, one at every valid parameter. -/
abbrev CovectorFamily (valid : ty.denote base → Prop) : Type :=
  { point // valid point } → Measure (Interface.covectorResult_firstOrder ty).space

/-- Delivery as one Church program `θ ⊢ G : Prob (ℝ × fiberTy ty)`, which
realizes the family of its laws at every valid parameter. -/
@[implicit_reducible, trust_claim] def churchGradient
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop) :
    Core.Request.Interface (CovectorFamily valid) where
  Exhibit := Interface.Program ty
  realizes program family :=
    ∃ interpretation : FirstOrderInterpretation euclidean.parameter_context
        (Interface.covectorResult_firstOrder ty) program,
      ∀ point : { point // valid point }, (interpretation).kernel (point.val, ()) = family point

/-- The covector's law at `point` has the gradient for its mean: each
coordinate of the delivered covector has a certified mean, and the covector
with those coordinates pairs with each direction as the jet's derivative
along it. -/
def CovectorMean (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop} (jet : ADEV.Requests.Directional.DirectionalJet valid)
    (point : { point // valid point })
    (law : Measure (Interface.covectorResult_firstOrder ty).space) : Prop :=
  ∃ gradient : Interface.Cotangent ty point.val,
    (∀ coordinate : Fin euclidean.dimension,
        HasRealIntegral law
          (fun result =>
            euclidean.chart point.val (delivered euclidean point.val result) coordinate)
          (euclidean.chart point.val gradient coordinate)) ∧
      ∀ direction : ty.denote base,
        Interface.pairing gradient (euclidean.toFiber point.val direction) =
          jet.derivative point direction

/-- Exact delivery: at every valid parameter the delivered pair is a point mass
at the jet's value and a covector that pairs with each direction as the jet's
derivative along it. A source with draws may also have an exact answer. -/
def exactCovector (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop} :
    Core.Guarantee (ADEV.Requests.Directional.DirectionalJet valid) (CovectorFamily valid) :=
  fun jet family =>
    ∀ point : { point // valid point },
      ∃ gradient : Interface.Cotangent ty point.val,
        family point =
            Measure.dirac _
              (Carrier.Stock.Real.realLift (jet.value point), Interface.Fiber.encode gradient) ∧
          ∀ direction : ty.denote base,
            Interface.pairing gradient (euclidean.toFiber point.val direction) =
              jet.derivative point direction

/-- Unbiased delivery: at every valid parameter the primal readout's mean is
the jet's value, and the covector's mean is the gradient. -/
def unbiasedCovector (euclidean : ADEV.Requests.Directional.Euclidean ty)
    {valid : ty.denote base → Prop} :
    Core.Guarantee (ADEV.Requests.Directional.DirectionalJet valid) (CovectorFamily valid) :=
  fun jet family =>
    ∀ point : { point // valid point },
      HasRealIntegral (family point) (fun result => result.1.val) (jet.value point) ∧
        CovectorMean euclidean jet point (family point)

request_facts {
  key := ``unbiasedCovector
  category := some .qualified }

/-- A point mass's covector has its own coordinates for mean. -/
@[trust_claim] theorem exactCovector_unbiased
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {jet : ADEV.Requests.Directional.DirectionalJet valid} {family : CovectorFamily valid}
    (exact : exactCovector euclidean jet family) : unbiasedCovector euclidean jet family := by
  intro point
  obtain ⟨gradient, equal, pairs⟩ := exact point
  rw [equal]
  refine ⟨Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _)),
    gradient, fun coordinate => ?_, pairs⟩
  have integral := Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _
    (Carrier.Stock.Real.realLift (jet.value point), Interface.Fiber.encode gradient)
    (delivered_measurable euclidean point.val coordinate)
  rwa [delivered_encode] at integral

/-! ### Sizes of a delivered pair -/

/-- An unbiased delivery's primal readout has a finite absolute integral. -/
@[trust_claim] theorem unbiasedCovector.primal_integrable
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {jet : ADEV.Requests.Directional.DirectionalJet valid} {family : CovectorFamily valid}
    (delivers : unbiasedCovector euclidean jet family) (point : { point // valid point }) :
    ENNReal.Finite (lintegral (family point) fun result => ENNReal.ofReal (abs result.1.val)) := by
  obtain ⟨parts, _⟩ := (delivers point).1
  exact parts.lintegral_abs_finite

/-! ### The anchors -/

/-- The expectation family is differentiable in the full sense. A function on
the flattened coordinates has, at every valid parameter, the kernel's
certified integral there. Each valid parameter has a ball of valid
coordinates around it, and the function has a derivative at its coordinates.
The premise names no derivative and reads no delivered covector. -/
def Regular (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (kernel : Kernel (euclidean.validSpace valid) (realSpace .all)) : Prop :=
  ∃ expectation : FiniteVector.carrier euclidean.dimension → selection.Carrier,
    (∀ point : { point // valid point },
        HasRealIntegral (kernel point) (fun sample => sample.val)
          (expectation (euclidean.flatten point.val))) ∧
      ∀ point : { point // valid point },
        (∃ radius,
            lt zero radius ∧
              ∀ coordinates,
                FiniteVector.ball (euclidean.flatten point.val) radius coordinates →
                  valid (euclidean.unflatten coordinates)) ∧
          ∃ derivative : FiniteVector.BoundedLinear euclidean.dimension 1,
            FiniteVector.HasFrechetDerivative (fun coordinates _ => expectation coordinates)
              (euclidean.flatten point.val) derivative

/-- The jet law, with the expectation differentiable in the full sense. -/
def FullLaw (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) (kernel : Kernel (euclidean.validSpace valid) (realSpace .all))
    (jet : ADEV.Requests.Directional.DirectionalJet valid) : Prop :=
  ADEV.Requests.Directional.DirectionalLaw euclidean valid kernel jet ∧
    Regular euclidean valid kernel

/-- Derivatives in the full sense of an expectation family, delivered through
a caller-chosen interface. -/
@[implicit_reducible, trust_claim] def fullRequest
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (delivery : Core.Request.Interface (ADEV.Requests.Directional.DirectionalJet valid)) :
    Core.Request (Kernel (euclidean.validSpace valid) (realSpace .all)) :=
  Core.Request.request delivery fun kernel jet => FullLaw euclidean valid kernel jet

private theorem addVector_scaleVector_zero {dimension : Nat}
    (point direction : FiniteVector.carrier dimension) :
    FiniteVector.addVector point (FiniteVector.scaleVector zero direction) = point :=
  funext fun coordinate => by
    show add (point coordinate) (mul zero (direction coordinate)) = point coordinate
    rw [Probability.Real.Construction.Dedekind.zero_mul, add_zero]

/-- Every full derivative of every function on coordinates that carries the
kernel's certified integrals sends a direction's coordinates to the jet's
derivative along it. The function and the derivative are any witnesses, so
the delivered derivative does not depend on which `Regular` chose. -/
@[trust_claim] theorem DirectionalLaw.derivative_eq_map
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {kernel : Kernel (euclidean.validSpace valid) (realSpace .all)}
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : ADEV.Requests.Directional.DirectionalLaw euclidean valid kernel jet)
    (expectation : FiniteVector.carrier euclidean.dimension → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample.val)
        (expectation (euclidean.flatten point.val)))
    (point : { point // valid point })
    {derivative : FiniteVector.BoundedLinear euclidean.dimension 1}
    (differentiable : FiniteVector.HasFrechetDerivative
      (fun coordinates _ => expectation coordinates) (euclidean.flatten point.val) derivative)
    (direction : ty.denote base) :
    jet.derivative point direction =
      derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩ := by
  rw [← addVector_scaleVector_zero (euclidean.flatten point.val)
      (euclidean.flatten direction)] at differentiable
  have along := differentiable.along ⟨0, Nat.zero_lt_one⟩
  have line : (fun step =>
        expectation (FiniteVector.addVector (euclidean.flatten point.val)
          (FiniteVector.scaleVector step (euclidean.flatten direction)))) =
      fun step => expectation (euclidean.flatten (euclidean.line point.val direction step)) :=
    funext fun step => by rw [euclidean.flatten_line]
  have full : HasDirectionalDerivative (fun parameter => expectation (euclidean.flatten parameter))
      (euclidean.line point.val direction)
      (derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩) := by
    show HasDerivative
      (fun step => expectation (euclidean.flatten (euclidean.line point.val direction step))) zero _
    rw [← line]
    exact along
  exact HasDerivative.unique
    (law.hasDirectionalDerivative (fun parameter => expectation (euclidean.flatten parameter))
      agreement point direction)
    full

/-- Under the full law the derivative along each line through a valid
parameter is one bounded linear map of the direction's coordinates. -/
@[trust_claim] theorem FullLaw.derivative_eq
    {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
    {kernel : Kernel (euclidean.validSpace valid) (realSpace .all)}
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : FullLaw euclidean valid kernel jet) (point : { point // valid point }) :
    ∃ derivative : FiniteVector.BoundedLinear euclidean.dimension 1,
      ∀ direction : ty.denote base,
        jet.derivative point direction =
          derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨expectation, agreement, pointwise⟩ := law.2
  obtain ⟨derivative, differentiable⟩ := (pointwise point).2
  exact ⟨derivative,
    DirectionalLaw.derivative_eq_map law.1 expectation agreement point differentiable⟩

/-! ### The requests -/

/-- An exact gradient answer: the full law's jet, qualified by a program whose
result is a point mass at the jet's value and gradient. -/
abbrev GradientAnswer (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify (fullRequest euclidean valid (Exact.Requests.semanticValue _))
        (churchGradient euclidean valid) (exactCovector euclidean)).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context
        (.real .all) (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    program

/-- An unbiased gradient answer: the full law's jet, qualified by a program
whose covector has the full gradient for its mean. -/
abbrev UnbiasedGradientAnswer (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify (fullRequest euclidean valid (Exact.Requests.semanticValue _))
        (churchGradient euclidean valid) (unbiasedCovector euclidean)).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context
        (.real .all) (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    program

/-- A line-unbiased gradient answer: J's jet, qualified by a program whose
covector's mean pairs with each direction as the derivative along it. -/
abbrev LineUnbiasedGradientAnswer (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (ADEV.Requests.Directional.directionalRequest euclidean valid
          (Exact.Requests.semanticValue _))
        (churchGradient euclidean valid) (unbiasedCovector euclidean)).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context
        (.real .all) (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    program

section Builders

variable (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
  {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- Package the source interpretation, the full law of its kernel, and a
program whose laws are point masses at the jet's value and gradient. -/
@[trust_claim] noncomputable def gradientAnswer
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : FullLaw euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      jet)
    (gradient : Interface.Program ty)
    (gradientInterpretation : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) gradient)
    (delivers : exactCovector euclidean jet fun point =>
      (gradientInterpretation).kernel (point.val, ())) :
    GradientAnswer euclidean valid program where
  exhibit := gradient
  holds := Exact.Plan.law_view_of interpretation
    ⟨_, ⟨jet, law, delivers⟩, gradientInterpretation, fun _ => rfl⟩

/-- Package the source interpretation, the full law of its kernel, and a
program whose covector has the gradient for its mean. -/
@[trust_claim] noncomputable def unbiasedGradientAnswer
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : FullLaw euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      jet)
    (gradient : Interface.Program ty)
    (gradientInterpretation : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) gradient)
    (delivers : unbiasedCovector euclidean jet fun point =>
      (gradientInterpretation).kernel (point.val, ())) :
    UnbiasedGradientAnswer euclidean valid program where
  exhibit := gradient
  holds := Exact.Plan.law_view_of interpretation
    ⟨_, ⟨jet, law, delivers⟩, gradientInterpretation, fun _ => rfl⟩

/-- Package the source interpretation, the directional law of its kernel, and
a program whose covector's mean pairs as the derivative along each line. -/
@[trust_claim] noncomputable def lineUnbiasedGradientAnswer
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : ADEV.Requests.Directional.DirectionalJet valid}
    (law : ADEV.Requests.Directional.DirectionalLaw euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      jet)
    (gradient : Interface.Program ty)
    (gradientInterpretation : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) gradient)
    (delivers : unbiasedCovector euclidean jet fun point =>
      (gradientInterpretation).kernel (point.val, ())) :
    LineUnbiasedGradientAnswer euclidean valid program where
  exhibit := gradient
  holds := Exact.Plan.law_view_of interpretation
    ⟨_, ⟨jet, law, delivers⟩, gradientInterpretation, fun _ => rfl⟩

end Builders

/-! ### Between the deliveries -/

section Implications

variable {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
  {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- An exact answer is unbiased: a point mass's mean is its own covector. -/
@[conversion 1200, trust_claim] noncomputable def unbiasedOfExact
    (exact : GradientAnswer euclidean valid program) :
    UnbiasedGradientAnswer euclidean valid program := exact.mapCore id fun _ core => by
  obtain ⟨witness, ⟨jet, law, delivers⟩, realized⟩ := core.holds
  exact ⟨witness, ⟨jet, law, exactCovector_unbiased delivers⟩, realized⟩

/-- An unbiased answer is unbiased along lines: the full law includes J's. -/
@[trust_claim] noncomputable def lineOfUnbiased
    (unbiased : UnbiasedGradientAnswer euclidean valid program) :
    LineUnbiasedGradientAnswer euclidean valid program := unbiased.mapCore id fun _ core => by
  obtain ⟨witness, ⟨jet, law, delivers⟩, realized⟩ := core.holds
  exact ⟨witness, ⟨jet, law.1, delivers⟩, realized⟩

/-- An exact answer is unbiased along lines. -/
@[conversion 1200, trust_claim] noncomputable def lineOfExact
    (exact : GradientAnswer euclidean valid program) :
    LineUnbiasedGradientAnswer euclidean valid program :=
  lineOfUnbiased (unbiasedOfExact exact)

/-- A line-unbiased answer is unbiased in the full sense once the source's
expectation is regular. The premise names no derivative, and
`DirectionalLaw.derivative_eq_map` identifies the delivered one. -/
@[conversion 900, trust_claim] noncomputable def unbiasedOfLine
    (line : LineUnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (regular : Regular euclidean valid
      ((interpretation).kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
        (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))) :
    UnbiasedGradientAnswer euclidean valid program where
  exhibit := line.exhibit
  holds := by
    obtain ⟨jet, law, delivers⟩ := (Core.Request.pullback_sat _ _ _ _).mp line.satisfaction
    rw [Exact.Plan.law_target_reading line interpretation] at law
    exact Exact.Plan.law_view_of interpretation
      ⟨line.witness, ⟨jet, ⟨law, regular⟩, delivers⟩, line.realization⟩

end Implications

/-! ### Coordinate axes -/

/-- The direction along one coordinate: one there and zero at every other
coordinate. -/
noncomputable def axis (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (coordinate : Fin euclidean.dimension) : ty.denote base :=
  euclidean.unflatten fun other => if other = coordinate then one else zero

/-- A dot product with an axis's coordinates reads that coordinate. -/
private theorem dotVector_axis :
    {dimension : Nat} →
      (left : FiniteVector.carrier dimension) →
      (coordinate : Fin dimension) →
      FiniteVector.dotVector left (fun other => if other = coordinate then one else zero) =
        left coordinate
  | 0, _, coordinate => coordinate.elim0
  | dimension + 1, left, coordinate => by
      show add
          (FiniteVector.dotVector (fun other => left other.castSucc)
            (fun other => if other.castSucc = coordinate then one else zero))
          (mul (left (Fin.last dimension))
            (if Fin.last dimension = coordinate then one else zero)) = left coordinate
      induction coordinate using Fin.lastCases with
      | last =>
          have before : (fun other : Fin dimension =>
                if other.castSucc = Fin.last dimension then one else zero) =
              FiniteVector.zeroVector dimension := funext fun other =>
            ite_eq_right (Fin.ne_of_lt (Fin.castSucc_lt_last other))
          rw [before, FiniteVector.dotVector_zeroVector (fun other => left other.castSucc), ite_eq_left rfl,
            mul_one, zero_add]
      | cast coordinate =>
          have before : (fun other : Fin dimension =>
                if other.castSucc = coordinate.castSucc then one else zero) =
              fun other => if other = coordinate then one else zero :=
            funext fun other => by simp only [Fin.castSucc_inj]
          rw [before, dotVector_axis (fun other => left other.castSucc) coordinate,
            ite_eq_right (Fin.ne_of_gt (Fin.castSucc_lt_last coordinate)), mul_zero, add_zero]

/-- A covector's coordinate is its pairing with that coordinate's axis. -/
@[trust_claim] theorem chart_axis (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (point : ty.denote base) (cotangent : Interface.Cotangent ty point)
    (coordinate : Fin euclidean.dimension) :
    euclidean.chart point cotangent coordinate =
      Interface.pairing cotangent (euclidean.toFiber point (axis euclidean coordinate)) := by
  rw [euclidean.pairing_chart point cotangent, euclidean.chart_toFiber, axis,
    euclidean.flatten_unflatten, dotVector_axis]

/-- A real parameter's one axis is the direction one. -/
@[trust_claim] theorem axis_real
    (coordinate : Fin ADEV.Requests.Directional.Euclidean.real.dimension) :
    axis ADEV.Requests.Directional.Euclidean.real coordinate =
      Carrier.Stock.Real.realLift one :=
  congrArg Carrier.Stock.Real.realLift
    (ite_eq_left (Fin.ext (Nat.lt_one_iff.mp coordinate.isLt).symm))

/-! ### What an answer delivers -/

namespace LineUnbiasedGradientAnswer

variable {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
  {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- Under every interpretation of the delivered program, at each valid
parameter, the primal readout's mean is the source expectation. The mean of
the covector is a covector, and its pairing with each direction is the
expectation's derivative along that direction's line. -/
@[trust_claim] theorem correct (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral ((interpretation).kernel (point.val, ())) (fun sample => sample.val)
        (expectation point.val))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { point // valid point }) :
    HasRealIntegral ((reverse).kernel (point.val, ())) (fun result => result.1.val)
        (expectation point.val) ∧
      ∃ gradient : Interface.Cotangent ty point.val,
        (∀ coordinate : Fin euclidean.dimension,
            HasRealIntegral ((reverse).kernel (point.val, ()))
              (fun result =>
                euclidean.chart point.val (delivered euclidean point.val result) coordinate)
              (euclidean.chart point.val gradient coordinate)) ∧
          ∀ direction : ty.denote base,
            HasDirectionalDerivative expectation (euclidean.line point.val direction)
              (Interface.pairing gradient (euclidean.toFiber point.val direction)) := by
  obtain ⟨jet, law, delivers⟩ := (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction
  rw [Exact.Plan.law_target_reading answer interpretation] at law
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : (chosen).kernel = (reverse).kernel := rfl
  have known : ∀ next : { point // valid point },
      HasRealIntegral
        ((interpretation.kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
            (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
          next)
        (fun sample => sample.val) (expectation next.val) := fun next => by
    rw [Kernel.precomp_apply]
    exact agreement next
  obtain ⟨primal, gradient, coordinates, pairs⟩ := delivers point
  rw [← laws point, same] at primal coordinates
  refine ⟨(law.value_eq expectation known point) ▸ primal, gradient, coordinates,
    fun direction => ?_⟩
  rw [pairs direction]
  exact law.hasDirectionalDerivative expectation known point direction

/-- Against an exact derivative: each coordinate of the covector has, for its
mean, every derivative of the expectation along that coordinate's axis. -/
@[trust_claim] theorem coordinate_mean (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral ((interpretation).kernel (point.val, ())) (fun sample => sample.val)
        (expectation point.val))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { point // valid point }) (coordinate : Fin euclidean.dimension)
    {slope : selection.Carrier}
    (moves : HasDirectionalDerivative expectation
      (euclidean.line point.val (axis euclidean coordinate)) slope) :
    HasRealIntegral ((reverse).kernel (point.val, ()))
      (fun result => euclidean.chart point.val (delivered euclidean point.val result) coordinate)
      slope := by
  obtain ⟨_, gradient, coordinates, pairs⟩ :=
    answer.correct interpretation expectation agreement reverse point
  rw [← HasDerivative.unique (pairs (axis euclidean coordinate)) moves, ← chart_axis]
  exact coordinates coordinate

/-- Every line answer agrees with every directional answer for the same
program. At each valid parameter, the mean of its covector paired with a
direction is the directional answer's derivative along it, so a forward answer
is an oracle for a reverse one. -/
@[trust_claim] theorem agrees (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (forward : ADEV.Requests.Directional.DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { point // valid point }) :
    ∃ gradient : Interface.Cotangent ty point.val,
      (∀ coordinate : Fin euclidean.dimension,
          HasRealIntegral ((reverse).kernel (point.val, ()))
            (fun result =>
              euclidean.chart point.val (delivered euclidean point.val result) coordinate)
            (euclidean.chart point.val gradient coordinate)) ∧
        ∀ direction : ty.denote base,
          Interface.pairing gradient (euclidean.toFiber point.val direction) =
            forward.jet.derivative point direction := by
  obtain ⟨expectation, agreement, _⟩ := forward.law
  have known : ∀ next : { point // valid point },
      HasRealIntegral ((interpretation).kernel (next.val, ())) (fun sample => sample.val)
        (expectation next.val) := fun next =>
          (forward.target_apply interpretation next) ▸ agreement next
  obtain ⟨_, gradient, coordinates, pairs⟩ :=
    answer.correct interpretation expectation known reverse point
  exact ⟨gradient, coordinates,
    fun direction =>
      HasDerivative.unique (pairs direction)
        (forward.correct interpretation expectation known point direction)⟩

/-- In coordinates: each coordinate of the covector has, for its mean, the
directional answer's derivative along that coordinate's axis. -/
@[trust_claim] theorem agrees_coordinate
    (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (forward : ADEV.Requests.Directional.DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { point // valid point }) (coordinate : Fin euclidean.dimension) :
    HasRealIntegral ((reverse).kernel (point.val, ()))
      (fun result => euclidean.chart point.val (delivered euclidean point.val result) coordinate)
      (forward.jet.derivative point (axis euclidean coordinate)) := by
  obtain ⟨gradient, coordinates, pairs⟩ := answer.agrees forward interpretation reverse point
  rw [← pairs, ← chart_axis]
  exact coordinates coordinate

/-- Against the forward estimates: each coordinate of the covector and the
forward estimator's tangent along that coordinate's axis have one mean, under
every interpretation of either program. -/
@[trust_claim] theorem agrees_estimates
    (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (forward : ADEV.Requests.Directional.DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (estimator : FirstOrderInterpretation euclidean.estimator_context
      ADEV.Requests.Directional.pair_type forward.exhibit)
    (point : { point // valid point }) (coordinate : Fin euclidean.dimension) :
    ∃ mean,
      HasRealIntegral ((reverse).kernel (point.val, ()))
          (fun result =>
            euclidean.chart point.val (delivered euclidean point.val result) coordinate)
          mean ∧
        HasRealIntegral ((estimator).kernel (axis euclidean coordinate, point.val, ()))
          (fun pair => pair.2.val) mean := by
  refine ⟨_, answer.agrees_coordinate forward interpretation reverse point coordinate, ?_⟩
  obtain ⟨chosen, laws⟩ := forward.realization
  have same : (chosen).kernel = (estimator).kernel := rfl
  rw [← same, laws point (axis euclidean coordinate)]
  exact (forward.estimates point (axis euclidean coordinate)).tangentMean

end LineUnbiasedGradientAnswer

namespace UnbiasedGradientAnswer

variable {euclidean : ADEV.Requests.Directional.Euclidean ty} {valid : ty.denote base → Prop}
  {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- Under every interpretation of the delivered program, at each valid
parameter, the covector's mean represents every full derivative of the source
expectation: its pairing with a direction is that derivative applied to the
direction's coordinates. -/
@[trust_claim] theorem correct (answer : UnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : FiniteVector.carrier euclidean.dimension → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral ((interpretation).kernel (point.val, ())) (fun sample => sample.val)
        (expectation (euclidean.flatten point.val)))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { point // valid point })
    {derivative : FiniteVector.BoundedLinear euclidean.dimension 1}
    (differentiable : FiniteVector.HasFrechetDerivative
      (fun coordinates _ => expectation coordinates) (euclidean.flatten point.val) derivative) :
    ∃ gradient : Interface.Cotangent ty point.val,
      (∀ coordinate : Fin euclidean.dimension,
          HasRealIntegral ((reverse).kernel (point.val, ()))
            (fun result =>
              euclidean.chart point.val (delivered euclidean point.val result) coordinate)
            (euclidean.chart point.val gradient coordinate)) ∧
        ∀ direction : ty.denote base,
          Interface.pairing gradient (euclidean.toFiber point.val direction) =
            derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨jet, law, delivers⟩ := (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction
  rw [Exact.Plan.law_target_reading answer interpretation] at law
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : (chosen).kernel = (reverse).kernel := rfl
  have known : ∀ next : { point // valid point },
      HasRealIntegral
        ((interpretation.kernel.precomp (ADEV.Requests.Directional.encodeParameter valid)
            (ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
          next)
        (fun sample => sample.val) (expectation (euclidean.flatten next.val)) := fun next => by
    rw [Kernel.precomp_apply]
    exact agreement next
  obtain ⟨_, gradient, coordinates, pairs⟩ := delivers point
  rw [← laws point, same] at coordinates
  exact ⟨gradient, coordinates,
    fun direction =>
      (pairs direction).trans
        (DirectionalLaw.derivative_eq_map law.1 expectation known point differentiable direction)⟩

end UnbiasedGradientAnswer

end RePPL.Inference.ADEV.Reverse.Request
