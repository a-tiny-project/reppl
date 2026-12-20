module
public import RePPL.Api
public import RePPL.Ch.Carrier.Stock.Real

public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Core.Guarantee
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import Probability.Inference.Derivative.Continuous.Estimate
public import Probability.Analysis.Real.Directional
public import Probability.Analysis.Real.FiniteVector.Concatenation
import Probability.Analysis.Real.FiniteVector.Curve
meta import Trust.Claim

@[expose] public section

/-! Directional derivatives of continuous expectation families, delivered as
Church estimators.

A family `θ ⊢ L : Prob ℝ` has an expectation at every valid parameter. The
request asks for its derivative along every line through every valid parameter.
Satisfaction keeps a total extension of the expectation, its certified agreement
with the source at every valid parameter, a stretch of every line that stays
valid, and the derivative along the line. The finite analogue is
`derivativeFamilyRequest` in RePPL/Inference/ADEV/Requests/Exact.lean.

A derivative at one point depends on the family near that point. Two families
can agree at a point and differ in slope, so the request quantifies over the
valid domain rather than over one parameter. A domain with an isolated point
cannot be satisfied there, because no line stays inside it.

The total extension is bookkeeping. The jet's own value field, extended by zero,
serves in its place (`directionalLaw_iff`), so the request is the finite signed
expectation family qualified by a directional-limit relation that reads the jet
alone (`directionalRequest_eq_qualify`).

The answer qualifies the exact request. Its candidate is one Church estimator
`θ, v ⊢ G : Prob (ℝ × ℝ)`, read as the family of its laws, and the guarantee
`estimatesJet` relates the exact jet to that family: the first coordinate
estimates the expectation and the second the derivative in direction `v`. The
second marginal is directionally unbiased in the sense the RePPL appendix
defines, and the certified mean carries the finite absolute first moment.
Linearity in the direction is a separate fact about the estimator and is not
requested here.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Requests.Directional

open RePPL.Inference.Exact.Requests

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Scalar Ch.Carrier.Space

/-- Church types whose carrier is a real coordinate space: the reals, and
products and tensors of them. A line through a parameter needs this structure. -/
inductive Euclidean : Ty → Type where
  | real : Euclidean (ty% ℝ)
  | product {left right : Ty} : Euclidean left → Euclidean right →
      Euclidean (ty% left × right)
  | tensor (shape : Shape) {element : Ty} : Euclidean element →
      Euclidean (.tensor shape element)

namespace Euclidean

/-- A Euclidean type has a first-order carrier. -/
theorem firstOrder : {ty : Ty} → Euclidean ty → FirstOrder ty
  | _, .real => .real .all
  | _, .product left right => .product left.firstOrder right.firstOrder
  | _, .tensor shape element => .tensor shape element.firstOrder

/-- The line through `point` in `direction`, one real coordinate at a time. -/
noncomputable def line :
    {ty : Ty} → Euclidean ty → ty.denote base → ty.denote base → selection.Carrier → ty.denote base
  | _, .real, point, direction =>
      fun step =>
        Carrier.Stock.Real.realLift (Probability.Analysis.Real.line point.val direction.val step)
  | _, .product left right, point, direction =>
      lineProduct (left.line point.1 direction.1) (right.line point.2 direction.2)
  | _, .tensor _ element, point, direction =>
      fun step index => element.line (point index) (direction index) step

/-- A line passes through its point at step zero. -/
@[trust_claim] theorem line_zero :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      (point direction : ty.denote base) →
      euclidean.line point direction zero = point
  | _, .real, point, direction => Subtype.ext (line_at_zero point.val direction.val)
  | _, .product left right, point, direction => by
      show (left.line point.1 direction.1 zero, right.line point.2 direction.2 zero) = point
      rw [left.line_zero, right.line_zero]
      rfl
  | _, .tensor _ element, point, direction =>
      funext fun index => element.line_zero (point index) (direction index)

/-- Negate a direction coordinate by coordinate. This operation makes no
claim about additivity of a delivered directional estimator. -/
@[trust_claim] noncomputable def negateDirection :
    {ty : Ty} → Euclidean ty → ty.denote base → ty.denote base
  | _, .real, direction => Carrier.Stock.Real.realLift (neg direction.val)
  | _, .product left right, direction =>
      (left.negateDirection direction.1, right.negateDirection direction.2)
  | _, .tensor _ element, direction => fun index => element.negateDirection (direction index)

/-- The opposite direction reflects the parameter line's step. -/
@[trust_claim] theorem line_negateDirection :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      (point direction : ty.denote base) →
      (step : selection.Carrier) →
      euclidean.line point (euclidean.negateDirection direction) step =
        euclidean.line point direction (neg step)
  | _, .real, point, direction, step =>
      Subtype.ext
        (by
          simp only [line, negateDirection, Carrier.Stock.Real.realLift,
            Probability.Analysis.Real.line, neg_mul, mul_neg])
  | _, .product left right, point, direction, step => by
      exact Prod.ext (left.line_negateDirection point.1 direction.1 step)
        (right.line_negateDirection point.2 direction.2 step)
  | _, .tensor _ element, point, direction, step =>
      funext fun index => element.line_negateDirection (point index) (direction index) step

/-- The environment of a family: one parameter. -/
theorem parameter_context {ty : Ty} (euclidean : Euclidean ty) : FirstOrderContext [ty] :=
  ⟨euclidean.firstOrder, True.intro⟩

/-- The environment of an estimator: the direction at the head, the parameter
below it. -/
theorem estimator_context {ty : Ty} (euclidean : Euclidean ty) : FirstOrderContext [ty, ty] :=
  ⟨euclidean.firstOrder, euclidean.parameter_context⟩

/-- The valid parameters, measured as a subspace of the parameter carrier. -/
noncomputable def validSpace {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop) :
    Space { point // valid point } :=
  Space.comap Subtype.val euclidean.firstOrder.space

/-! ### Coordinates -/

/-- The number of real coordinates. -/
def dimension : {ty : Ty} → Euclidean ty → Nat
  | _, .real => 1
  | _, .product left right => left.dimension + right.dimension
  | _, .tensor shape element => FiniteVector.blocksWidth element.dimension (Shape.enumerate shape)

/-- A point's coordinates. A real is one coordinate, a product's components
follow each other, and a tensor's lanes follow each other in enumeration order,
the order every reduction over the tensor reads them in. -/
noncomputable def flatten :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      ty.denote base →
      FiniteVector.carrier euclidean.dimension
  | _, .real, point => fun _ => point.val
  | _, .product left right, point =>
      FiniteVector.pairVector (left.flatten point.1) (right.flatten point.2)
  | _, .tensor shape element, point =>
      FiniteVector.blocksVector (fun index => element.flatten (point index)) (Shape.enumerate shape)

/-- The point with the given coordinates. -/
noncomputable def unflatten :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      FiniteVector.carrier euclidean.dimension →
      ty.denote base
  | _, .real, coordinates => Carrier.Stock.Real.realLift (coordinates ⟨0, Nat.zero_lt_one⟩)
  | _, .product left right, coordinates =>
      (left.unflatten (FiniteVector.leftVector coordinates),
        right.unflatten (FiniteVector.rightVector coordinates))
  | _, .tensor shape element, coordinates =>
      fun index =>
        element.unflatten (FiniteVector.blockAt (Shape.enumerate shape) coordinates index)

/-- A point's coordinates read back to the point. -/
@[trust_claim] theorem unflatten_flatten :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      (point : ty.denote base) →
      euclidean.unflatten (euclidean.flatten point) = point
  | _, .real, _ => rfl
  | _, .product left right, point => by
      show (left.unflatten (FiniteVector.leftVector (FiniteVector.pairVector _ _)),
          right.unflatten (FiniteVector.rightVector (FiniteVector.pairVector _ _))) = point
      rw [FiniteVector.leftVector_pairVector, FiniteVector.rightVector_pairVector,
        left.unflatten_flatten, right.unflatten_flatten]
      rfl
  | _, .tensor shape element, point =>
      funext fun index => by
        show element.unflatten (FiniteVector.blockAt (Shape.enumerate shape)
            (FiniteVector.blocksVector (fun index => element.flatten (point index))
              (Shape.enumerate shape))
            index) = point index
        rw [FiniteVector.blockAt_blocksVector _ _ index (Shape.mem_enumerate shape index),
          element.unflatten_flatten]

/-- The point read from coordinates has those coordinates. -/
@[trust_claim] theorem flatten_unflatten :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      (coordinates : FiniteVector.carrier euclidean.dimension) →
      euclidean.flatten (euclidean.unflatten coordinates) = coordinates
  | _, .real, coordinates =>
      funext fun coordinate =>
        congrArg coordinates (Fin.ext (Nat.lt_one_iff.mp coordinate.isLt).symm)
  | _, .product left right, coordinates => by
      show FiniteVector.pairVector (left.flatten (left.unflatten _))
          (right.flatten (right.unflatten _)) = coordinates
      rw [left.flatten_unflatten, right.flatten_unflatten]
      exact FiniteVector.pairVector_left_right coordinates
  | _, .tensor shape element, coordinates => by
      have lanes : (fun index =>
            element.flatten (element.unflatten
              (FiniteVector.blockAt (Shape.enumerate shape) coordinates index))) =
          FiniteVector.blockAt (Shape.enumerate shape) coordinates := funext fun index =>
        element.flatten_unflatten _
      show FiniteVector.blocksVector
          (fun index =>
            element.flatten
              (element.unflatten (FiniteVector.blockAt (Shape.enumerate shape) coordinates index)))
          (Shape.enumerate shape) = coordinates
      rw [lanes]
      exact FiniteVector.blocksVector_blockAt _ (Syntax.Shape.enumerate_nodup shape) coordinates

/-- A line's coordinates are the line through the point's coordinates in the
direction's. -/
@[trust_claim] theorem flatten_line :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      (point direction : ty.denote base) →
      (step : selection.Carrier) →
      euclidean.flatten (euclidean.line point direction step) =
        FiniteVector.addVector (euclidean.flatten point)
          (FiniteVector.scaleVector step (euclidean.flatten direction))
  | _, .real, point, direction, step =>
      funext fun _ => by
        show add point.val (mul direction.val step) = add point.val (mul step direction.val)
        rw [mul_comm]
  | _, .product left right, point, direction, step => by
      show FiniteVector.pairVector (left.flatten (left.line point.1 direction.1 step))
          (right.flatten (right.line point.2 direction.2 step)) =
        FiniteVector.addVector (FiniteVector.pairVector _ _)
          (FiniteVector.scaleVector step (FiniteVector.pairVector _ _))
      rw [left.flatten_line, right.flatten_line, FiniteVector.pairVector_scaleVector,
        FiniteVector.pairVector_addVector]
  | _, .tensor shape element, point, direction, step => by
      show FiniteVector.blocksVector
          (fun index => element.flatten (element.line (point index) (direction index) step))
          (Shape.enumerate shape) =
        FiniteVector.addVector (FiniteVector.blocksVector _ _)
          (FiniteVector.scaleVector step (FiniteVector.blocksVector _ _))
      rw [FiniteVector.blocksVector_scaleVector, FiniteVector.blocksVector_addVector]
      exact FiniteVector.blocksVector_congr _ fun index _ =>
        element.flatten_line (point index) (direction index) step

/-- Reading a point's coordinates is measurable. -/
@[trust_claim] theorem flatten_measurable :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      MeasurableMap euclidean.firstOrder.space (FiniteVector.vectorBorel euclidean.dimension)
        euclidean.flatten
  | _, .real => Space.pi_measurable fun _ => real_inclusion_measurable .all
  | _, .product left right =>
      MeasurableMap.comp (FiniteVector.pairVector_measurable left.dimension right.dimension)
        (Space.pair_measurable
          (MeasurableMap.comp left.flatten_measurable (Space.first_measurable _ _))
          (MeasurableMap.comp right.flatten_measurable (Space.second_measurable _ _)))
  | _, .tensor shape element =>
      FiniteVector.blocksVector_measurable
        (fun index =>
          MeasurableMap.comp element.flatten_measurable
            (Space.coordinate_measurable (fun _ : Shape.Index shape => element.firstOrder.space)
              index))
        _

/-- Reading a point from coordinates is measurable. -/
@[trust_claim] theorem unflatten_measurable :
    {ty : Ty} →
      (euclidean : Euclidean ty) →
      MeasurableMap (FiniteVector.vectorBorel euclidean.dimension) euclidean.firstOrder.space
        euclidean.unflatten
  | _, .real =>
      MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
        (Space.coordinate_measurable (fun _ : Fin 1 => borel) ⟨0, Nat.zero_lt_one⟩)
  | _, .product left right =>
      Space.pair_measurable
        (MeasurableMap.comp left.unflatten_measurable
          (FiniteVector.leftVector_measurable left.dimension right.dimension))
        (MeasurableMap.comp right.unflatten_measurable
          (FiniteVector.rightVector_measurable left.dimension right.dimension))
  | _, .tensor shape element =>
      Space.pi_measurable fun index =>
        MeasurableMap.comp element.unflatten_measurable
          (FiniteVector.blockAt_measurable index (Shape.enumerate shape))

end Euclidean

/-- A valid parameter enters the family's environment as its only variable. -/
def encodeParameter {ty : Ty} (valid : ty.denote base → Prop) :
    { point // valid point } → Env base [ty] :=
  fun point => (point.val, ())

@[trust_claim] theorem encodeParameter_measurable {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) :
    MeasurableMap (euclidean.validSpace valid) euclidean.parameter_context.space
      (encodeParameter valid) :=
  Space.pair_measurable (Space.comap_map Subtype.val euclidean.firstOrder.space)
    (MeasurableMap.constant _ _ ())

/-- Every line through `point` stays valid for a positive stretch on both sides.
A derivative along the line reads the family only there. -/
def DirectionalNeighborhood {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (point : ty.denote base) : Prop :=
  ∀ direction : ty.denote base, NearZero fun step => valid (euclidean.line point direction step)

/-- A step times a fixed factor stays below a positive radius for a while. -/
private theorem nearZero_mul (factor : selection.Carrier) {radius : selection.Carrier}
    (positive : lt zero radius) : NearZero fun step => lt (abs (mul step factor)) radius := by
  obtain ⟨small, smallPositive, close⟩ := hasDerivative_continuous
    (hasDerivative_smul factor (hasDerivative_identity zero)) radius positive
  refine ⟨small, smallPositive, fun step bound => ?_⟩
  show lt (abs (mul step factor)) radius
  by_cases atZero : step = zero
  · rw [atZero, zero_mul, abs_zero]
    exact positive
  · have reading : lt (abs (sub (mul factor (add zero step)) (mul factor zero))) radius :=
      close step atZero bound
    rwa [add_comm zero step, add_zero, mul_zero, sub_zero, mul_comm] at reading

namespace DirectionalNeighborhood

variable {ty : Ty} {euclidean : Euclidean ty}

/-- A point whose coordinates have a ball of positive radius around them, every
point of which is valid, has every line through it valid for a while. The
converse does not hold: a domain can hold a stretch of every line through a
point and no ball around it. -/
@[trust_claim] theorem of_ball {valid : ty.denote base → Prop} {point : ty.denote base}
    {radius : selection.Carrier} (positive : lt zero radius)
    (inside : ∀ coordinates,
      FiniteVector.ball (euclidean.flatten point) radius coordinates →
        valid (euclidean.unflatten coordinates)) :
    DirectionalNeighborhood euclidean valid point := by
  intro direction
  refine (NearZero.forall_fin fun coordinate =>
      nearZero_mul (euclidean.flatten direction coordinate) positive).mono
    fun step small => ?_
  rw [← euclidean.unflatten_flatten (euclidean.line point direction step), euclidean.flatten_line]
  refine inside _ fun coordinate => ?_
  show lt
    (abs (sub
      (add (euclidean.flatten point coordinate) (mul step (euclidean.flatten direction coordinate)))
      (euclidean.flatten point coordinate)))
    radius
  rw [add_sub_self]
  exact small coordinate

/-- A function positive at a point stays positive along every line through it
for a while, when it is continuous along each of those lines. -/
@[trust_claim] theorem of_positive (function : ty.denote base → selection.Carrier)
    {point : ty.denote base}
    (continuous : ∀ direction : ty.denote base,
      Approaches (fun step => function (euclidean.line point direction step)) (function point))
    (positive : lt zero (function point)) :
    DirectionalNeighborhood euclidean (fun parameter => lt zero (function parameter)) point := by
  intro direction
  obtain ⟨radius, radiusPositive, close⟩ := continuous direction (function point) positive
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show lt zero (function (euclidean.line point direction step))
  by_cases atZero : step = zero
  · rw [atZero, euclidean.line_zero]
    exact positive
  · have shifted := add_lt_add_right (function point) (abs_lt.mp (close step atZero small)).1
    rwa [add_comm (neg (function point)), add_neg, sub_add_cancel] at shifted

/-- A function positive at a point and differentiable along every line through
it stays positive along each line for a while. -/
@[trust_claim] theorem of_differentiable (function : ty.denote base → selection.Carrier)
    {point : ty.denote base}
    (differentiable : ∀ direction : ty.denote base,
      ∃ slope : selection.Carrier,
        HasDirectionalDerivative function (euclidean.line point direction) slope)
    (positive : lt zero (function point)) :
    DirectionalNeighborhood euclidean (fun parameter => lt zero (function parameter)) point := by
  refine of_positive function (fun direction => ?_) positive
  obtain ⟨_, derivative⟩ := differentiable direction
  have continuous := hasDerivative_continuous derivative
  rw [euclidean.line_zero] at continuous
  refine approaches_congr_near one_positive (fun displacement _ _ => ?_) continuous
  show function (euclidean.line point direction (add zero displacement)) = _
  rw [add_comm zero displacement, add_zero]

/-- Every line through a positive real stays positive for a while. -/
@[trust_claim] theorem positive {point : base.Refined .all} (positive : lt zero point.val) :
    DirectionalNeighborhood Euclidean.real (fun parameter => lt zero parameter.val) point :=
  of_differentiable (euclidean := .real) (fun parameter => parameter.val)
    (fun direction =>
      ⟨_,
        hasDerivative_add (hasDerivative_const point.val zero)
          (hasDerivative_smul direction.val (hasDerivative_identity zero))⟩)
    positive

/-- A neighborhood of the first coordinate is one of the pair. -/
@[trust_claim] theorem left {left right : Ty} {leftEuclidean : Euclidean left}
    {rightEuclidean : Euclidean right} {valid : left.denote base → Prop}
    {point : left.denote base × right.denote base}
    (neighborhood : DirectionalNeighborhood leftEuclidean valid point.1) :
    DirectionalNeighborhood (.product leftEuclidean rightEuclidean)
      (fun parameter => valid parameter.1) point :=
  fun direction => neighborhood direction.1

/-- A neighborhood of the second coordinate is one of the pair. -/
@[trust_claim] theorem right {left right : Ty} {leftEuclidean : Euclidean left}
    {rightEuclidean : Euclidean right} {valid : right.denote base → Prop}
    {point : left.denote base × right.denote base}
    (neighborhood : DirectionalNeighborhood rightEuclidean valid point.2) :
    DirectionalNeighborhood (.product leftEuclidean rightEuclidean)
      (fun parameter => valid parameter.2) point :=
  fun direction => neighborhood direction.2

/-- Two neighborhoods of a point meet in one: take the smaller stretch. -/
@[trust_claim] theorem and {first second : ty.denote base → Prop} {point : ty.denote base}
    (left : DirectionalNeighborhood euclidean first point)
    (right : DirectionalNeighborhood euclidean second point) :
    DirectionalNeighborhood euclidean (fun parameter => first parameter ∧ second parameter) point :=
  fun direction => (left direction).and (right direction)

/-- Every line through a valid parameter stays valid when every parameter is. -/
@[trust_claim] theorem of_forall {valid : ty.denote base → Prop}
    (everywhere : ∀ point, valid point) :
    ∀ point : { point // valid point }, DirectionalNeighborhood euclidean valid point.val :=
  fun _ _ => NearZero.of_forall fun _ => everywhere _

/-- Two total functions that agree at every valid parameter have the same
derivative along every line that stays valid near zero. -/
@[trust_claim] theorem hasDirectionalDerivative_congr {valid : ty.denote base → Prop}
    {point direction : ty.denote base}
    (neighborhood : DirectionalNeighborhood euclidean valid point)
    {function other : ty.denote base → selection.Carrier} {slope : selection.Carrier}
    (agree : ∀ inside : { point // valid point }, function inside.val = other inside.val)
    (derivative : HasDirectionalDerivative function (euclidean.line point direction) slope) :
    HasDirectionalDerivative other (euclidean.line point direction) slope :=
  HasDerivative.congr_near_zero ((neighborhood direction).mono fun _ inside => agree ⟨_, inside⟩)
    derivative

end DirectionalNeighborhood

/-- A primal value and a directional derivative at every valid parameter. -/
structure DirectionalJet {ty : Ty} (valid : ty.denote base → Prop) : Type where
  value : { point // valid point } → selection.Carrier
  derivative : { point // valid point } → ty.denote base → selection.Carrier

/-- Semantic satisfaction predicate for exact directional derivatives of a
real-valued expectation family: asserts the existence of a total expectation
extension agreeing with `HasRealIntegral` of `kernel` at every `valid`
parameter, together with a valid directional neighborhood and matching
directional derivative `jet.derivative point direction` along every direction.

Requires finiteness of signed expectations at every valid point and
differentiability along every line staying within `valid` near zero. Isolated
valid points cannot satisfy `DirectionalNeighborhood`.

Underlying satisfaction relation of `DirectionalAnswer`, discharged by ADEV
differentiation rules rather than invoked directly in surface `request` scripts. -/
@[api requests]
def DirectionalLaw {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (kernel : Kernel (euclidean.validSpace valid) (realSpace .all)) (jet : DirectionalJet valid) :
    Prop :=
  ∃ expectation : ty.denote base → selection.Carrier,
    (∀ point : { point // valid point },
        HasRealIntegral (kernel point) (fun sample => sample.val) (expectation point.val)) ∧
      ∀ point : { point // valid point },
        jet.value point = expectation point.val ∧
          DirectionalNeighborhood euclidean valid point.val ∧
          ∀ direction : ty.denote base,
            HasDirectionalDerivative expectation (euclidean.line point.val direction)
              (jet.derivative point direction)

/-- Directional derivatives of an expectation family, delivered through a
caller-chosen interface. -/
@[implicit_reducible, trust_claim] def directionalRequest {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) (delivery : Core.Request.Interface (DirectionalJet valid)) :
    Core.Request (Kernel (euclidean.validSpace valid) (realSpace .all)) :=
  Core.Request.request delivery fun kernel jet => DirectionalLaw euclidean valid kernel jet

/-- The pair carrier of an estimator's output. -/
theorem pair_type : FirstOrder (ty% ℝ × ℝ) := .product (.real .all) (.real .all)

/-- The laws of an estimator over value and slope pairs, at every valid
parameter and every direction. -/
abbrev EstimatorFamily {ty : Ty} (valid : ty.denote base → Prop) : Type :=
  { point // valid point } → ty.denote base → Measure pair_type.space

/-- An estimator family estimates a jet: at every valid parameter and every
direction, its first coordinate's mean is the value and its second's the
directional derivative. -/
def estimatesJet {ty : Ty} {valid : ty.denote base → Prop} :
    Core.Guarantee (DirectionalJet valid) (EstimatorFamily valid) :=
  fun jet family =>
    ∀ (point : { point // valid point }) (direction : ty.denote base),
      Probability.Inference.Derivative.Continuous.Estimates (family point direction)
        (fun pair => pair.1.val) (fun pair => pair.2.val) (jet.value point)
        (jet.derivative point direction)

/-- Delivery as one Church estimator `θ, v ⊢ G : Prob (ℝ × ℝ)`, which realizes
the family of its laws at every valid parameter and every direction. -/
@[implicit_reducible, trust_claim] def churchDirectionalFamily {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) : Core.Request.Interface (EstimatorFamily valid) where
  Exhibit := [ty, ty] ⊢ Prob (ℝ × ℝ)
  realizes program family :=
    ∃ interpretation : FirstOrderInterpretation euclidean.estimator_context pair_type program,
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        (interpretation).kernel (direction, point.val, ()) = family point direction

/-- Answer type alias for an unbiased stochastic directional-derivative
estimator (ADEV) of a real-valued λCh program `program : Code [ty] grade ℝ`
over Euclidean parameter space `euclidean` and validity domain `valid`.
Delivers normalized `Prob` λCh code `[ty, ty] ⊢ Prob (ℝ × ℝ)` taking `(θ, v)`
and returning a `(primal, slope)` pair.

Discharges safe denotation of `program`, `DirectionalLaw` (existence of finite
expectations and directional derivatives on valid neighborhoods), and
unbiasedness of the delivered estimator's primal and directional-slope
coordinates at every valid parameter and direction.

Written directly as the goal type of ADEV `request` or `def` declarations
(using `Euclidean` and `valid` domain predicates), with executable code
extracted via `answer.impl` or `#deliver`. -/
@[api requests]
abbrev DirectionalAnswer {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify (directionalRequest euclidean valid (semanticValue _))
        (churchDirectionalFamily euclidean valid) estimatesJet).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context (.real .all)
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)))
    program

/-- Package the source interpretation, the directional law of its kernel, and an
estimator whose laws estimate the jet. -/
@[trust_claim] noncomputable def directionalAnswer {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : DirectionalJet valid}
    (law : DirectionalLaw euclidean valid
      ((interpretation).kernel.precomp (encodeParameter valid)
        (encodeParameter_measurable euclidean valid))
      jet)
    (estimator : [ty, ty] ⊢ Prob (ℝ × ℝ))
    (estimatorInterpretation : FirstOrderInterpretation euclidean.estimator_context pair_type
      estimator)
    (estimates : estimatesJet jet fun point direction =>
      (estimatorInterpretation).kernel (direction, point.val, ())) :
    DirectionalAnswer euclidean valid program where
  exhibit := estimator
  holds := Exact.Plan.law_view_of interpretation
    ⟨_, ⟨jet, law, estimates⟩, estimatorInterpretation, fun _ _ => rfl⟩

namespace DirectionalLaw

variable {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
  {kernel : Kernel (euclidean.validSpace valid) (realSpace .all)} {jet : DirectionalJet valid}

/-- The delivered value is every certified expectation of the kernel. -/
@[trust_claim] theorem value_eq (law : DirectionalLaw euclidean valid kernel jet)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample.val) (expectation point.val))
    (point : { point // valid point }) : jet.value point = expectation point.val := by
  rcases law with ⟨chosen, chosenLaw, pointwise⟩
  exact (pointwise point).1.trans ((chosenLaw point).unique (agreement point))

/-- The delivered derivative is the derivative, along each line, of every total
function that agrees with the kernel's certified expectations. Agreement at the
point alone would not do: the line leaves the point at once, and the directional
neighborhood keeps it where the two functions still agree. -/
@[trust_claim] theorem hasDirectionalDerivative (law : DirectionalLaw euclidean valid kernel jet)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample.val) (expectation point.val))
    (point : { point // valid point }) (direction : ty.denote base) :
    HasDirectionalDerivative expectation (euclidean.line point.val direction)
      (jet.derivative point direction) := by
  rcases law with ⟨chosen, chosenLaw, pointwise⟩
  exact (pointwise point).2.1.hasDirectionalDerivative_congr
    (fun next => (chosenLaw next).unique (agreement next)) ((pointwise point).2.2 direction)

end DirectionalLaw

/-! ### The jet as a qualified expectation family

The jet law asks for a total expectation only to differentiate it. The jet's own
value field, extended by zero off the valid parameters, serves as that
expectation, so the law splits into the finite signed expectation family and a
directional-limit relation that reads the jet alone. -/

/-- The finite signed expectation family: the integral of the identity at every
valid parameter, delivered as a function on the valid parameters. -/
@[implicit_reducible] noncomputable def expectationRequest {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) :
    Core.Request (Kernel (euclidean.validSpace valid) (realSpace .all)) :=
  realIntegralRequest (semanticValue ({ point // valid point } → selection.Carrier)) fun _ sample =>
    sample.val

namespace DirectionalJet

variable {ty : Ty} {valid : ty.denote base → Prop}

/-- The value field, extended by zero off the valid parameters. -/
noncomputable def extension (jet : DirectionalJet valid) (point : ty.denote base) :
    selection.Carrier :=
  open Classical in if inside : valid point then jet.value ⟨point, inside⟩ else zero

/-- The extension is the value field at every valid parameter. -/
@[trust_claim] theorem extension_valid (jet : DirectionalJet valid)
    (point : { point // valid point }) : jet.extension point.val = jet.value point :=
  dite_eq_left point.property

end DirectionalJet

/-- A jet is a directional limit when every line through a valid parameter
stays valid near zero, and along it the extended value field has the jet's
derivative. The relation reads the jet alone, never a kernel. -/
def IsDirectionalLimit {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (jet : DirectionalJet valid) : Prop :=
  ∀ point : { point // valid point },
    DirectionalNeighborhood euclidean valid point.val ∧
      ∀ direction : ty.denote base,
        HasDirectionalDerivative jet.extension (euclidean.line point.val direction)
          (jet.derivative point direction)

/-- The directional-limit qualification: the jet's values are the expectation
family, and the jet is a directional limit. -/
def directionalLimit {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop) :
    Core.Guarantee ({ point // valid point } → selection.Carrier) (DirectionalJet valid) :=
  fun values jet => values = jet.value ∧ IsDirectionalLimit euclidean valid jet

/-- The jet law holds exactly when the jet's values are the source expectations
and the jet is a directional limit. A total expectation and the extended value
field agree on the valid parameters, so each carries the other's derivatives. -/
@[trust_claim] theorem directionalLaw_iff {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} {kernel : Kernel (euclidean.validSpace valid) (realSpace .all)}
    {jet : DirectionalJet valid} :
    DirectionalLaw euclidean valid kernel jet ↔
      (∀ point : { point // valid point },
          HasRealIntegral (kernel point) (fun sample => sample.val) (jet.value point)) ∧
        IsDirectionalLimit euclidean valid jet := by
  constructor
  · rintro ⟨expectation, integral, pointwise⟩
    refine ⟨fun point => (pointwise point).1 ▸ integral point,
      fun point => ⟨(pointwise point).2.1, fun direction => ?_⟩⟩
    exact (pointwise point).2.1.hasDirectionalDerivative_congr
      (fun next => (pointwise next).1.symm.trans (jet.extension_valid next).symm)
      ((pointwise point).2.2 direction)
  · rintro ⟨integral, limit⟩
    exact ⟨jet.extension, fun point => (jet.extension_valid point).symm ▸ integral point,
      fun point => ⟨(jet.extension_valid point).symm, limit point⟩⟩

/-- The jet request is the expectation family qualified by the directional
limit, at the jet's own delivery interface. -/
@[trust_claim] theorem directionalRequest_eq_qualify {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) (delivery : Core.Request.Interface (DirectionalJet valid)) :
    directionalRequest euclidean valid delivery =
      Core.Guarantee.qualify (expectationRequest euclidean valid) delivery
        (directionalLimit euclidean valid) :=
  Core.Request.eq_of_sat_iff fun _ jet =>
    directionalLaw_iff.trans ⟨fun ⟨integral, limit⟩ => ⟨jet.value, integral, rfl, limit⟩,
      fun ⟨_, integral, same, limit⟩ => ⟨same ▸ integral, limit⟩⟩

namespace DirectionalAnswer

variable {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop} {grade : Grade}
  {program : Code [ty] grade (ty% ℝ)}

/-- Some exact jet of an answer's target is estimated by its estimator's laws. -/
@[trust_claim] theorem qualified (answer : DirectionalAnswer euclidean valid program) :
    ∃ jet : DirectionalJet valid,
      DirectionalLaw euclidean valid
          (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context (.real .all)
            (encodeParameter valid) (encodeParameter_measurable euclidean valid) answer.target)
          jet ∧ estimatesJet jet answer.witness :=
  (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction

/-- The exact jet an answer's estimator estimates. -/
noncomputable def jet (answer : DirectionalAnswer euclidean valid program) : DirectionalJet valid :=
  Classical.choose answer.qualified

/-- The jet is the directional law of the answer's target. -/
@[trust_claim] theorem law (answer : DirectionalAnswer euclidean valid program) :
    DirectionalLaw euclidean valid
      (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context (.real .all)
        (encodeParameter valid) (encodeParameter_measurable euclidean valid) answer.target)
      answer.jet :=
  (Classical.choose_spec answer.qualified).1

/-- The estimator's laws estimate the jet. -/
@[trust_claim] theorem estimates (answer : DirectionalAnswer euclidean valid program) :
    estimatesJet answer.jet answer.witness :=
  (Classical.choose_spec answer.qualified).2

/-- An answer's target is the source kernel read at the encoded parameter. -/
@[trust_claim] theorem target_apply (answer : DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (point : { point // valid point }) :
    Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context (.real .all)
        (encodeParameter valid) (encodeParameter_measurable euclidean valid) answer.target point =
      (interpretation).kernel (point.val, ()) :=
  Exact.Plan.law_target_reading_apply answer interpretation point

/-- The delivered derivative is the derivative, along each line, of every
extension of the source expectations. -/
@[trust_claim] theorem correct (answer : DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral ((interpretation).kernel (point.val, ())) (fun sample => sample.val)
        (expectation point.val))
    (point : { point // valid point }) (direction : ty.denote base) :
    HasDirectionalDerivative expectation (euclidean.line point.val direction)
      (answer.jet.derivative point direction) :=
  answer.law.hasDirectionalDerivative expectation
    (fun next => (answer.target_apply interpretation next) ▸ agreement next) point direction

/-- The delivered value is the certified source expectation. -/
@[trust_claim] theorem value_correct (answer : DirectionalAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral ((interpretation).kernel (point.val, ())) (fun sample => sample.val)
        (expectation point.val))
    (point : { point // valid point }) : answer.jet.value point = expectation point.val :=
  answer.law.value_eq expectation
    (fun next => (answer.target_apply interpretation next) ▸ agreement next) point

/-- Two answers for the same source deliver the same jet, whatever their
estimators. -/
@[trust_claim] theorem unique (left right : DirectionalAnswer euclidean valid program)
    (point : { point // valid point }) (direction : ty.denote base) :
    left.jet.value point = right.jet.value point ∧
      left.jet.derivative point direction = right.jet.derivative point direction := by
  rcases right.law with ⟨chosen, chosenLaw, pointwise⟩
  have agreement : ∀ next : { point // valid point },
      HasRealIntegral
        (Exact.Plan.familyView (euclidean.validSpace valid) euclidean.parameter_context (.real .all)
          (encodeParameter valid) (encodeParameter_measurable euclidean valid) left.target next)
        (fun sample => sample.val) (chosen next.val) := by
    intro next
    rw [Core.Answer.target_eq left right]
    exact chosenLaw next
  refine ⟨(left.law.value_eq chosen agreement point).trans (pointwise point).1.symm, ?_⟩
  exact HasDerivative.unique (left.law.hasDirectionalDerivative chosen agreement point direction)
    ((pointwise point).2.2 direction)

/-- The delivered estimator's second marginal is directionally unbiased for the
delivered derivative, as the RePPL appendix defines the relation, under every
interpretation of the estimator. -/
@[trust_claim] theorem directionallyUnbiased (answer : DirectionalAnswer euclidean valid program)
    (estimator : FirstOrderInterpretation euclidean.estimator_context pair_type answer.exhibit)
    (point : { point // valid point }) :
    Probability.Inference.Derivative.Continuous.DirectionallyUnbiased (answer.jet.derivative point)
      (fun direction =>
        ((estimator).kernel (direction, point.val, ())).map (fun pair => pair.2.val)
          (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _))) := by
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : (chosen).kernel = (estimator).kernel := rfl
  rw [← same]
  intro direction
  show HasRealIntegral (((chosen).kernel (direction, point.val, ())).map _ _) _ _
  rw [laws point direction]
  exact Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
    (MeasurableMap.identity borel) (answer.estimates point direction).tangentMean

/-- The delivered estimator's first coordinate estimates the source expectation,
under every interpretation of the estimator. -/
@[trust_claim] theorem primal (answer : DirectionalAnswer euclidean valid program)
    (estimator : FirstOrderInterpretation euclidean.estimator_context pair_type answer.exhibit)
    (point : { point // valid point }) (direction : ty.denote base) :
    HasRealIntegral ((estimator).kernel (direction, point.val, ())) (fun pair => pair.1.val)
      (answer.jet.value point) := by
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : (chosen).kernel = (estimator).kernel := rfl
  rw [← same, laws point direction]
  exact (answer.estimates point direction).primalMean

end DirectionalAnswer

request_reading {
  key := ``directionalRequest
  answer := ``DirectionalAnswer
  constant := ``DirectionalAnswer
  guarantee? := some ``estimatesJet
  programs := #[`program]
  explanation := "Unbiased stochastic directional-derivative estimator (ADEV) delivering primal and tangent-slope pairs for differentiable expectation objectives."
  reading := {
    noun := "an unbiased directional-derivative estimator for `{program}`"
    run := "each run takes a parameter `θ` and tangent direction `v` and returns a value and slope estimate"
    returns := "a pair `(primal, slope) : ℝ × ℝ`, given `(θ, v)`"
    gloss := "For each valid parameter θ and tangent direction v, the expected value of \
      `{program}` is differentiable along the line through θ in direction v. Averaging the \
      first coordinate of `{answer}` estimates that expectation unbiasedly, and averaging the \
      second coordinate estimates its exact directional derivative for stochastic optimization." } }

end RePPL.Inference.ADEV.Requests.Directional
