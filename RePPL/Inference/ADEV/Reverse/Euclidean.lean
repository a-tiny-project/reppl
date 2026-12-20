module

public import RePPL.Inference.ADEV.Requests.Directional
public import RePPL.Inference.ADEV.Requests.Parameters
public import RePPL.Inference.ADEV.Reverse.Interface
meta import Trust.Claim

@[expose] public section

/-! The fibers of a Euclidean parameter, in its coordinates.

A Euclidean type is built from reals by products and tensors, so its fiber at
every point is the type's own values: `toFiber` and `ofFiber` are inverse, one
real coordinate at a time. The chart at a point sends a direction to the
coordinates `Euclidean.flatten` gives it. It is linear, it sends a value read
as a direction to that value's coordinates, and under it the pairing of a
covector with a tangent is the sum of their coordinate products. That sum runs
over the coordinates in the order `flatten` lays them out, a tensor's lanes in
enumeration order.

An encoding is covector-shaped when a covector at its carrier has the
estimator's direction type. That is agreement of types and nothing more. An
encoding's direction map can be any function, so the shape does not make
pairing a covector with an encoded direction a derivative along the ambient
line. The identity and positive encodings move a direction unchanged, and for
them the pairing with an encoded direction is the coordinate pairing with the
ambient one. A product of encodings is covector-shaped when its components
are, and nothing here states its pairing law.
-/

set_option autoImplicit false

namespace RePPL.Inference.Continuous

open Probability.Measure Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind (lt zero selection)
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.ADEV.Reverse.Interface

namespace Euclidean

variable {ty : Ty}

/-- A Euclidean type is built from reals by products and tensors. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.reals :
    {ty : Ty} → ADEV.Requests.Directional.Euclidean ty → Reals ty
  | _, .real => .real
  | _, .product left right => .product left.reals right.reals
  | _, .tensor shape element => .tensor shape element.reals

/-- A value read as a direction at `point`, one real coordinate at a time. -/
def _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.toFiber :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      ty.denote base →
      Fiber ty point
  | _, .real, _, value => value
  | _, .product left right, point, value =>
      (left.toFiber point.1 value.1, right.toFiber point.2 value.2)
  | _, .tensor _ element, point, value => fun index => element.toFiber (point index) (value index)

/-- A direction at `point` read as a value. -/
def _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.ofFiber :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      Fiber ty point →
      ty.denote base
  | _, .real, _, fiber => fiber
  | _, .product left right, point, fiber =>
      (left.ofFiber point.1 fiber.1, right.ofFiber point.2 fiber.2)
  | _, .tensor _ element, point, fiber => fun index => element.ofFiber (point index) (fiber index)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.ofFiber_toFiber :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point value : ty.denote base) →
      euclidean.ofFiber point (euclidean.toFiber point value) = value
  | _, .real, _, _ => rfl
  | _, .product left right, point, value => by
      show (left.ofFiber point.1 (left.toFiber point.1 value.1),
          right.ofFiber point.2 (right.toFiber point.2 value.2)) = value
      rw [left.ofFiber_toFiber, right.ofFiber_toFiber]
      rfl
  | _, .tensor _ element, point, value =>
      funext fun index => element.ofFiber_toFiber (point index) (value index)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.toFiber_ofFiber :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      (fiber : Fiber ty point) →
      euclidean.toFiber point (euclidean.ofFiber point fiber) = fiber
  | _, .real, _, _ => rfl
  | _, .product left right, point, fiber => by
      show (left.toFiber point.1 (left.ofFiber point.1 fiber.1),
          right.toFiber point.2 (right.ofFiber point.2 fiber.2)) = fiber
      rw [left.toFiber_ofFiber, right.toFiber_ofFiber]
      rfl
  | _, .tensor _ element, point, fiber =>
      funext fun index => element.toFiber_ofFiber (point index) (fiber index)

/-- A direction's coordinates. -/
noncomputable def _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.chart
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (point : ty.denote base)
    (fiber : Fiber ty point) : FiniteVector.carrier euclidean.dimension :=
  euclidean.flatten (euclidean.ofFiber point fiber)

/-- A value read as a direction has the value's coordinates. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.chart_toFiber
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (point direction : ty.denote base) :
    euclidean.chart point (euclidean.toFiber point direction) = euclidean.flatten direction :=
  congrArg euclidean.flatten (euclidean.ofFiber_toFiber point direction)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.chart_add :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      (left right : Fiber ty point) →
      euclidean.chart point (Fiber.add left right) =
        FiniteVector.addVector (euclidean.chart point left) (euclidean.chart point right)
  | _, .real, _, _, _ => rfl
  | _, .product leftSpace rightSpace, point, left, right => by
      show FiniteVector.pairVector (leftSpace.chart point.1 (Fiber.add left.1 right.1))
          (rightSpace.chart point.2 (Fiber.add left.2 right.2)) =
        FiniteVector.addVector
          (FiniteVector.pairVector (leftSpace.chart point.1 left.1)
            (rightSpace.chart point.2 left.2))
          (FiniteVector.pairVector (leftSpace.chart point.1 right.1)
            (rightSpace.chart point.2 right.2))
      rw [leftSpace.chart_add, rightSpace.chart_add, FiniteVector.pairVector_addVector]
  | _, .tensor shape element, point, left, right => by
      show FiniteVector.blocksVector
          (fun index => element.chart (point index) (Fiber.add (left index) (right index)))
          (Shape.enumerate shape) =
        FiniteVector.addVector
          (FiniteVector.blocksVector (fun index => element.chart (point index) (left index))
            (Shape.enumerate shape))
          (FiniteVector.blocksVector (fun index => element.chart (point index) (right index))
            (Shape.enumerate shape))
      rw [FiniteVector.blocksVector_addVector]
      exact FiniteVector.blocksVector_congr _ fun index _ =>
        element.chart_add (point index) (left index) (right index)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.chart_scale :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      (factor : base.real) →
      (fiber : Fiber ty point) →
      euclidean.chart point (Fiber.scale factor fiber) =
        FiniteVector.scaleVector factor (euclidean.chart point fiber)
  | _, .real, _, _, _ => rfl
  | _, .product left right, point, factor, fiber => by
      show FiniteVector.pairVector (left.chart point.1 (Fiber.scale factor fiber.1))
          (right.chart point.2 (Fiber.scale factor fiber.2)) =
        FiniteVector.scaleVector factor
          (FiniteVector.pairVector (left.chart point.1 fiber.1) (right.chart point.2 fiber.2))
      rw [left.chart_scale, right.chart_scale, FiniteVector.pairVector_scaleVector]
  | _, .tensor shape element, point, factor, fiber => by
      show FiniteVector.blocksVector
          (fun index => element.chart (point index) (Fiber.scale factor (fiber index)))
          (Shape.enumerate shape) =
        FiniteVector.scaleVector factor
          (FiniteVector.blocksVector (fun index => element.chart (point index) (fiber index))
            (Shape.enumerate shape))
      rw [FiniteVector.blocksVector_scaleVector]
      exact FiniteVector.blocksVector_congr _ fun index _ =>
        element.chart_scale (point index) factor (fiber index)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.chart_zero
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (point : ty.denote base) :
    euclidean.chart point (Fiber.zero ty point) = FiniteVector.zeroVector euclidean.dimension := by
  rw [← Fiber.zero_scale (Fiber.zero ty point), euclidean.chart_scale]
  funext coordinate
  exact Dedekind.zero_mul _

/-- The pairing of a covector with a tangent is the sum of their coordinate
products. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.pairing_chart :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point : ty.denote base) →
      (cotangent : Cotangent ty point) →
      (tangent : Tangent ty point) →
      pairing cotangent tangent =
        FiniteVector.dotVector (euclidean.chart point cotangent) (euclidean.chart point tangent)
  | _, .real, _, cotangent, tangent => by
      show Dedekind.mul cotangent.val tangent.val =
        Dedekind.add Dedekind.zero (Dedekind.mul cotangent.val tangent.val)
      rw [Dedekind.add_comm, Dedekind.add_zero]
  | _, .product left right, point, cotangent, tangent => by
      show Dedekind.add (pairing cotangent.1 tangent.1) (pairing cotangent.2 tangent.2) =
        FiniteVector.dotVector
          (FiniteVector.pairVector (left.chart point.1 cotangent.1)
            (right.chart point.2 cotangent.2))
          (FiniteVector.pairVector (left.chart point.1 tangent.1) (right.chart point.2 tangent.2))
      rw [FiniteVector.dotVector_pairVector, ← left.pairing_chart, ← right.pairing_chart]
  | _, .tensor shape element, point, cotangent, tangent => by
      have lanes : (fun index => pairing (cotangent index) (tangent index)) =
          fun index =>
            FiniteVector.dotVector (element.chart (point index) (cotangent index))
              (element.chart (point index) (tangent index)) := funext fun index =>
        element.pairing_chart (point index) (cotangent index) (tangent index)
      show Shape.fold Dedekind.add Dedekind.zero
          (fun index => pairing (cotangent index) (tangent index)) =
        FiniteVector.dotVector
          (FiniteVector.blocksVector (fun index => element.chart (point index) (cotangent index))
            (Shape.enumerate shape))
          (FiniteVector.blocksVector (fun index => element.chart (point index) (tangent index))
            (Shape.enumerate shape))
      rw [FiniteVector.dotVector_blocksVector, lanes]
      rfl

end Euclidean

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : ADEV.Requests.Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

/-- A covector at the encoded parameter has the estimator's direction type.
This is agreement of types only: it does not say that the encoding's
direction map moves a direction the way its point map moves the parameter. -/
def _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.CovectorShaped
    (_encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent) :
    Prop :=
  fiberTy carrier = tangent

@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.identity_covectorShaped
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop) :
    (ADEV.Requests.Parameters.identityEncoding euclidean valid).CovectorShaped :=
  fiberTy_of_reals euclidean.reals

/-- A covector over a positive carrier is real, as its direction is. -/
@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.positive_covectorShaped :
    ADEV.Requests.Parameters.positiveEncoding.CovectorShaped :=
  rfl

@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.product_covectorShaped
    {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
    {leftEuclidean : ADEV.Requests.Directional.Euclidean leftTy}
    {rightEuclidean : ADEV.Requests.Directional.Euclidean rightTy}
    {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}
    {left : ADEV.Requests.Parameters.ParameterEncoding leftEuclidean leftValid leftCarrier
      leftTangent}
    {right : ADEV.Requests.Parameters.ParameterEncoding rightEuclidean rightValid rightCarrier
      rightTangent}
    (leftShaped : left.CovectorShaped) (rightShaped : right.CovectorShaped) :
    (left.product right).CovectorShaped := by
  show Ty.product (fiberTy leftCarrier) (fiberTy rightCarrier) = Ty.product leftTangent rightTangent
  rw [leftShaped, rightShaped]

/-- Under the identity encoding a covector pairs with the encoded direction as
its coordinates pair with the direction's. -/
@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.identity_pairing
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (valid : ty.denote base → Prop)
    (point : { point // valid point }) (cotangent : Cotangent ty point.val)
    (direction : ty.denote base) :
    pairing cotangent
        (euclidean.toFiber point.val
          ((ADEV.Requests.Parameters.identityEncoding euclidean valid).direction direction)) =
      FiniteVector.dotVector (euclidean.chart point.val cotangent) (euclidean.flatten direction) :=
  (euclidean.pairing_chart point.val cotangent _).trans (congrArg
    (FiniteVector.dotVector (euclidean.chart point.val cotangent))
    (euclidean.chart_toFiber point.val direction))

/-- A positive's fiber is the reals, and a covector there pairs with the encoded
direction as its coordinate pairs with the ambient direction's. -/
@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.positive_pairing
    (point : { point : (Ty.real .all).denote base // lt zero point.val })
    (cotangent : Cotangent (ty% ℝ>0) (ADEV.Requests.Parameters.positiveEncoding.point point))
    (direction : (Ty.real .all).denote base) :
    pairing (ty := ty% ℝ>0) cotangent
        (ADEV.Requests.Parameters.positiveEncoding.direction direction) =
      FiniteVector.dotVector
        (ADEV.Requests.Directional.Euclidean.real.chart point.val cotangent)
        (ADEV.Requests.Directional.Euclidean.real.flatten direction) :=
  ADEV.Requests.Directional.Euclidean.real.pairing_chart point.val cotangent direction

end ParameterEncoding

end RePPL.Inference.Continuous
