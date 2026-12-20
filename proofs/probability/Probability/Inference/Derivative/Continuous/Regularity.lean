module

public import Probability.Inference.Derivative.Continuous.Interchange
public import Probability.Analysis.Real.FiniteVector.Curve
public import Probability.Analysis.Real.FiniteVector.Linear
public import Probability.Measure.Uniform
import Probability.Real.Grind

/-! Leibniz's rule in the full sense: the total derivative of an expectation.

An expectation over a fixed law of a family indexed by a vector parameter has a
total derivative at a point when the family is unbiased near it to first order,
its samples move along curves through the point with a slope at zero, their
increments are dominated by the parameter's displacement, and the slopes have a
mean linear in the velocity. Along each curve the one-dimensional right result
(`Estimates.interchange_right`) gives the derivative of the objective, the
slope's mean, and the total derivative follows because curves detect it
(`FiniteVector.hasFrechetDerivative_of_curves`). That is
`Estimates.interchange_curves`. Its sample slopes need not be linear in the
velocity, only their means, and its exceptional null set may depend on the
curve. Nothing is asked at parameters other than the point.

Three forms follow from it, each pointwise in the parameter.
`Estimates.interchange_remainder` takes samples almost surely with a total
derivative at the point and a remainder bounded by an integrable multiple of
the displacement; the gradient's integrability is derived by probing each
coordinate. `Estimates.interchange_increment` takes the increment bound in
place of the remainder bound; the two bounds imply each other for a sample with
a total derivative (`remainder_of_increment`). `Estimates.interchange_envelope`
takes samples differentiable on a ball with gradients under an integrable
envelope, and integrability only at the point. The mean value inequality turns
the envelope into increment bounds on the quarter ball, and the increment form
applies about each of its points. With gradients almost surely continuous in
the parameter, dominated convergence makes the expectation continuously
differentiable there (`Estimates.interchange_smooth`).

A law whose density or weights move with the parameter belongs in the family:
no form here differentiates a fixed outcome while the law moves.

The witnesses: the maximal coupling at a one-coordinate parameter, whose sample
slopes are not linear but whose mean is (`Coupling.curve_estimates`); a ramp
against the uniform law, differentiable off a null set that moves with the
parameter (`Ramp.estimates`); and a product against the uniform law, smooth
with a constant envelope (`Product.smooth`). The adverse cases: the kink meets
every premise of the curve form except the linearity of its slopes' mean
(`Kink.unlinear`), and the bump meets every premise except the increment
domination, which no integrable dominator meets (`Bump.undominated`). Neither
expectation has the derivative the rule would give: the kink's has no total
derivative at zero, and the bump's mean is zero at zero and at least `c·θ/2`
for small positive `θ` (`Bump.mean_lower`).
-/
set_option autoImplicit false

namespace Probability.Inference.Derivative.Continuous

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector

universe u

variable {Outcome : Type u} {space : Space Outcome}

private theorem half_lt {value : selection.Carrier} (positive : lt zero value) :
    lt (half value) value := by
  simp only [half, two]
  real_grind

/-- A quotient by a positive step is below `epsilon` when its numerator is at
most half `epsilon` times the step. -/
private theorem div_lt_of_le_half {numerator step epsilon : selection.Carrier}
    (stepPositive : lt zero step) (epsilonPositive : lt zero epsilon)
    (bounded : le numerator (mul (half epsilon) step)) :
    lt (div numerator step) epsilon := by
  have divided := div_le_div_right stepPositive bounded
  rw [div_eq_mul_inverse (mul (half epsilon) step) step, mul_assoc,
    mul_inverse_cancel (nonzero_of_positive stepPositive), mul_one] at divided
  exact lt_of_le_of_lt divided (half_lt epsilonPositive)

/-- One more than a vector's size is positive. -/
private theorem speed_positive {dimension : Nat} (velocity : carrier dimension) :
    lt zero (add (supNorm velocity) one) :=
  lt_of_lt_of_le one_positive (by
    have raised := add_le_add (supNorm_nonnegative velocity) (le_refl one)
    rwa [zero_add] at raised)

/-- A vector within `speed` times a step of the center, for a step below the
radius over the speed, lies in the ball of that radius. -/
private theorem ball_of_speed {dimension : Nat} {center value : carrier dimension}
    {speed step reach radius : selection.Carrier} (speedPositive : lt zero speed)
    (radiusPositive : lt zero radius) (small : lt step reach)
    (reachBound : le reach (div radius speed))
    (within : le (supNorm (subVector value center)) (mul speed step)) :
    ball center radius value := by
  apply (ball_iff_supNorm radiusPositive).mpr
  refine lt_of_le_of_lt within (lt_of_lt_of_le (mul_lt_mul_positive_left small speedPositive) ?_)
  exact le_trans (mul_le_mul_nonnegative_left reachBound (le_of_lt speedPositive))
    (le_of_equal (mul_div_cancel _ (nonzero_of_positive speedPositive)))

/-- A certified integrand has a certified size. -/
private theorem exists_integral_abs {law : Measure space}
    {function : Outcome → selection.Carrier} {value : selection.Carrier}
    (integral : HasRealIntegral law function value) :
    ∃ size, HasRealIntegral law (fun outcome => abs (function outcome)) size := by
  obtain ⟨parts, _⟩ := integral
  have same : (fun outcome => ENNReal.ofReal (abs (abs (function outcome)))) =
      fun outcome => ENNReal.ofReal (abs (function outcome)) :=
    funext fun outcome => by rw [abs_of_nonnegative (abs_nonnegative _)]
  have sizeFinite : ENNReal.Finite (lintegral law fun outcome =>
      ENNReal.ofReal (abs (abs (function outcome)))) := by
    rw [same]
    exact parts.lintegral_abs_finite
  exact ⟨_, IntegralParts.ofSizeFinite (measurable_abs parts.measurable) sizeFinite, rfl⟩

/-- A vector moved by an offset differs from it by the offset. -/
private theorem subVector_addVector {dimension : Nat} (base offset : carrier dimension) :
    subVector (addVector base offset) base = offset :=
  funext fun coordinate => by
    show sub (add (base coordinate) (offset coordinate)) (base coordinate) = offset coordinate
    real_grind

private theorem abs_sub_le_abs_add (left right : selection.Carrier) :
    le (abs (sub left right)) (add (abs left) (abs right)) := by
  have split := abs_add_le left (neg right)
  rwa [← sub_eq_add_neg, abs_neg] at split

/-- A slope read at a positive step: when the increment is within `epsilon`
times the step of the step times the slope, and at most the step times a bound,
the slope is at most the bound plus `epsilon`. -/
private theorem slope_bound {increment slopeValue step bound epsilon : selection.Carrier}
    (stepPositive : lt zero step)
    (close : le (abs (sub increment (mul step slopeValue))) (mul epsilon step))
    (incrementBound : le (abs increment) (mul step bound)) :
    le (abs slopeValue) (add bound epsilon) := by
  have identity : add increment (neg (sub increment (mul step slopeValue))) =
      mul step slopeValue := by real_grind
  have triangle := abs_add_le increment (neg (sub increment (mul step slopeValue)))
  rw [identity, abs_neg] at triangle
  have total := le_trans triangle (add_le_add incrementBound close)
  rw [abs_mul, abs_of_nonnegative (le_of_lt stepPositive), mul_comm epsilon step,
    ← mul_add] at total
  have scaled := mul_le_mul_nonnegative_left total
    (le_of_lt (inverse_of_positive_positive stepPositive))
  rwa [← mul_assoc, ← mul_assoc, inverse_mul_cancel (nonzero_of_positive stepPositive),
    one_mul, one_mul] at scaled

/-- A slope read through a probe step: when the increment over the step is
within the step times a remainder of the step times the slope, the slope is at
most the increment's bound over the step plus the remainder's size. -/
private theorem coordinate_bound
    {increment slopeValue remainderValue probe first second : selection.Carrier}
    (probePositive : lt zero probe)
    (bounded : le (abs (sub increment (mul probe slopeValue))) (mul probe (abs remainderValue)))
    (incrementBound : le (abs increment) (add first second)) :
    le (abs slopeValue) (add (mul (inverse probe) (add first second)) (abs remainderValue)) := by
  have identity : add increment (neg (sub increment (mul probe slopeValue))) =
      mul probe slopeValue := by real_grind
  have triangle := abs_add_le increment (neg (sub increment (mul probe slopeValue)))
  rw [identity, abs_neg] at triangle
  have total := le_trans triangle (add_le_add incrementBound bounded)
  rw [abs_mul, abs_of_nonnegative (le_of_lt probePositive)] at total
  have scaled := mul_le_mul_nonnegative_left total
    (le_of_lt (inverse_of_positive_positive probePositive))
  have cancel : mul (inverse probe) (mul probe (abs slopeValue)) = abs slopeValue := by
    rw [← mul_assoc, inverse_mul_cancel (nonzero_of_positive probePositive), one_mul]
  have expand : mul (inverse probe) (add (add first second) (mul probe (abs remainderValue))) =
      add (mul (inverse probe) (add first second)) (abs remainderValue) := by
    rw [mul_add, ← mul_assoc, inverse_mul_cancel (nonzero_of_positive probePositive), one_mul]
  rwa [cancel, expand] at scaled

/-- An increment within a remainder of a linear part, which is within a bound
times the size, is within the size times the remainder's size plus that bound. -/
private theorem increment_bound
    {increment linearPart size remainderValue absoluteValue : selection.Carrier}
    (sizeNonnegative : le zero size)
    (bounded : le (abs (sub increment linearPart)) (mul size remainderValue))
    (linearBound : le (abs linearPart) (mul absoluteValue size)) :
    le (abs increment) (mul size (add (abs remainderValue) absoluteValue)) := by
  have split := abs_add_le (sub increment linearPart) linearPart
  rw [sub_add_cancel] at split
  refine le_trans split (le_trans (add_le_add (le_trans bounded
    (mul_le_mul_nonnegative_left (le_abs remainderValue) sizeNonnegative)) linearBound)
    (le_of_equal ?_))
  rw [mul_add, mul_comm absoluteValue size]

/-- A vector of certified coordinates pairs with fixed weights to a certified
integral, the pairing of the means. `anchor` supplies the zero integral at
dimension zero. -/
private theorem hasRealIntegral_dotVector {law : Measure space}
    {anchor : Outcome → selection.Carrier} {anchorValue : selection.Carrier}
    (anchorIntegral : HasRealIntegral law anchor anchorValue) :
    {dimension : Nat} → {vector : Outcome → carrier dimension} → {mean : carrier dimension} →
    (∀ coordinate,
      HasRealIntegral law (fun outcome => vector outcome coordinate) (mean coordinate)) →
    (weights : carrier dimension) →
    HasRealIntegral law (fun outcome => dotVector (vector outcome) weights)
      (dotVector mean weights)
  | 0, _, _, _, _ => by
      have vanishing := (anchorIntegral.sub anchorIntegral).congr fun outcome =>
        sub_self (anchor outcome)
      rw [sub_self] at vanishing
      exact vanishing
  | dimension + 1, vector, mean, integrals, weights => by
      have earlier := hasRealIntegral_dotVector anchorIntegral
        (vector := fun outcome coordinate => vector outcome coordinate.castSucc)
        (mean := fun coordinate => mean coordinate.castSucc)
        (fun coordinate => integrals coordinate.castSucc)
        (fun coordinate => weights coordinate.castSucc)
      have last := ((integrals (Fin.last dimension)).smul (weights (Fin.last dimension))).congr
        fun outcome => mul_comm (weights (Fin.last dimension)) (vector outcome (Fin.last dimension))
      rw [mul_comm (weights (Fin.last dimension)) (mean (Fin.last dimension))] at last
      exact earlier.add last

/-- Samples with a total derivative at the point have, along every curve
through it, the derivative at the velocity for their right slope. -/
private theorem sampleSlope_of_frechet {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {gradient : Outcome → carrier dimension} {point : carrier dimension}
    (sampleDerivative : law.AE fun outcome =>
      HasFrechetDerivative (fun parameter _ => family parameter outcome) point
        (BoundedLinear.dot (gradient outcome)))
    (curve : selection.Carrier → carrier dimension) (velocity : carrier dimension)
    (start : curve zero = point) (moving : HasCurveDerivative curve velocity) :
    law.AE fun outcome => HasRightDerivative (fun step => family (curve step) outcome) zero
      (dotVector (gradient outcome) velocity) :=
  sampleDerivative.mono fun outcome differentiable => by
    have atStart : HasFrechetDerivative (fun parameter _ => family parameter outcome)
        (curve zero) (BoundedLinear.dot (gradient outcome)) := by
      rw [start]
      exact differentiable
    exact hasRightDerivative_of_hasDerivative (atStart.comp_curve moving 0)

/-- **A sample's increment bound bounds its gradient.** A map with the total
derivative `dot gradient` at a point, whose increments on a ball are at most the
displacement's size times `bound`, has every gradient coordinate at most
`bound` in size, and its remainder on the ball is at most the displacement's
size times the sum of `bound` and the gradient's absolute sum. -/
public theorem remainder_of_increment {dimension : Nat}
    {function : carrier dimension → selection.Carrier} {gradient point : carrier dimension}
    {radius bound : selection.Carrier} (radiusPositive : lt zero radius)
    (differentiable : HasFrechetDerivative (fun parameter _ => function parameter) point
      (BoundedLinear.dot gradient))
    (increment : ∀ parameter, ball point radius parameter →
      le (abs (sub (function parameter) (function point)))
        (mul (supNorm (subVector parameter point)) bound)) :
    (∀ coordinate, le (abs (gradient coordinate)) bound) ∧
      ∀ parameter, ball point radius parameter →
        le (abs (sub (sub (function parameter) (function point))
            (dotVector gradient (subVector parameter point))))
          (mul (supNorm (subVector parameter point)) (add bound (absoluteSum gradient))) := by
  refine ⟨fun coordinate => Probability.Analysis.Real.le_of_le_add_positive fun epsilon epsilonPositive => ?_,
    fun parameter inside => ?_⟩
  · -- Probe the coordinate at a step inside both the ball and the derivative's radius.
    obtain ⟨near, nearPositive, close⟩ := differentiable epsilon epsilonPositive
    obtain ⟨reach, reachPositive, reachNear, reachRadius⟩ :=
      small_positive nearPositive radiusPositive
    have stepPositive := half_positive reachPositive
    have stepBelow : lt (half reach) reach := half_lt reachPositive
    let offset := scaleVector (half reach) (basisVector coordinate)
    have offsetSize : supNorm offset = half reach := by
      show supNorm (scaleVector (half reach) (basisVector coordinate)) = half reach
      rw [supNorm_scaleVector, supNorm_basisVector, mul_one,
        abs_of_nonnegative (le_of_lt stepPositive)]
    have paired : dotVector gradient offset = mul (half reach) (gradient coordinate) := by
      show dotVector gradient (scaleVector (half reach) (basisVector coordinate)) = _
      rw [dotVector_scaleVector, dotVector_basisVector]
    have frechetClose := close offset (by
      rw [offsetSize]
      exact lt_of_lt_of_le stepBelow reachNear)
    have atCoordinate := le_trans (coordinate_le_supNorm _ 0) frechetClose
    rw [offsetSize] at atCoordinate
    have probeInside : ball point radius (addVector point offset) := by
      apply (ball_iff_supNorm radiusPositive).mpr
      rw [subVector_addVector, offsetSize]
      exact lt_of_lt_of_le stepBelow reachRadius
    have incrementAt := increment _ probeInside
    rw [subVector_addVector, offsetSize] at incrementAt
    exact slope_bound stepPositive (by rw [← paired]; exact atCoordinate) incrementAt
  · have linearBound := abs_dotVector_le gradient (subVector parameter point)
      (supNorm_nonnegative _) (coordinate_le_supNorm (subVector parameter point))
    have triangle := abs_sub_le_abs_add (sub (function parameter) (function point))
      (dotVector gradient (subVector parameter point))
    refine le_trans triangle (le_trans (add_le_add (increment parameter inside) linearBound)
      (le_of_equal ?_))
    rw [mul_add, mul_comm (absoluteSum gradient)]

/-- A weight is at most the weights' absolute sum in size. -/
private theorem abs_le_absoluteSum {dimension : Nat} (weights : carrier dimension)
    (coordinate : Fin dimension) : le (abs (weights coordinate)) (absoluteSum weights) := by
  have paired := abs_dotVector_le weights (basisVector coordinate) (le_of_lt one_positive)
    fun other => le_trans (coordinate_le_supNorm (basisVector coordinate) other)
      (le_of_equal (supNorm_basisVector coordinate))
  rwa [dotVector_basisVector, mul_one] at paired

/-- A map with a total derivative at every point of a ball, whose gradients
there have absolute sum at most `bound`, moves points of the closed quarter ball
by at most `bound` times their distance. -/
private theorem increment_of_gradient {dimension : Nat}
    {function : carrier dimension → selection.Carrier}
    {gradient : carrier dimension → carrier dimension} {point first second : carrier dimension}
    {radius bound : selection.Carrier} (radiusPositive : lt zero radius)
    (differentiable : ∀ parameter, ball point radius parameter →
      HasFrechetDerivative (fun nearby _ => function nearby) parameter
        (BoundedLinear.dot (gradient parameter)))
    (bounded : ∀ parameter, ball point radius parameter →
      le (absoluteSum (gradient parameter)) bound)
    (firstInside : closedBall point (half (half radius)) first)
    (secondInside : closedBall point (half (half radius)) second) :
    le (abs (sub (function second) (function first)))
      (mul (supNorm (subVector second first)) bound) := by
  have boundNonnegative : le zero bound :=
    le_trans (absoluteSum_nonnegative _) (bounded point (ball_center point radiusPositive))
  have moved := supNorm_sub_le_of_derivative_bound radiusPositive boundNonnegative
    differentiable
    (fun parameter inside value =>
      le_trans ((BoundedLinear.dot (gradient parameter)).bounded value)
        (mul_le_mul_nonnegative_right (bounded parameter inside) (supNorm_nonnegative value)))
    firstInside secondInside
  rw [mul_comm]
  exact le_trans (coordinate_le_supNorm
    (subVector (fun _ : Fin 1 => function second) (fun _ => function first)) 0) moved

/-- Weights within `tolerance` of each other at every coordinate pair with a
vector whose coordinates are at most `size` to within the ones' absolute sum
times `tolerance` times `size`. -/
private theorem abs_dotVector_sub_le : {dimension : Nat} →
    (first second value : carrier dimension) → {tolerance size : selection.Carrier} →
    (∀ coordinate, le (abs (sub (first coordinate) (second coordinate))) tolerance) →
    (∀ coordinate, le (abs (value coordinate)) size) →
    le (abs (sub (dotVector first value) (dotVector second value)))
      (mul (mul (absoluteSum fun _ : Fin dimension => one) tolerance) size)
  | 0, _, _, _, tolerance, size, _, _ => by
      show le (abs (sub zero zero)) (mul (mul zero tolerance) size)
      rw [sub_self, abs_zero, zero_mul, zero_mul]
      exact le_refl zero
  | dimension + 1, first, second, value, tolerance, size, close, bounded => by
      show le (abs (sub
          (add (dotVector (fun coordinate : Fin dimension => first coordinate.castSucc)
              (fun coordinate => value coordinate.castSucc))
            (mul (first (Fin.last dimension)) (value (Fin.last dimension))))
          (add (dotVector (fun coordinate : Fin dimension => second coordinate.castSucc)
              (fun coordinate => value coordinate.castSucc))
            (mul (second (Fin.last dimension)) (value (Fin.last dimension))))))
        (mul (mul (add (absoluteSum fun _ : Fin dimension => one) (mul (abs one) one))
          tolerance) size)
      have earlier := abs_dotVector_sub_le
        (fun coordinate : Fin dimension => first coordinate.castSucc)
        (fun coordinate => second coordinate.castSucc) (fun coordinate => value coordinate.castSucc)
        (fun coordinate => close _) fun coordinate => bounded _
      have toleranceNonnegative : le zero tolerance :=
        le_trans (abs_nonnegative _) (close (Fin.last dimension))
      have last : le (abs (sub (mul (first (Fin.last dimension)) (value (Fin.last dimension)))
          (mul (second (Fin.last dimension)) (value (Fin.last dimension)))))
          (mul tolerance size) := by
        rw [← sub_mul, abs_mul]
        exact le_trans (mul_le_mul_nonnegative_right (close _) (abs_nonnegative _))
          (mul_le_mul_nonnegative_left (bounded _) toleranceNonnegative)
      have split := abs_add_le
        (sub (dotVector (fun coordinate : Fin dimension => first coordinate.castSucc)
            (fun coordinate => value coordinate.castSucc))
          (dotVector (fun coordinate : Fin dimension => second coordinate.castSucc)
            (fun coordinate => value coordinate.castSucc)))
        (sub (mul (first (Fin.last dimension)) (value (Fin.last dimension)))
          (mul (second (Fin.last dimension)) (value (Fin.last dimension))))
      rw [show ∀ a b c d : selection.Carrier, add (sub a b) (sub c d) = sub (add a c) (add b d)
        from fun a b c d => by real_grind] at split
      refine le_trans split (le_trans (add_le_add earlier last) (le_of_equal ?_))
      rw [abs_of_nonnegative (le_of_lt one_positive), mul_one]
      real_grind

/-- Finitely many properties, each holding on some ball about a center, hold
together on one. -/
private theorem exists_common_ball {dimension count : Nat} {center : carrier dimension}
    {property : Fin count → carrier dimension → Prop}
    (each : ∀ index, ∃ radius, lt zero radius ∧
      ∀ nearby, ball center radius nearby → property index nearby) :
    ∃ radius, lt zero radius ∧
      ∀ nearby, ball center radius nearby → ∀ index, property index nearby := by
  obtain ⟨radius, radiusPositive, close⟩ := NearZero.forall_fin
    (property := fun index step => ∀ nearby, ball center (abs step) nearby → property index nearby)
    fun index => by
      obtain ⟨radius, radiusPositive, holds⟩ := each index
      exact ⟨radius, radiusPositive, fun step small nearby inside =>
        holds nearby (ball_mono (le_of_lt small) inside)⟩
  have size : abs (half radius) = half radius :=
    abs_of_nonnegative (le_of_lt (half_positive radiusPositive))
  refine ⟨half radius, half_positive radiusPositive, fun nearby inside index => ?_⟩
  refine close (half radius) (by rw [size]; exact half_lt radiusPositive) index nearby ?_
  rw [size]
  exact inside

namespace Estimates

/-- **Leibniz's rule along curves.** A family on one law, unbiased near a point
to first order, whose samples have a right slope along every curve through the
point, depending only on its velocity, with increments dominated by an
integrable multiple of the displacement, and whose slopes have a mean linear in
the velocity: its objective has that linear map for its total derivative at the
point, and the slopes estimate it. -/
public theorem interchange_curves {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {objective error : carrier dimension → selection.Carrier}
    {slope : Outcome → carrier dimension → selection.Carrier}
    {dominator : Outcome → selection.Carrier}
    {point mean : carrier dimension} {radius dominatorValue : selection.Carrier}
    (radiusPositive : lt zero radius)
    (unbiased : ∀ parameter, ball point radius parameter →
      HasRealIntegral law (family parameter) (add (objective parameter) (error parameter)))
    (errorAtPoint : error point = zero)
    (errorSmall : ∀ epsilon, lt zero epsilon → ∃ near, lt zero near ∧
      ∀ parameter, ball point near parameter →
        le (abs (error parameter)) (mul epsilon (supNorm (subVector parameter point))))
    (slopeMeasurable : ∀ velocity,
      MeasurableMap space borel fun outcome => slope outcome velocity)
    (sampleSlope : ∀ (curve : selection.Carrier → carrier dimension)
      (velocity : carrier dimension), curve zero = point → HasCurveDerivative curve velocity →
        law.AE fun outcome => HasRightDerivative (fun step => family (curve step) outcome) zero
          (slope outcome velocity))
    (lipschitz : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      le (abs (sub (family parameter outcome) (family point outcome)))
        (mul (supNorm (subVector parameter point)) (dominator outcome)))
    (dominatorIntegral : HasRealIntegral law dominator dominatorValue)
    (linear : ∀ velocity,
      HasRealIntegral law (fun outcome => slope outcome velocity) (dotVector mean velocity)) :
    HasFrechetDerivative (fun parameter _ => objective parameter) point
        (BoundedLinear.dot mean) ∧
      ∀ velocity, Estimates law (family point) (fun outcome => slope outcome velocity)
        (objective point) (dotVector mean velocity) := by
  obtain ⟨size, sizeIntegral⟩ := exists_integral_abs dominatorIntegral
  have primal : HasRealIntegral law (family point) (objective point) := by
    have primal := unbiased point (ball_center point radiusPositive)
    rwa [errorAtPoint, add_zero] at primal
  refine ⟨hasFrechetDerivative_of_curves .right fun curve velocity start moving _ => ?_,
    fun velocity => ⟨primal, linear velocity⟩⟩
  -- Near zero the curve stays within a speed times the step of the point.
  have packed : ∃ speed, lt zero speed ∧ ∃ near, lt zero near ∧ ∀ step, lt (abs step) near →
      le (supNorm (subVector (curve step) point)) (mul speed (abs step)) := by
    obtain ⟨near, nearPositive, close⟩ := moving.near
    rw [start] at close
    exact ⟨_, speed_positive velocity, near, nearPositive, close⟩
  obtain ⟨speed, speedPositive, near, nearPositive, close⟩ := packed
  have displaced : ∀ step, le zero step → lt step near →
      le (supNorm (subVector (curve step) point)) (mul speed step) :=
    fun step nonnegative small => by
      have bound := close step (by rwa [abs_of_nonnegative nonnegative])
      rwa [abs_of_nonnegative nonnegative] at bound
  obtain ⟨reach, reachPositive, reachNear, reachRadius⟩ :=
    small_positive nearPositive (div_positive radiusPositive speedPositive)
  have inside : ∀ step, le zero step → lt step reach → ball point radius (curve step) :=
    fun step nonnegative small => ball_of_speed speedPositive radiusPositive small reachRadius
      (displaced step nonnegative (lt_of_lt_of_le small reachNear))
  -- The error along the curve is small to first order in the step.
  have curveErrorSmall :
      ApproachesFromRight (fun step => div (error (curve step)) step) zero := by
    intro epsilon epsilonPositive
    have share : lt zero (div (half epsilon) speed) :=
      div_positive (half_positive epsilonPositive) speedPositive
    obtain ⟨errorNear, errorNearPositive, errorClose⟩ := errorSmall _ share
    obtain ⟨limit, limitPositive, limitReach, limitNear⟩ :=
      small_positive reachPositive (div_positive errorNearPositive speedPositive)
    refine ⟨limit, limitPositive, fun step stepPositive small => ?_⟩
    have nonnegative := le_of_lt stepPositive
    have within := displaced step nonnegative
      (lt_of_lt_of_le (lt_of_lt_of_le small limitReach) reachNear)
    have bound := errorClose _ (ball_of_speed speedPositive errorNearPositive small limitNear
      within)
    have scaled : le (abs (error (curve step))) (mul (half epsilon) step) := by
      refine le_trans bound (le_trans (mul_le_mul_nonnegative_left within (le_of_lt share))
        (le_of_equal ?_))
      rw [← mul_assoc, div_mul_cancel _ (nonzero_of_positive speedPositive)]
    show lt (abs (sub (div (error (curve step)) step) zero)) epsilon
    rw [sub_zero, abs_div, abs_of_nonnegative nonnegative]
    exact div_lt_of_le_half stepPositive epsilonPositive scaled
  -- Increments along the curve are dominated by the speed times the dominator.
  have curveLipschitz : law.AE fun outcome => ∀ step, lt zero step → lt step reach →
      le (abs (sub (family (curve step) outcome) (family (curve zero) outcome)))
        (mul step (mul speed (abs (dominator outcome)))) :=
    lipschitz.mono fun outcome bounded step stepPositive small => by
      have nonnegative := le_of_lt stepPositive
      rw [start]
      refine le_trans (bounded _ (inside step nonnegative small)) ?_
      refine le_trans (mul_le_mul_nonnegative_left (le_abs (dominator outcome))
        (supNorm_nonnegative _)) ?_
      refine le_trans (mul_le_mul_nonnegative_right
        (displaced step nonnegative (lt_of_lt_of_le small reachNear)) (abs_nonnegative _))
        (le_of_equal ?_)
      rw [mul_comm speed step, mul_assoc]
  obtain ⟨found, estimates, right⟩ := interchange_right (law := law)
    (family := fun step => family (curve step))
    (objective := fun step => objective (curve step))
    (error := fun step => error (curve step)) (tangent := fun outcome => slope outcome velocity)
    (dominator := fun outcome => mul speed (abs (dominator outcome)))
    reachPositive (fun step nonnegative small => unbiased _ (inside step nonnegative small))
    (by show error (curve zero) = zero; rw [start]; exact errorAtPoint)
    curveErrorSmall (sampleSlope curve velocity start moving) (slopeMeasurable velocity)
    curveLipschitz (sizeIntegral.smul speed)
  have equal : found = dotVector mean velocity := estimates.tangentMean.unique (linear velocity)
  rw [equal] at right
  exact right

/-- **Leibniz's rule with a remainder.** A family on one law, unbiased near a
point to first order, whose samples almost surely have a total derivative
`dot (gradient outcome)` at the point, with a remainder on a ball at most the
displacement's size times an integrable `remainder`: each gradient coordinate
is integrable, and the objective has the gradient's mean for its total
derivative at the point. -/
public theorem interchange_remainder {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {objective error : carrier dimension → selection.Carrier}
    {gradient : Outcome → carrier dimension} {remainder : Outcome → selection.Carrier}
    {point : carrier dimension} {radius remainderValue : selection.Carrier}
    (radiusPositive : lt zero radius)
    (unbiased : ∀ parameter, ball point radius parameter →
      HasRealIntegral law (family parameter) (add (objective parameter) (error parameter)))
    (errorAtPoint : error point = zero)
    (errorSmall : ∀ epsilon, lt zero epsilon → ∃ near, lt zero near ∧
      ∀ parameter, ball point near parameter →
        le (abs (error parameter)) (mul epsilon (supNorm (subVector parameter point))))
    (sampleDerivative : law.AE fun outcome =>
      HasFrechetDerivative (fun parameter _ => family parameter outcome) point
        (BoundedLinear.dot (gradient outcome)))
    (gradientMeasurable : ∀ coordinate,
      MeasurableMap space borel fun outcome => gradient outcome coordinate)
    (remainderBound : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      le (abs (sub (sub (family parameter outcome) (family point outcome))
          (dotVector (gradient outcome) (subVector parameter point))))
        (mul (supNorm (subVector parameter point)) (remainder outcome)))
    (remainderIntegral : HasRealIntegral law remainder remainderValue) :
    ∃ mean : carrier dimension,
      (∀ coordinate,
        HasRealIntegral law (fun outcome => gradient outcome coordinate) (mean coordinate)) ∧
      HasFrechetDerivative (fun parameter _ => objective parameter) point
        (BoundedLinear.dot mean) ∧
      ∀ velocity, Estimates law (family point)
        (fun outcome => dotVector (gradient outcome) velocity) (objective point)
        (dotVector mean velocity) := by
  obtain ⟨size, sizeIntegral⟩ := exists_integral_abs remainderIntegral
  have probePositive : lt zero (half radius) := half_positive radiusPositive
  -- A probe at half the radius along each coordinate dominates that gradient coordinate.
  have coordinates : ∀ coordinate, ∃ value,
      HasRealIntegral law (fun outcome => gradient outcome coordinate) value := by
    intro coordinate
    let offset := scaleVector (half radius) (basisVector coordinate)
    have offsetSize : supNorm offset = half radius := by
      show supNorm (scaleVector (half radius) (basisVector coordinate)) = half radius
      rw [supNorm_scaleVector, supNorm_basisVector, mul_one,
        abs_of_nonnegative (le_of_lt probePositive)]
    have probeInside : ball point radius (addVector point offset) := by
      apply (ball_iff_supNorm radiusPositive).mpr
      rw [subVector_addVector, offsetSize]
      exact half_lt radiusPositive
    obtain ⟨probeSize, probeSizeIntegral⟩ := exists_integral_abs (unbiased _ probeInside)
    obtain ⟨pointSize, pointSizeIntegral⟩ :=
      exists_integral_abs (unbiased _ (ball_center point radiusPositive))
    have dominated := ((probeSizeIntegral.add pointSizeIntegral).smul
      (inverse (half radius))).add sizeIntegral
    refine (hasRealIntegral_of_ae_dominated (gradientMeasurable coordinate)
      (remainderBound.mono fun outcome bounded => ?_) dominated).2
    have atProbe := bounded _ probeInside
    have paired : dotVector (gradient outcome) offset =
        mul (half radius) (gradient outcome coordinate) := by
      show dotVector (gradient outcome) (scaleVector (half radius) (basisVector coordinate)) = _
      rw [dotVector_scaleVector, dotVector_basisVector]
    rw [subVector_addVector, offsetSize, paired] at atProbe
    exact coordinate_bound probePositive
      (le_trans atProbe (mul_le_mul_nonnegative_left (le_abs _) (le_of_lt probePositive)))
      (abs_sub_le_abs_add _ _)
  let mean : carrier dimension := fun coordinate => Classical.choose (coordinates coordinate)
  have meanIntegral : ∀ coordinate,
      HasRealIntegral law (fun outcome => gradient outcome coordinate) (mean coordinate) :=
    fun coordinate => Classical.choose_spec (coordinates coordinate)
  have linear := hasRealIntegral_dotVector remainderIntegral meanIntegral
  -- The gradient's absolute sum is certified, and with the remainder dominates increments.
  have sizes : ∀ coordinate, ∃ value,
      HasRealIntegral law (fun outcome => abs (gradient outcome coordinate)) value :=
    fun coordinate => exists_integral_abs (meanIntegral coordinate)
  have absoluteIntegral := hasRealIntegral_dotVector remainderIntegral
    (vector := fun outcome coordinate => abs (gradient outcome coordinate))
    (mean := fun coordinate => Classical.choose (sizes coordinate))
    (fun coordinate => Classical.choose_spec (sizes coordinate)) fun _ => one
  obtain ⟨frechet, estimates⟩ := interchange_curves
    (slope := fun outcome velocity => dotVector (gradient outcome) velocity)
    (dominator := fun outcome => add (abs (remainder outcome)) (absoluteSum (gradient outcome)))
    radiusPositive unbiased errorAtPoint errorSmall (fun velocity => (linear velocity).measurable)
    (sampleSlope_of_frechet sampleDerivative)
    (remainderBound.mono fun outcome bounded parameter inside =>
      increment_bound (supNorm_nonnegative _) (bounded parameter inside)
        (abs_dotVector_le (gradient outcome) (subVector parameter point) (supNorm_nonnegative _)
          (coordinate_le_supNorm (subVector parameter point))))
    (sizeIntegral.add absoluteIntegral) linear
  exact ⟨mean, meanIntegral, frechet, estimates⟩

/-- **Leibniz's rule with an increment bound.** As `interchange_remainder`, with
the samples' increments on the ball at most the displacement's size times an
integrable `dominator` in place of the remainder bound. The two bounds imply each
other for samples with a total derivative (`remainder_of_increment`). -/
public theorem interchange_increment {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {objective error : carrier dimension → selection.Carrier}
    {gradient : Outcome → carrier dimension} {dominator : Outcome → selection.Carrier}
    {point : carrier dimension} {radius dominatorValue : selection.Carrier}
    (radiusPositive : lt zero radius)
    (unbiased : ∀ parameter, ball point radius parameter →
      HasRealIntegral law (family parameter) (add (objective parameter) (error parameter)))
    (errorAtPoint : error point = zero)
    (errorSmall : ∀ epsilon, lt zero epsilon → ∃ near, lt zero near ∧
      ∀ parameter, ball point near parameter →
        le (abs (error parameter)) (mul epsilon (supNorm (subVector parameter point))))
    (sampleDerivative : law.AE fun outcome =>
      HasFrechetDerivative (fun parameter _ => family parameter outcome) point
        (BoundedLinear.dot (gradient outcome)))
    (gradientMeasurable : ∀ coordinate,
      MeasurableMap space borel fun outcome => gradient outcome coordinate)
    (lipschitz : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      le (abs (sub (family parameter outcome) (family point outcome)))
        (mul (supNorm (subVector parameter point)) (dominator outcome)))
    (dominatorIntegral : HasRealIntegral law dominator dominatorValue) :
    ∃ mean : carrier dimension,
      (∀ coordinate,
        HasRealIntegral law (fun outcome => gradient outcome coordinate) (mean coordinate)) ∧
      HasFrechetDerivative (fun parameter _ => objective parameter) point
        (BoundedLinear.dot mean) ∧
      ∀ velocity, Estimates law (family point)
        (fun outcome => dotVector (gradient outcome) velocity) (objective point)
        (dotVector mean velocity) := by
  have bounded : law.AE fun outcome =>
      ∀ coordinate, le (abs (gradient outcome coordinate)) (dominator outcome) :=
    (sampleDerivative.and lipschitz).mono fun outcome both =>
      (remainder_of_increment radiusPositive both.1 both.2).1
  have coordinates : ∀ coordinate, ∃ value,
      HasRealIntegral law (fun outcome => gradient outcome coordinate) value :=
    fun coordinate => (hasRealIntegral_of_ae_dominated (gradientMeasurable coordinate)
      (bounded.mono fun outcome all => all coordinate) dominatorIntegral).2
  let mean : carrier dimension := fun coordinate => Classical.choose (coordinates coordinate)
  have meanIntegral : ∀ coordinate,
      HasRealIntegral law (fun outcome => gradient outcome coordinate) (mean coordinate) :=
    fun coordinate => Classical.choose_spec (coordinates coordinate)
  have linear := hasRealIntegral_dotVector dominatorIntegral meanIntegral
  obtain ⟨frechet, estimates⟩ := interchange_curves
    (slope := fun outcome velocity => dotVector (gradient outcome) velocity)
    radiusPositive unbiased errorAtPoint errorSmall (fun velocity => (linear velocity).measurable)
    (sampleSlope_of_frechet sampleDerivative) lipschitz dominatorIntegral linear
  exact ⟨mean, meanIntegral, frechet, estimates⟩

/-- **Leibniz's rule with an envelope.** A family on one law whose samples
almost surely have a total derivative `dot (gradient parameter outcome)` at
every point of a ball, with gradients whose absolute sums are at most an
integrable `envelope` there, measurable samples on the ball and an integrable
sample at the center: every parameter of the closed quarter ball has a
certified expectation, every gradient coordinate on the ball a certified mean,
and the expectation has the gradient's mean for its total derivative at every
point of the open quarter ball. -/
public theorem interchange_envelope {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {gradient : carrier dimension → Outcome → carrier dimension}
    {envelope : Outcome → selection.Carrier}
    {point : carrier dimension} {radius pointValue envelopeValue : selection.Carrier}
    (radiusPositive : lt zero radius)
    (familyMeasurable : ∀ parameter, ball point radius parameter →
      MeasurableMap space borel (family parameter))
    (pointIntegral : HasRealIntegral law (family point) pointValue)
    (sampleDerivative : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      HasFrechetDerivative (fun nearby _ => family nearby outcome) parameter
        (BoundedLinear.dot (gradient parameter outcome)))
    (gradientMeasurable : ∀ parameter, ball point radius parameter → ∀ coordinate,
      MeasurableMap space borel fun outcome => gradient parameter outcome coordinate)
    (enveloped : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      le (absoluteSum (gradient parameter outcome)) (envelope outcome))
    (envelopeIntegral : HasRealIntegral law envelope envelopeValue) :
    ∃ (objective : carrier dimension → selection.Carrier)
      (mean : carrier dimension → carrier dimension),
      (∀ parameter, closedBall point (half (half radius)) parameter →
        HasRealIntegral law (family parameter) (objective parameter)) ∧
      (∀ parameter, ball point radius parameter → ∀ coordinate,
        HasRealIntegral law (fun outcome => gradient parameter outcome coordinate)
          (mean parameter coordinate)) ∧
      ∀ parameter, ball point (half (half radius)) parameter →
        HasFrechetDerivative (fun nearby _ => objective nearby) parameter
          (BoundedLinear.dot (mean parameter)) := by
  classical
  have quarterPositive : lt zero (half (half radius)) :=
    half_positive (half_positive radiusPositive)
  have quarterBelow : lt (half (half radius)) radius :=
    lt_trans (half_lt (half_positive radiusPositive)) (half_lt radiusPositive)
  have closedOf : ∀ parameter, ball point (half (half radius)) parameter →
      closedBall point (half (half radius)) parameter :=
    fun parameter inside => le_of_lt ((ball_iff_supNorm quarterPositive).mp inside)
  have ballOf : ∀ parameter, closedBall point (half (half radius)) parameter →
      ball point radius parameter :=
    fun parameter inside => (ball_iff_supNorm radiusPositive).mpr (lt_of_le_of_lt inside quarterBelow)
  have pointInside : closedBall point (half (half radius)) point := by
    show le (supNorm (subVector point point)) (half (half radius))
    rw [supNorm_sub_self]
    exact le_of_lt quarterPositive
  -- On the closed quarter ball, increments are at most the distance times the envelope.
  have increments : law.AE fun outcome => ∀ first second,
      closedBall point (half (half radius)) first → closedBall point (half (half radius)) second →
        le (abs (sub (family second outcome) (family first outcome)))
          (mul (supNorm (subVector second first)) (envelope outcome)) :=
    (sampleDerivative.and enveloped).mono fun outcome both _ _ firstInside secondInside =>
      increment_of_gradient (function := fun nearby => family nearby outcome)
        (gradient := fun parameter => gradient parameter outcome) radiusPositive both.1 both.2
        firstInside secondInside
  obtain ⟨pointSize, pointSizeIntegral⟩ := exists_integral_abs pointIntegral
  obtain ⟨envelopeSize, envelopeSizeIntegral⟩ := exists_integral_abs envelopeIntegral
  have objectiveExists : ∀ parameter, ∃ value,
      closedBall point (half (half radius)) parameter →
        HasRealIntegral law (family parameter) value := by
    intro parameter
    by_cases inside : closedBall point (half (half radius)) parameter
    · obtain ⟨value, integral⟩ := (hasRealIntegral_of_ae_dominated
        (familyMeasurable parameter (ballOf parameter inside))
        (increments.mono fun outcome bounded => by
          have moved := bounded point parameter pointInside inside
          have scaled : le (mul (supNorm (subVector parameter point)) (envelope outcome))
              (mul (half (half radius)) (abs (envelope outcome))) :=
            le_trans (mul_le_mul_nonnegative_left (le_abs _) (supNorm_nonnegative _))
              (mul_le_mul_nonnegative_right inside (abs_nonnegative _))
          have split := abs_add_le (sub (family parameter outcome) (family point outcome))
            (family point outcome)
          rw [sub_add_cancel] at split
          show le (abs (family parameter outcome))
            (add (abs (family point outcome)) (mul (half (half radius)) (abs (envelope outcome))))
          real_grind)
        (pointSizeIntegral.add (envelopeSizeIntegral.smul (half (half radius))))).2
      exact ⟨value, fun _ => integral⟩
    · exact ⟨zero, fun inside' => absurd inside' inside⟩
  have meanExists : ∀ parameter coordinate, ∃ value, ball point radius parameter →
      HasRealIntegral law (fun outcome => gradient parameter outcome coordinate) value := by
    intro parameter coordinate
    by_cases inside : ball point radius parameter
    · obtain ⟨value, integral⟩ := (hasRealIntegral_of_ae_dominated
        (gradientMeasurable parameter inside coordinate)
        (enveloped.mono fun outcome bounded =>
          le_trans (abs_le_absoluteSum _ coordinate) (bounded parameter inside))
        envelopeIntegral).2
      exact ⟨value, fun _ => integral⟩
    · exact ⟨zero, fun inside' => absurd inside' inside⟩
  let objective : carrier dimension → selection.Carrier :=
    fun parameter => Classical.choose (objectiveExists parameter)
  let mean : carrier dimension → carrier dimension :=
    fun parameter coordinate => Classical.choose (meanExists parameter coordinate)
  have objectiveIntegral : ∀ parameter, closedBall point (half (half radius)) parameter →
      HasRealIntegral law (family parameter) (objective parameter) :=
    fun parameter => Classical.choose_spec (objectiveExists parameter)
  have meanIntegral : ∀ parameter, ball point radius parameter → ∀ coordinate,
      HasRealIntegral law (fun outcome => gradient parameter outcome coordinate)
        (mean parameter coordinate) :=
    fun parameter inside coordinate => Classical.choose_spec (meanExists parameter coordinate) inside
  refine ⟨objective, mean, objectiveIntegral, meanIntegral, fun center centerInside => ?_⟩
  -- About each point of the open quarter ball, a ball inside it carries the increment form.
  obtain ⟨gap, gapPositive, gapInside⟩ := ball_is_open point quarterPositive center centerInside
  have centerBall := ballOf center (closedOf center centerInside)
  obtain ⟨found, foundIntegral, frechet, _⟩ := interchange_increment
    (law := law) (family := family) (objective := objective) (error := fun _ => zero)
    (gradient := gradient center) (dominator := envelope) (point := center) (radius := gap)
    gapPositive
    (fun parameter near => by
      rw [add_zero]
      exact objectiveIntegral parameter (closedOf parameter (gapInside parameter near)))
    rfl
    (fun epsilon positive => ⟨one, one_positive, fun parameter _ => by
      show le (abs zero) (mul epsilon (supNorm (subVector parameter center)))
      rw [abs_zero]
      exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)⟩)
    (sampleDerivative.mono fun _ differentiable => differentiable center centerBall)
    (gradientMeasurable center centerBall)
    (increments.mono fun _ bounded parameter near =>
      bounded center parameter (closedOf center centerInside)
        (closedOf parameter (gapInside parameter near)))
    envelopeIntegral
  have same : found = mean center :=
    funext fun coordinate => (foundIntegral coordinate).unique (meanIntegral center centerBall coordinate)
  rw [same] at frechet
  exact frechet

/-- **Leibniz's rule, continuously.** As `interchange_envelope`, with gradients
almost surely continuous in the parameter on the ball: the expectation is
continuously differentiable on the open quarter ball, with the gradient's mean
for its derivative. -/
public theorem interchange_smooth {dimension : Nat} {law : Measure space}
    {family : carrier dimension → Outcome → selection.Carrier}
    {gradient : carrier dimension → Outcome → carrier dimension}
    {envelope : Outcome → selection.Carrier}
    {point : carrier dimension} {radius pointValue envelopeValue : selection.Carrier}
    (radiusPositive : lt zero radius)
    (familyMeasurable : ∀ parameter, ball point radius parameter →
      MeasurableMap space borel (family parameter))
    (pointIntegral : HasRealIntegral law (family point) pointValue)
    (sampleDerivative : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      HasFrechetDerivative (fun nearby _ => family nearby outcome) parameter
        (BoundedLinear.dot (gradient parameter outcome)))
    (gradientMeasurable : ∀ parameter, ball point radius parameter → ∀ coordinate,
      MeasurableMap space borel fun outcome => gradient parameter outcome coordinate)
    (enveloped : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      le (absoluteSum (gradient parameter outcome)) (envelope outcome))
    (envelopeIntegral : HasRealIntegral law envelope envelopeValue)
    (gradientContinuous : law.AE fun outcome => ∀ parameter, ball point radius parameter →
      FiniteVector.ContinuousAt (fun nearby => gradient nearby outcome) parameter) :
    ∃ (objective : carrier dimension → selection.Carrier)
      (mean : carrier dimension → carrier dimension),
      (∀ parameter, closedBall point (half (half radius)) parameter →
        HasRealIntegral law (family parameter) (objective parameter)) ∧
      (∀ parameter, ball point radius parameter → ∀ coordinate,
        HasRealIntegral law (fun outcome => gradient parameter outcome coordinate)
          (mean parameter coordinate)) ∧
      ContinuouslyDifferentiableOn (ball point (half (half radius)))
        (fun nearby _ => objective nearby) fun parameter => BoundedLinear.dot (mean parameter) := by
  classical
  obtain ⟨objective, mean, objectiveIntegral, meanIntegral, frechet⟩ :=
    interchange_envelope radiusPositive familyMeasurable pointIntegral sampleDerivative
      gradientMeasurable enveloped envelopeIntegral
  have quarterPositive : lt zero (half (half radius)) :=
    half_positive (half_positive radiusPositive)
  have quarterBelow : lt (half (half radius)) radius :=
    lt_trans (half_lt (half_positive radiusPositive)) (half_lt radiusPositive)
  obtain ⟨exceptional, exceptionalMeasurable, exceptionalNull, outside⟩ :=
    (enveloped.and gradientContinuous).exists_null_exception
  have almost : ∀ {first second : Outcome → selection.Carrier},
      (∀ outcome, ¬exceptional outcome → first outcome = second outcome) →
        law.AE fun outcome => first outcome = second outcome :=
    fun agree => exceptionalNull.mono fun {outcome} failure =>
      Classical.byContradiction fun clear => failure (agree outcome clear)
  -- Each gradient coordinate's mean is continuous on the ball, by dominated convergence.
  have meanContinuous : ∀ center, ball point radius center → ∀ coordinate epsilon,
      lt zero epsilon → ∃ near, lt zero near ∧ ∀ nearby, ball center near nearby →
        le (abs (sub (mean nearby coordinate) (mean center coordinate))) epsilon := by
    intro center centerInside coordinate epsilon positive
    obtain ⟨room, roomPositive, roomInside⟩ := ball_is_open point radiusPositive center centerInside
    refine Classical.byContradiction fun never => ?_
    have far : ∀ near, lt zero near → ∃ nearby, ball center near nearby ∧
        ball point radius nearby ∧
          lt epsilon (abs (sub (mean nearby coordinate) (mean center coordinate))) := by
      intro near nearPositive
      obtain ⟨small, smallPositive, smallNear, smallRoom⟩ := small_positive nearPositive roomPositive
      refine Classical.byContradiction fun none => never ⟨small, smallPositive, fun nearby inside => ?_⟩
      exact Classical.byContradiction fun above => none ⟨nearby, ball_mono smallNear inside,
        roomInside nearby (ball_mono smallRoom inside), lt_of_not_le above⟩
    obtain ⟨steps, nonzero, _, null⟩ := exists_null_sequence one_positive
    let nearby : Nat → carrier dimension := fun index =>
      Classical.choose (far (abs (steps index)) (abs_positive_of_nonzero (nonzero index)))
    have nearbySpec : ∀ index, ball center (abs (steps index)) (nearby index) ∧
        ball point radius (nearby index) ∧
          lt epsilon (abs (sub (mean (nearby index) coordinate) (mean center coordinate))) :=
      fun index => Classical.choose_spec
        (far (abs (steps index)) (abs_positive_of_nonzero (nonzero index)))
    let functions := fun (index : Nat) (outcome : Outcome) =>
      if exceptional outcome then zero else gradient (nearby index) outcome coordinate
    let limit := fun outcome =>
      if exceptional outcome then zero else gradient center outcome coordinate
    let bound := fun outcome => if exceptional outcome then zero else envelope outcome
    have boundIntegral : HasRealIntegral law bound envelopeValue :=
      envelopeIntegral.congr_ae
        (MeasurableMap.ite exceptionalMeasurable (MeasurableMap.constant _ _ zero)
          envelopeIntegral.measurable)
        (almost fun outcome clear => (ite_eq_right clear).symm)
    have integrals : ∀ index,
        HasRealIntegral law (functions index) (mean (nearby index) coordinate) :=
      fun index => (meanIntegral _ (nearbySpec index).2.1 coordinate).congr_ae
        (MeasurableMap.ite exceptionalMeasurable (MeasurableMap.constant _ _ zero)
          (gradientMeasurable _ (nearbySpec index).2.1 coordinate))
        (almost fun outcome clear => (ite_eq_right clear).symm)
    have dominated : ∀ index outcome, le (abs (functions index outcome)) (bound outcome) := by
      intro index outcome
      by_cases excluded : exceptional outcome
      · show le (abs (if exceptional outcome then zero else _))
          (if exceptional outcome then zero else _)
        simp only [ite_eq_left excluded, abs_zero]
        exact le_refl zero
      · show le (abs (if exceptional outcome then zero else _))
          (if exceptional outcome then zero else _)
        simp only [ite_eq_right excluded]
        exact le_trans (abs_le_absoluteSum _ coordinate)
          ((outside outcome excluded).1 _ (nearbySpec index).2.1)
    have pointwise : ∀ outcome, Probability.Analysis.Real.ConvergesTo
        (fun index => functions index outcome) (limit outcome) := by
      intro outcome
      by_cases excluded : exceptional outcome
      · show Probability.Analysis.Real.ConvergesTo (fun _ => if exceptional outcome then zero else _)
          (if exceptional outcome then zero else _)
        simp only [ite_eq_left excluded]
        exact fun tolerance tolerancePositive => ⟨0, fun _ _ => by
          show lt (abs (sub zero zero)) tolerance
          rw [sub_self, abs_zero]
          exact tolerancePositive⟩
      · show Probability.Analysis.Real.ConvergesTo (fun _ => if exceptional outcome then zero else _)
          (if exceptional outcome then zero else _)
        simp only [ite_eq_right excluded]
        intro tolerance tolerancePositive
        obtain ⟨delta, deltaPositive, close⟩ :=
          (outside outcome excluded).2 center centerInside tolerance tolerancePositive
        obtain ⟨stage, small⟩ := null delta deltaPositive
        refine ⟨stage, fun index later => ?_⟩
        have shrunk : le (abs (steps index)) delta := by
          have bound := small index later
          rw [sub_zero] at bound
          exact le_of_lt bound
        exact close (nearby index) (ball_mono shrunk (nearbySpec index).1) coordinate
    obtain ⟨value, integral, meanConverges⟩ := dominated_convergence integrals
      (MeasurableMap.ite exceptionalMeasurable (MeasurableMap.constant _ _ zero)
        (gradientMeasurable center centerInside coordinate))
      boundIntegral dominated pointwise
    have same : value = mean center coordinate := integral.unique
      ((meanIntegral center centerInside coordinate).congr_ae
        (MeasurableMap.ite exceptionalMeasurable (MeasurableMap.constant _ _ zero)
          (gradientMeasurable center centerInside coordinate))
        (almost fun outcome clear => (ite_eq_right clear).symm))
    rw [same] at meanConverges
    obtain ⟨stage, close⟩ := meanConverges epsilon positive
    exact lt_irrefl epsilon (lt_trans (nearbySpec stage).2.2 (close stage (Nat.le_refl stage)))
  refine ⟨objective, mean, objectiveIntegral, meanIntegral,
    { isOpen := ball_is_open point quarterPositive
      differentiable := frechet
      continuous := fun center centerInside epsilon positive => ?_ }⟩
  -- The ones' absolute sum times the tolerance stays below `epsilon`.
  have onesNonnegative := absoluteSum_nonnegative fun _ : Fin dimension => one
  have widthPositive : lt zero (add (absoluteSum fun _ : Fin dimension => one) one) :=
    lt_of_lt_of_le one_positive (by
      have raised := add_le_add onesNonnegative (le_refl one)
      rwa [zero_add] at raised)
  obtain ⟨tolerance, tolerancePositive, toleranceSmall⟩ : ∃ tolerance, lt zero tolerance ∧
      le (mul (absoluteSum fun _ : Fin dimension => one) tolerance) epsilon := by
    obtain ⟨quotient, quotientValue⟩ : ∃ quotient, quotient =
        div epsilon (add (absoluteSum fun _ : Fin dimension => one) one) := ⟨_, rfl⟩
    have quotientPositive : lt zero quotient := by
      rw [quotientValue]
      exact div_positive positive widthPositive
    have cancel : mul quotient (add (absoluteSum fun _ : Fin dimension => one) one) = epsilon := by
      rw [quotientValue]
      exact div_mul_cancel epsilon (nonzero_of_positive widthPositive)
    clear quotientValue
    refine ⟨quotient, quotientPositive, ?_⟩
    real_grind
  have centerBall : ball point radius center := (ball_iff_supNorm radiusPositive).mpr
    (lt_trans ((ball_iff_supNorm quarterPositive).mp centerInside) quarterBelow)
  obtain ⟨near, nearPositive, close⟩ := exists_common_ball fun coordinate =>
    meanContinuous center centerBall coordinate tolerance tolerancePositive
  refine ⟨near, nearPositive, fun nearby inside value => ?_⟩
  refine supNorm_le (mul_nonnegative (le_of_lt positive) (supNorm_nonnegative value)) fun _ => ?_
  show le (abs (sub (dotVector (mean nearby) value) (dotVector (mean center) value)))
    (mul epsilon (supNorm value))
  exact le_trans (abs_dotVector_sub_le (mean nearby) (mean center) value (close nearby inside)
      (coordinate_le_supNorm value))
    (mul_le_mul_nonnegative_right toleranceSmall (supNorm_nonnegative value))

end Estimates

/-! ### Sizes along curves -/

private theorem abs_abs_sub_le (left right : selection.Carrier) :
    le (abs (sub (abs left) (abs right))) (abs (sub left right)) := by
  have first := abs_add_le (sub left right) right
  have second := abs_add_le (sub right left) left
  rw [sub_add_cancel] at first second
  rw [abs_sub_comm right left] at second
  apply abs_le.mpr
  constructor <;> real_grind

/-- A value that starts at zero with a velocity has, for its size, the
velocity's size as right derivative. -/
private theorem abs_right_of_vanishing {path : selection.Carrier → selection.Carrier}
    {velocity : selection.Carrier} (vanishing : path zero = zero)
    (moving : HasDerivative path zero velocity) :
    HasRightDerivative (fun step => abs (path step)) zero (abs velocity) := by
  intro epsilon positive
  obtain ⟨radius, radiusPositive, close⟩ := moving epsilon positive
  refine ⟨radius, radiusPositive, fun step stepPositive small => ?_⟩
  have near := close step (nonzero_of_positive stepPositive)
    (by rwa [abs_of_nonnegative (le_of_lt stepPositive)])
  have same : secant (fun step => abs (path step)) zero step = abs (secant path zero step) := by
    simp only [secant, zero_add]
    rw [vanishing, abs_zero, sub_zero, sub_zero, abs_div,
      abs_of_nonnegative (le_of_lt stepPositive)]
  show lt (abs (sub (secant (fun step => abs (path step)) zero step) (abs velocity))) epsilon
  rw [same]
  exact lt_of_le_of_lt (abs_abs_sub_le _ _) near

/-! ### The coupling through curves

The maximal coupling's family read at a one-coordinate parameter. Along a curve
through zero with velocity `v`, the sample after `true` has right slope
`v - |v|` and the sample after `false` has `v + |v|`. Neither is linear in `v`,
but their mean `v` is, so Leibniz's rule along curves gives the bias its total
derivative. -/

namespace Coupling

/-- Along a curve through zero, each sample's right slope is its increment at
the velocity. -/
public theorem surrogate_curve (outcome : Bool) {path : selection.Carrier → selection.Carrier}
    {velocity : selection.Carrier} (vanishing : path zero = zero)
    (moving : HasDerivative path zero velocity) :
    HasRightDerivative (fun step => surrogate (path step) outcome) zero
      (sub (surrogate velocity outcome) (surrogate zero outcome)) := by
  have size := hasDerivativeOn_right_iff.mpr (abs_right_of_vanishing vanishing moving)
  have along := moving.atSide .right
  apply hasDerivativeOn_right_iff.mp
  cases outcome
  · have value : sub (surrogate velocity false) (surrogate zero false) =
        add velocity (abs velocity) := by
      show sub (add velocity (abs velocity)) (add zero (abs zero)) = add velocity (abs velocity)
      rw [abs_zero, add_zero, sub_zero]
    rw [value]
    exact hasDerivativeOn_add along size
  · have value : sub (surrogate velocity true) (surrogate zero true) =
        add zero (sub velocity (abs velocity)) := by
      show sub (add one (sub velocity (abs velocity))) (add one (sub zero (abs zero))) =
        add zero (sub velocity (abs velocity))
      rw [abs_zero]
      real_grind
    rw [value]
    exact hasDerivativeOn_add (hasDerivativeOn_const one zero) (hasDerivativeOn_sub along size)

/-- Each sample moves by at most twice the step's size. -/
public theorem surrogate_bound (outcome : Bool) (step : selection.Carrier) :
    le (abs (sub (surrogate step outcome) (surrogate zero outcome)))
      (mul (abs step) (add one one)) := by
  have size := abs_nonnegative step
  cases outcome
  · show le (abs (sub (add step (abs step)) (add zero (abs zero))))
      (mul (abs step) (add one one))
    rw [abs_zero, add_zero, sub_zero]
    refine le_trans (abs_add_le step (abs step)) (le_of_equal ?_)
    rw [abs_of_nonnegative size]
    real_grind
  · show le (abs (sub (add one (sub step (abs step))) (add one (sub zero (abs zero)))))
      (mul (abs step) (add one one))
    rw [abs_zero, show sub (add one (sub step (abs step))) (add one (sub zero zero)) =
      add step (neg (abs step)) by real_grind]
    refine le_trans (abs_add_le step (neg (abs step))) (le_of_equal ?_)
    rw [abs_neg, abs_of_nonnegative size]
    real_grind

/-- **The coupling through curves.** The samples' slopes along curves are not
linear in the velocity, but their mean is, and Leibniz's rule along curves
gives the bias its total derivative `2·(1/2)`. -/
public theorem curve_estimates :
    HasFrechetDerivative (fun parameter _ => bias (parameter 0)) (zeroVector 1)
      (BoundedLinear.dot fun _ => mul share (add one one)) := by
  have twoNonnegative : le zero (add one one) :=
    add_nonnegative (le_of_lt one_positive) (le_of_lt one_positive)
  exact (Estimates.interchange_curves (law := seed)
    (family := fun parameter => surrogate (parameter 0))
    (objective := fun parameter => bias (parameter 0)) (error := fun _ => zero)
    (slope := fun outcome velocity =>
      sub (surrogate (velocity 0) outcome) (surrogate zero outcome))
    (dominator := fun _ => add one one) (point := zeroVector 1)
    (mean := fun _ => mul share (add one one)) one_positive
    (fun parameter _ => by
      rw [add_zero]
      exact surrogate_mean _)
    rfl
    (fun epsilon positive => ⟨one, one_positive, fun parameter _ => by
      show le (abs zero) (mul epsilon (supNorm (subVector parameter (zeroVector 1))))
      rw [abs_zero]
      exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)⟩)
    (fun _ => MeasurableMap.from_discrete borel _)
    (fun curve velocity start moving => Measure.ae_of_forall fun outcome =>
      surrogate_curve outcome (path := fun step => curve step 0)
        (by
          show curve zero 0 = zero
          rw [start]
          rfl)
        (moving 0))
    (Measure.ae_of_forall fun outcome parameter _ => by
      show le (abs (sub (surrogate (parameter 0) outcome) (surrogate zero outcome)))
        (mul (supNorm (subVector parameter (zeroVector 1))) (add one one))
      refine le_trans (surrogate_bound outcome (parameter 0))
        (mul_le_mul_nonnegative_right ?_ twoNonnegative)
      have reading := coordinate_le_supNorm (subVector parameter (zeroVector 1)) 0
      rwa [show subVector parameter (zeroVector 1) 0 = parameter 0 from sub_zero _] at reading)
    (hasRealIntegral_seed _)
    (fun velocity => by
      have integral : HasRealIntegral seed
          (fun outcome => sub (surrogate (velocity 0) outcome) (surrogate zero outcome))
          (mul share (add (sub (surrogate (velocity 0) true) (surrogate zero true))
            (sub (surrogate (velocity 0) false) (surrogate zero false)))) :=
        hasRealIntegral_seed _
      have value : mul share (add (sub (surrogate (velocity 0) true) (surrogate zero true))
            (sub (surrogate (velocity 0) false) (surrogate zero false))) =
          dotVector (fun _ => mul share (add one one)) velocity := by
        show mul share (add (sub (add one (sub (velocity 0) (abs (velocity 0))))
              (add one (sub zero (abs zero))))
            (sub (add (velocity 0) (abs (velocity 0))) (add zero (abs zero)))) =
          add zero (mul (mul share (add one one)) (velocity 0))
        rw [abs_zero]
        real_grind
      rwa [value] at integral)).1

end Coupling

/-! ### A ramp against the uniform law

The positive part of `x₀ + x₁ − u`, for `u` uniform on the unit interval. At a
parameter, each sample has a total derivative except at the outcome where the
ramp kinks, `u = x₀ + x₁`, a null set that moves with the parameter. Its
remainder is at most twice the displacement's size at every outcome. Leibniz's
rule with a remainder then gives the expectation a total derivative at every
parameter. -/

/-- An outcome of the unit interval is at most one in size. -/
private theorem abs_unitInclusion_le (outcome : UnitInterval) :
    le (abs (unitInclusion outcome)) one := by
  have inside : le zero (unitInclusion outcome) ∧ le (unitInclusion outcome) one :=
    outcome.property
  rw [abs_of_nonnegative inside.1]
  exact inside.2

private theorem le_of_not_lt' {left right : selection.Carrier} (failed : ¬lt left right) :
    le right left :=
  Classical.byContradiction fun above => failed (lt_of_not_le above)

/-- The uniform law gives each point of the line no mass. -/
private theorem uniform01_point_null (value : selection.Carrier) :
    uniform01.NullSet (Set.preimage unitInclusion (Set.singleton value)) := by
  have measurable : unitBorel.Measurable (Set.preimage unitInclusion (Set.singleton value)) :=
    unitInclusion_measurable (measurable_singleton _)
  apply ENNReal.eq_zero_of_le_zero
  rw [uniform01, Measure.map_apply restrictedUnit clamp01 clamp01_measurable measurable,
    restrictedUnit, Measure.restrict_apply volume unitSet (clamp01_measurable measurable),
    ← volume_singleton value]
  exact volume.mono fun {point} member => (clamp01_of_mem member.2).symm.trans member.1

namespace Ramp

open Classical in
/-- The positive part. -/
@[expose] public noncomputable def ramp (value : selection.Carrier) : selection.Carrier :=
  if lt zero value then value else zero

open Classical in
/-- The ramp's slope: one where it rises, zero elsewhere. -/
@[expose] public noncomputable def rise (value : selection.Carrier) : selection.Carrier :=
  if lt zero value then one else zero

/-- The ramp's argument: the parameter's coordinate sum less the outcome. -/
@[expose] public def shift (parameter : carrier 2) (outcome : UnitInterval) :
    selection.Carrier :=
  sub (add (parameter 0) (parameter 1)) (unitInclusion outcome)

/-- The sample at a parameter. -/
@[expose] public noncomputable def family (parameter : carrier 2) (outcome : UnitInterval) :
    selection.Carrier :=
  ramp (shift parameter outcome)

/-- The sample's gradient at a parameter: the ramp's slope in both coordinates. -/
@[expose] public noncomputable def gradient (parameter : carrier 2) (outcome : UnitInterval) :
    carrier 2 :=
  fun _ => rise (shift parameter outcome)

/-- The ramp's remainder at a step is at most the step's size. -/
private theorem remainder_le (base step : selection.Carrier) :
    le (abs (sub (sub (ramp (add base step)) (ramp base)) (mul (rise base) step))) (abs step) := by
  have sizeAbove := le_abs step
  have sizeBelow : le (neg (abs step)) step := (abs_le.mp (le_refl (abs step))).1
  by_cases rising : lt zero base
  · rw [show rise base = one from ite_eq_left rising,
      show ramp base = base from ite_eq_left rising, one_mul]
    by_cases after : lt zero (add base step)
    · rw [show ramp (add base step) = add base step from ite_eq_left after,
        show sub (sub (add base step) base) step = zero by real_grind, abs_zero]
      exact abs_nonnegative step
    · rw [show ramp (add base step) = zero from ite_eq_right after]
      have below := le_of_not_lt' after
      apply abs_le.mpr
      constructor <;> real_grind
  · rw [show rise base = zero from ite_eq_right rising,
      show ramp base = zero from ite_eq_right rising, zero_mul, sub_zero, sub_zero]
    have notRising := le_of_not_lt' rising
    by_cases after : lt zero (add base step)
    · rw [show ramp (add base step) = add base step from ite_eq_left after]
      apply abs_le.mpr
      constructor <;> real_grind
    · rw [show ramp (add base step) = zero from ite_eq_right after, abs_zero]
      exact abs_nonnegative step

/-- Off the kink, a step smaller than the base leaves the ramp linear. -/
private theorem remainder_eq_zero {base step : selection.Carrier}
    (small : lt (abs step) (abs base)) :
    sub (sub (ramp (add base step)) (ramp base)) (mul (rise base) step) = zero := by
  have sizeAbove := le_abs step
  have sizeBelow : le (neg (abs step)) step := (abs_le.mp (le_refl (abs step))).1
  by_cases rising : lt zero base
  · rw [abs_of_nonnegative (le_of_lt rising)] at small
    have after : lt zero (add base step) := by real_grind
    rw [show rise base = one from ite_eq_left rising,
      show ramp base = base from ite_eq_left rising,
      show ramp (add base step) = add base step from ite_eq_left after, one_mul]
    real_grind
  · have notRising := le_of_not_lt' rising
    rw [abs_of_nonpositive notRising] at small
    have after : ¬lt zero (add base step) := fun positive => by real_grind
    rw [show rise base = zero from ite_eq_right rising,
      show ramp base = zero from ite_eq_right rising,
      show ramp (add base step) = zero from ite_eq_right after, zero_mul, sub_zero, sub_zero]

private theorem abs_ramp_le (value : selection.Carrier) : le (abs (ramp value)) (abs value) := by
  by_cases rising : lt zero value
  · rw [show ramp value = value from ite_eq_left rising]
    exact le_refl _
  · rw [show ramp value = zero from ite_eq_right rising, abs_zero]
    exact abs_nonnegative value

/-- A displaced parameter moves the ramp's argument by the displacement's sum. -/
private theorem shift_sub (parameter nearby : carrier 2) (outcome : UnitInterval) :
    shift nearby outcome = add (shift parameter outcome)
      (add (subVector nearby parameter 0) (subVector nearby parameter 1)) := by
  show sub (add (nearby 0) (nearby 1)) (unitInclusion outcome) =
    add (sub (add (parameter 0) (parameter 1)) (unitInclusion outcome))
      (add (sub (nearby 0) (parameter 0)) (sub (nearby 1) (parameter 1)))
  real_grind

/-- The gradient pairs with a displacement to the slope times its sum. -/
private theorem dotVector_gradient (parameter displacement : carrier 2) (outcome : UnitInterval) :
    dotVector (gradient parameter outcome) displacement =
      mul (rise (shift parameter outcome)) (add (displacement 0) (displacement 1)) := by
  show add (add zero (mul (rise (shift parameter outcome)) (displacement 0)))
      (mul (rise (shift parameter outcome)) (displacement 1)) = _
  real_grind

/-- A sum of two coordinates is at most twice the vector's size. -/
private theorem abs_sum_le (displacement : carrier 2) :
    le (abs (add (displacement 0) (displacement 1)))
      (mul (supNorm displacement) (add one one)) := by
  have first := coordinate_le_supNorm displacement 0
  have second := coordinate_le_supNorm displacement 1
  have triangle := abs_add_le (displacement 0) (displacement 1)
  real_grind

/-- At every outcome, a sample's remainder is at most twice the displacement's size. -/
public theorem sample_remainder (parameter nearby : carrier 2) (outcome : UnitInterval) :
    le (abs (sub (sub (family nearby outcome) (family parameter outcome))
        (dotVector (gradient parameter outcome) (subVector nearby parameter))))
      (mul (supNorm (subVector nearby parameter)) (add one one)) := by
  show le (abs (sub (sub (ramp (shift nearby outcome)) (ramp (shift parameter outcome)))
      (dotVector (gradient parameter outcome) (subVector nearby parameter))))
    (mul (supNorm (subVector nearby parameter)) (add one one))
  rw [shift_sub parameter nearby outcome, dotVector_gradient]
  exact le_trans (remainder_le _ _) (abs_sum_le _)

/-- Off its kink, a sample has the gradient for its total derivative. -/
public theorem sample_frechet (parameter : carrier 2) {outcome : UnitInterval}
    (off : shift parameter outcome ≠ zero) :
    HasFrechetDerivative (fun nearby _ => family nearby outcome) parameter
      (BoundedLinear.dot (gradient parameter outcome)) := by
  intro epsilon positive
  have sizePositive := abs_positive_of_nonzero off
  refine ⟨half (abs (shift parameter outcome)), half_positive sizePositive,
    fun displacement small => ?_⟩
  have sum : lt (abs (add (displacement 0) (displacement 1)))
      (abs (shift parameter outcome)) := by
    have twice := abs_sum_le displacement
    have whole := add_half (abs (shift parameter outcome))
    real_grind
  have moved : subVector (addVector parameter displacement) parameter = displacement :=
    subVector_addVector parameter displacement
  refine supNorm_le (mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)) fun _ => ?_
  show le (abs (sub (sub (ramp (shift (addVector parameter displacement) outcome))
      (ramp (shift parameter outcome))) (dotVector (gradient parameter outcome) displacement)))
    (mul epsilon (supNorm displacement))
  rw [shift_sub parameter (addVector parameter displacement) outcome, moved, dotVector_gradient,
    remainder_eq_zero sum, abs_zero]
  exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)

/-- At each parameter, almost every outcome is off the kink. -/
public theorem off_kink (parameter : carrier 2) :
    uniform01.AE fun outcome => shift parameter outcome ≠ zero := by
  refine Measure.NullSet.mono (uniform01_point_null (add (parameter 0) (parameter 1)))
    fun {outcome} failure => ?_
  have vanishing : shift parameter outcome = zero := Classical.byContradiction failure
  show unitInclusion outcome = add (parameter 0) (parameter 1)
  have := vanishing
  simp only [shift] at this
  real_grind

private theorem shift_measurable (parameter : carrier 2) :
    MeasurableMap unitBorel borel (shift parameter) :=
  measurable_sub (MeasurableMap.constant _ _ _) unitInclusion_measurable

/-- Each sample is measurable. -/
public theorem family_measurable (parameter : carrier 2) :
    MeasurableMap unitBorel borel (family parameter) :=
  MeasurableMap.comp (after := ramp)
    (MeasurableMap.ite (measurable_ioi zero) (MeasurableMap.identity borel)
      (MeasurableMap.constant _ _ zero))
    (shift_measurable parameter)

/-- Each gradient coordinate is measurable. -/
public theorem gradient_measurable (parameter : carrier 2) (coordinate : Fin 2) :
    MeasurableMap unitBorel borel fun outcome => gradient parameter outcome coordinate :=
  MeasurableMap.comp (after := rise)
    (MeasurableMap.ite (measurable_ioi zero) (MeasurableMap.constant _ _ one)
      (MeasurableMap.constant _ _ zero))
    (shift_measurable parameter)

/-- Each sample has a certified expectation. -/
public theorem integrable (parameter : carrier 2) :
    ∃ value, HasRealIntegral uniform01 (family parameter) value :=
  (hasRealIntegral_of_ae_dominated (family_measurable parameter)
    (Measure.ae_of_forall fun outcome => by
      show le (abs (ramp (sub (add (parameter 0) (parameter 1)) (unitInclusion outcome))))
        (add (abs (add (parameter 0) (parameter 1))) one)
      have triangle := abs_sub_le_abs_add (add (parameter 0) (parameter 1)) (unitInclusion outcome)
      have unit := abs_unitInclusion_le outcome
      have ramped := abs_ramp_le (sub (add (parameter 0) (parameter 1)) (unitInclusion outcome))
      real_grind)
    (HasRealIntegral.const uniform01_isProbability
      (add (abs (add (parameter 0) (parameter 1))) one))).2

/-- The expectation at each parameter. -/
@[expose] public noncomputable def objective (parameter : carrier 2) : selection.Carrier :=
  Classical.choose (integrable parameter)

public theorem objective_integral (parameter : carrier 2) :
    HasRealIntegral uniform01 (family parameter) (objective parameter) :=
  Classical.choose_spec (integrable parameter)

/-- **The ramp meets Leibniz's rule with a remainder** at every parameter: the
gradient's coordinates have certified means, and the expectation has their
pairing for its total derivative. -/
public theorem estimates (point : carrier 2) :
    ∃ mean : carrier 2,
      (∀ coordinate, HasRealIntegral uniform01
        (fun outcome => gradient point outcome coordinate) (mean coordinate)) ∧
      HasFrechetDerivative (fun parameter _ => objective parameter) point
        (BoundedLinear.dot mean) := by
  obtain ⟨mean, integrals, total, _⟩ := Estimates.interchange_remainder
    (law := uniform01) (family := family) (objective := objective) (error := fun _ => zero)
    (gradient := gradient point) (remainder := fun _ => add one one) (point := point)
    (radius := one) one_positive
    (fun parameter _ => by
      rw [add_zero]
      exact objective_integral parameter)
    rfl
    (fun epsilon positive => ⟨one, one_positive, fun parameter _ => by
      show le (abs zero) (mul epsilon (supNorm (subVector parameter point)))
      rw [abs_zero]
      exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)⟩)
    ((off_kink point).mono fun _ off => sample_frechet point off)
    (gradient_measurable point)
    (Measure.ae_of_forall fun outcome parameter _ => sample_remainder point parameter outcome)
    (HasRealIntegral.const uniform01_isProbability (add one one))
  exact ⟨mean, integrals, total⟩

end Ramp

/-! ### A product against the uniform law

`(x₀ + u)·x₁`, for `u` uniform on the unit interval. Every sample has the total
derivative `(x₁, x₀ + u)` at every parameter, continuous in it, and on the unit
ball about any point its absolute sum is at most a constant envelope. Leibniz's
rule with an envelope makes the expectation continuously differentiable on the
quarter ball. -/

namespace Product

/-- The sample at a parameter. -/
@[expose] public noncomputable def family (parameter : carrier 2) (outcome : UnitInterval) :
    selection.Carrier :=
  mul (add (parameter 0) (unitInclusion outcome)) (parameter 1)

/-- The sample's gradient: `x₁` in the first coordinate, `x₀ + u` in the second. -/
@[expose] public def gradient (parameter : carrier 2) (outcome : UnitInterval) : carrier 2 :=
  fun coordinate => if coordinate.val = 0 then parameter 1
    else add (parameter 0) (unitInclusion outcome)

private theorem gradient_zero (parameter : carrier 2) (outcome : UnitInterval) :
    gradient parameter outcome 0 = parameter 1 :=
  ite_eq_left rfl

private theorem gradient_one (parameter : carrier 2) (outcome : UnitInterval) :
    gradient parameter outcome 1 = add (parameter 0) (unitInclusion outcome) :=
  ite_eq_right (by decide)

/-- Every sample has the gradient for its total derivative at every parameter. -/
public theorem sample_frechet (parameter : carrier 2) (outcome : UnitInterval) :
    HasFrechetDerivative (fun nearby _ => family nearby outcome) parameter
      (BoundedLinear.dot (gradient parameter outcome)) := by
  intro epsilon positive
  refine ⟨epsilon, positive, fun displacement small => ?_⟩
  refine supNorm_le (mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)) fun _ => ?_
  have paired : dotVector (gradient parameter outcome) displacement =
      add (add zero (mul (parameter 1) (displacement 0)))
        (mul (add (parameter 0) (unitInclusion outcome)) (displacement 1)) := by
    show add (add zero (mul (gradient parameter outcome 0) (displacement 0)))
      (mul (gradient parameter outcome 1) (displacement 1)) = _
    rw [gradient_zero, gradient_one]
  show le (abs (sub (sub (mul (add (add (parameter 0) (displacement 0)) (unitInclusion outcome))
        (add (parameter 1) (displacement 1)))
      (mul (add (parameter 0) (unitInclusion outcome)) (parameter 1)))
      (dotVector (gradient parameter outcome) displacement)))
    (mul epsilon (supNorm displacement))
  rw [paired, show sub (sub (mul (add (add (parameter 0) (displacement 0)) (unitInclusion outcome))
        (add (parameter 1) (displacement 1)))
      (mul (add (parameter 0) (unitInclusion outcome)) (parameter 1)))
      (add (add zero (mul (parameter 1) (displacement 0)))
        (mul (add (parameter 0) (unitInclusion outcome)) (displacement 1))) =
      mul (displacement 0) (displacement 1) by real_grind, abs_mul]
  -- The remainder is the displacement's product, at most its size squared.
  have first := coordinate_le_supNorm displacement 0
  have second := coordinate_le_supNorm displacement 1
  exact le_trans (mul_le_mul_nonnegative_right first (abs_nonnegative _))
    (le_trans (mul_le_mul_nonnegative_left second (supNorm_nonnegative _))
      (mul_le_mul_nonnegative_right (le_of_lt small) (supNorm_nonnegative _)))

/-- The gradient is continuous in the parameter at every outcome. -/
public theorem gradient_continuous (parameter : carrier 2) (outcome : UnitInterval) :
    FiniteVector.ContinuousAt (fun nearby => gradient nearby outcome) parameter := by
  intro radius positive
  refine ⟨radius, positive, fun nearby near coordinate => ?_⟩
  by_cases first : coordinate.val = 0
  · show lt (abs (sub (if coordinate.val = 0 then nearby 1
        else add (nearby 0) (unitInclusion outcome))
      (if coordinate.val = 0 then parameter 1
        else add (parameter 0) (unitInclusion outcome)))) radius
    rw [ite_eq_left first, ite_eq_left first]
    exact near 1
  · show lt (abs (sub (if coordinate.val = 0 then nearby 1
        else add (nearby 0) (unitInclusion outcome))
      (if coordinate.val = 0 then parameter 1
        else add (parameter 0) (unitInclusion outcome)))) radius
    rw [ite_eq_right first, ite_eq_right first,
      show sub (add (nearby 0) (unitInclusion outcome)) (add (parameter 0) (unitInclusion outcome)) =
        sub (nearby 0) (parameter 0) by real_grind]
    exact near 0

/-- Each sample is measurable. -/
public theorem family_measurable (parameter : carrier 2) :
    MeasurableMap unitBorel borel (family parameter) :=
  measurable_mul (measurable_add (MeasurableMap.constant _ _ _) unitInclusion_measurable)
    (MeasurableMap.constant _ _ _)

/-- Each gradient coordinate is measurable. -/
public theorem gradient_measurable (parameter : carrier 2) (coordinate : Fin 2) :
    MeasurableMap unitBorel borel fun outcome => gradient parameter outcome coordinate := by
  by_cases first : coordinate.val = 0
  · have constant : (fun outcome => gradient parameter outcome coordinate) =
        fun _ => parameter 1 := funext fun _ => ite_eq_left first
    rw [constant]
    exact MeasurableMap.constant _ _ _
  · have moving : (fun outcome => gradient parameter outcome coordinate) =
        fun outcome => add (parameter 0) (unitInclusion outcome) := funext fun _ => ite_eq_right first
    rw [moving]
    exact measurable_add (MeasurableMap.constant _ _ _) unitInclusion_measurable

/-- Each sample has a certified expectation. -/
private theorem integrable (parameter : carrier 2) :
    ∃ value, HasRealIntegral uniform01 (family parameter) value :=
  (hasRealIntegral_of_ae_dominated (family_measurable parameter)
    (Measure.ae_of_forall fun outcome => by
      show le (abs (mul (add (parameter 0) (unitInclusion outcome)) (parameter 1)))
        (mul (add (abs (parameter 0)) one) (abs (parameter 1)))
      rw [abs_mul]
      refine mul_le_mul_nonnegative_right ?_ (abs_nonnegative _)
      have triangle := abs_add_le (parameter 0) (unitInclusion outcome)
      have unit := abs_unitInclusion_le outcome
      real_grind)
    (HasRealIntegral.const uniform01_isProbability
      (mul (add (abs (parameter 0)) one) (abs (parameter 1))))).2

/-- On the unit ball about a point, the gradient's absolute sum is at most the
point's coordinate sizes plus three. -/
public theorem enveloped (point parameter : carrier 2) (outcome : UnitInterval)
    (inside : ball point one parameter) :
    le (absoluteSum (gradient parameter outcome))
      (add (add (abs (point 0)) (abs (point 1))) (add (add one one) one)) := by
  show le (add (add zero (mul (abs (gradient parameter outcome 0)) one))
      (mul (abs (gradient parameter outcome 1)) one)) _
  rw [gradient_zero, gradient_one, mul_one, mul_one, zero_add]
  have near0 := inside 0
  have near1 := inside 1
  have unit := abs_unitInclusion_le outcome
  have triangle := abs_add_le (parameter 0) (unitInclusion outcome)
  have split0 := abs_add_le (sub (parameter 0) (point 0)) (point 0)
  have split1 := abs_add_le (sub (parameter 1) (point 1)) (point 1)
  rw [sub_add_cancel] at split0 split1
  real_grind

/-- **The product meets Leibniz's rule with an envelope.** About every point,
the expectation is continuously differentiable on the quarter of the unit ball,
with the gradient's mean for its derivative. -/
public theorem smooth (point : carrier 2) :
    ∃ (objective : carrier 2 → selection.Carrier) (mean : carrier 2 → carrier 2),
      (∀ parameter, closedBall point (half (half one)) parameter →
        HasRealIntegral uniform01 (family parameter) (objective parameter)) ∧
      (∀ parameter, ball point one parameter → ∀ coordinate,
        HasRealIntegral uniform01 (fun outcome => gradient parameter outcome coordinate)
          (mean parameter coordinate)) ∧
      ContinuouslyDifferentiableOn (ball point (half (half one)))
        (fun nearby _ => objective nearby) fun parameter => BoundedLinear.dot (mean parameter) := by
  obtain ⟨value, pointIntegral⟩ := integrable point
  exact Estimates.interchange_smooth (law := uniform01) (family := family) (gradient := gradient)
    (envelope := fun _ => add (add (abs (point 0)) (abs (point 1))) (add (add one one) one))
    (point := point) (radius := one) one_positive
    (fun parameter _ => family_measurable parameter) pointIntegral
    (Measure.ae_of_forall fun outcome parameter _ => sample_frechet parameter outcome)
    (fun parameter _ => gradient_measurable parameter)
    (Measure.ae_of_forall fun outcome parameter inside => enveloped point parameter outcome inside)
    (HasRealIntegral.const uniform01_isProbability _)
    (Measure.ae_of_forall fun outcome parameter _ => gradient_continuous parameter outcome)

end Product

/-! ### The bump

A bump `φ` on `(1, 2)`, read at `X / θ` for `X` uniform on the unit interval:
the sample is `φ (X / θ)` for `θ > 0` and zero otherwise. At `θ = 0`, a sample
with `X > 0` vanishes for every `θ ≤ X / 2`, so almost every sample has right
slope zero along every curve through zero, the slopes' mean zero is linear, and
every sample has a certified expectation. Yet the mean is at least `c·θ/2` for
small positive `θ`, so it has no derivative zero at zero. Leibniz's rule along
curves refuses the bump for want of one premise, the increment domination: no
radius and no integrable dominator meet it (`Bump.undominated`), and a
dominator would have to be at least `3c/(2X)` near zero (`Bump.forced`). -/

namespace Bump

/-- A bump profile: measurable, bounded, nonnegative, zero outside `(1, 2)`, and
at least `height > 0` on `[5/4, 7/4]`. -/
public structure Profile (profile : selection.Carrier → selection.Carrier)
    (height : selection.Carrier) : Prop where
  measurable : MeasurableMap borel borel profile
  bounded : ∃ bound, ∀ value, le (abs (profile value)) bound
  nonnegative : ∀ value, le zero (profile value)
  outside : ∀ value, ¬(lt one value ∧ lt value (add one one)) → profile value = zero
  heightPositive : lt zero height
  inside : ∀ value, le (add one (half (half one))) value →
    le value (sub (add one one) (half (half one))) → le height (profile value)

variable {profile : selection.Carrier → selection.Carrier} {height : selection.Carrier}

open Classical in
/-- The sample: the profile at the outcome over the parameter, for a positive
parameter, and zero otherwise. -/
@[expose] public noncomputable def family (profile : selection.Carrier → selection.Carrier)
    (parameter : selection.Carrier) (outcome : UnitInterval) : selection.Carrier :=
  if lt zero parameter then profile (div (unitInclusion outcome) parameter) else zero

/-- A positive factor cancels from a quotient of its multiple. -/
private theorem div_mul_self (value : selection.Carrier) {factor : selection.Carrier}
    (positive : lt zero factor) : div (mul value factor) factor = value := by
  rw [div_eq_mul_inverse, mul_assoc, mul_inverse_cancel (nonzero_of_positive positive), mul_one]

/-- A sample vanishes at every parameter up to half its outcome. -/
public theorem family_quiet (shape : Profile profile height) {parameter : selection.Carrier}
    {outcome : UnitInterval} (quiet : le parameter (half (unitInclusion outcome))) :
    family profile parameter outcome = zero := by
  by_cases positive : lt zero parameter
  · rw [family, ite_eq_left positive]
    refine shape.outside _ fun ⟨_, below⟩ => ?_
    have scaled := mul_lt_mul_positive_right below positive
    rw [div_mul_cancel _ (nonzero_of_positive positive)] at scaled
    simp only [half, two] at quiet
    real_grind
  · rw [family, ite_eq_right positive]

/-- Between `5/4` and `7/4` of a positive parameter, a sample is at least the height. -/
private theorem family_window (shape : Profile profile height) {parameter : selection.Carrier}
    {outcome : UnitInterval} (positive : lt zero parameter)
    (above : le (mul (add one (half (half one))) parameter) (unitInclusion outcome))
    (below : le (unitInclusion outcome) (mul (sub (add one one) (half (half one))) parameter)) :
    le height (family profile parameter outcome) := by
  rw [family, ite_eq_left positive]
  have lower := div_le_div_right positive above
  have upper := div_le_div_right positive below
  rw [div_mul_self _ positive] at lower upper
  exact shape.inside _ lower upper

private theorem family_measurable (shape : Profile profile height) (parameter : selection.Carrier) :
    MeasurableMap unitBorel borel (family profile parameter) := by
  by_cases positive : lt zero parameter
  · have same : family profile parameter =
        fun outcome => profile (div (unitInclusion outcome) parameter) :=
      funext fun _ => ite_eq_left positive
    rw [same]
    exact MeasurableMap.comp shape.measurable
      (measurable_div unitInclusion_measurable (MeasurableMap.constant _ _ parameter))
  · have same : family profile parameter = fun _ => zero :=
      funext fun _ => ite_eq_right positive
    rw [same]
    exact MeasurableMap.constant _ _ zero

private theorem family_nonnegative (shape : Profile profile height) (parameter : selection.Carrier)
    (outcome : UnitInterval) : le zero (family profile parameter outcome) := by
  by_cases positive : lt zero parameter
  · rw [family, ite_eq_left positive]
    exact shape.nonnegative _
  · rw [family, ite_eq_right positive]
    exact le_refl zero

/-- Every sample has a certified expectation. -/
public theorem integrable (shape : Profile profile height) (parameter : selection.Carrier) :
    ∃ value, HasRealIntegral uniform01 (family profile parameter) value := by
  obtain ⟨bound, bounded⟩ := shape.bounded
  refine (hasRealIntegral_of_ae_dominated (family_measurable shape parameter)
    (Measure.ae_of_forall fun outcome => ?_)
    (HasRealIntegral.const uniform01_isProbability (abs bound))).2
  show le (abs (family profile parameter outcome)) (abs bound)
  by_cases positive : lt zero parameter
  · rw [family, ite_eq_left positive]
    exact le_trans (bounded _) (le_abs bound)
  · rw [family, ite_eq_right positive, abs_zero]
    exact abs_nonnegative bound

/-- The uniform law gives an interval inside the unit interval its length. -/
private theorem uniform01_interval {lower upper : selection.Carrier}
    (lowerNonnegative : le zero lower) (upperBelow : le upper one) :
    uniform01 (Set.preimage unitInclusion (Icc lower upper)) =
      ENNReal.ofReal (sub upper lower) := by
  have measurable : unitBorel.Measurable (Set.preimage unitInclusion (Icc lower upper)) :=
    unitInclusion_measurable (measurable_icc lower upper)
  rw [uniform01, Measure.map_apply restrictedUnit clamp01 clamp01_measurable measurable,
    restrictedUnit, Measure.restrict_apply volume unitSet (clamp01_measurable measurable)]
  have same : Set.inter (Set.preimage clamp01 (Set.preimage unitInclusion (Icc lower upper)))
      unitSet = Icc lower upper := by
    funext value
    apply propext
    constructor
    · rintro ⟨atInterval, inside⟩
      have reading : Icc lower upper (unitInclusion (clamp01 value)) := atInterval
      rwa [clamp01_of_mem inside] at reading
    · intro member
      have inside : unitSet value :=
        ⟨le_trans lowerNonnegative member.1, le_trans member.2 upperBelow⟩
      refine ⟨?_, inside⟩
      show Icc lower upper (unitInclusion (clamp01 value))
      rw [clamp01_of_mem inside]
      exact member
  rw [same, volume_icc]

open Classical in
/-- The indicator of an interval inside the unit interval has its length for
its uniform mean. -/
private theorem hasRealIntegral_interval {lower upper : selection.Carrier}
    (lowerNonnegative : le zero lower) (ordered : le lower upper) (upperBelow : le upper one) :
    HasRealIntegral uniform01
      (fun outcome => if Icc lower upper (unitInclusion outcome) then one else zero)
      (sub upper lower) := by
  have measurableSet : unitBorel.Measurable (Set.preimage unitInclusion (Icc lower upper)) :=
    unitInclusion_measurable (measurable_icc lower upper)
  refine HasRealIntegral.of_lintegral_ofReal
    (MeasurableMap.ite measurableSet (MeasurableMap.constant _ _ one)
      (MeasurableMap.constant _ _ zero))
    (fun outcome => ?_) (by have := ordered; real_grind) ?_
  · by_cases member : Icc lower upper (unitInclusion outcome)
    · rw [ite_eq_left member]
      exact le_of_lt one_positive
    · rw [ite_eq_right member]
      exact le_refl zero
  · have indicator : (fun outcome => ENNReal.ofReal
        (if Icc lower upper (unitInclusion outcome) then one else zero)) =
        ennrealIndicator (Set.preimage unitInclusion (Icc lower upper)) fun _ => ENNReal.one := by
      funext outcome
      by_cases member : Icc lower upper (unitInclusion outcome)
      · rw [ite_eq_left member, ennrealIndicator_of_mem
          (region := Set.preimage unitInclusion (Icc lower upper)) (point := outcome) member,
          ENNReal.ofReal_one]
      · rw [ite_eq_right member, ennrealIndicator_of_not_mem
          (region := Set.preimage unitInclusion (Icc lower upper)) (point := outcome) member,
          ENNReal.ofReal_zero]
    rw [indicator, lintegral_indicator uniform01 _ measurableSet, lintegral_const,
      Measure.restrict_apply_univ, uniform01_interval lowerNonnegative upperBelow, ENNReal.one_mul]

open Classical in
/-- For a positive parameter at most `4/7`, the mean is at least the height
times half the parameter. -/
public theorem mean_lower (shape : Profile profile height) {parameter value : selection.Carrier}
    (positive : lt zero parameter)
    (small : le (mul (sub (add one one) (half (half one))) parameter) one)
    (integral : HasRealIntegral uniform01 (family profile parameter) value) :
    le (mul height (half parameter)) value := by
  have quarterPositive : lt zero (half (half one)) := half_positive (half_positive one_positive)
  have lowerNonnegative : le zero (mul (add one (half (half one))) parameter) :=
    mul_nonnegative (le_of_lt (lt_trans quarterPositive (by
      have := one_positive
      simp only [half, two]
      real_grind))) (le_of_lt positive)
  have ordered : le (mul (add one (half (half one))) parameter)
      (mul (sub (add one one) (half (half one))) parameter) := by
    refine mul_le_mul_nonnegative_right ?_ (le_of_lt positive)
    have := one_positive
    simp only [half, two]
    real_grind
  have window := (hasRealIntegral_interval lowerNonnegative ordered small).smul height
  have difference := integral.sub window
  have nonnegative := HasRealIntegral.value_nonnegative (fun outcome => by
    show le zero (sub (family profile parameter outcome)
      (mul height (if Icc (mul (add one (half (half one))) parameter)
        (mul (sub (add one one) (half (half one))) parameter) (unitInclusion outcome)
        then one else zero)))
    by_cases member : Icc (mul (add one (half (half one))) parameter)
        (mul (sub (add one one) (half (half one))) parameter) (unitInclusion outcome)
    · rw [ite_eq_left member, mul_one]
      have := family_window shape positive member.1 member.2
      real_grind
    · rw [ite_eq_right member, mul_zero, sub_zero]
      exact family_nonnegative shape parameter outcome) difference
  have width : sub (mul (sub (add one one) (half (half one))) parameter)
      (mul (add one (half (half one))) parameter) = half parameter := by
    simp only [half, two]
    real_grind
  rw [width] at nonnegative
  real_grind

private theorem positive_ae : uniform01.AE fun outcome => lt zero (unitInclusion outcome) := by
  refine Measure.NullSet.mono (uniform01_point_null zero) fun {outcome} failure => ?_
  have inside : le zero (unitInclusion outcome) ∧ le (unitInclusion outcome) one :=
    outcome.property
  exact le_antisymm (le_of_not_lt' failure) inside.1

/-- Along a curve through zero, a sample with a positive outcome stays at zero
near zero, so its right slope there is zero. -/
private theorem quiet_slope (shape : Profile profile height) {curve : selection.Carrier → carrier 1}
    {velocity : carrier 1} (start : curve zero = zeroVector 1)
    (moving : HasCurveDerivative curve velocity) {outcome : UnitInterval}
    (positive : lt zero (unitInclusion outcome)) :
    HasRightDerivative (fun step => family profile (curve step 0) outcome) zero zero := by
  obtain ⟨near, nearPositive, close⟩ := moving.near
  have speedPositive := speed_positive velocity
  obtain ⟨radius, radiusPositive, radiusNear, radiusQuiet⟩ := small_positive nearPositive
    (div_positive (half_positive positive) speedPositive)
  have quietAt : ∀ step, lt (abs step) radius → family profile (curve step 0) outcome = zero := by
    intro step small
    refine family_quiet shape ?_
    have bound := close step (lt_of_lt_of_le small radiusNear)
    rw [start] at bound
    have reading := le_trans (coordinate_le_supNorm (subVector (curve step) (zeroVector 1)) 0) bound
    have value : le (curve step 0) (abs (subVector (curve step) (zeroVector 1) 0)) := by
      show le (curve step 0) (abs (sub (curve step 0) zero))
      rw [sub_zero]
      exact le_abs _
    have scaled : lt (mul (add (supNorm velocity) one) (abs step))
        (half (unitInclusion outcome)) :=
      lt_of_lt_of_le (mul_lt_mul_positive_left small speedPositive)
        (le_trans (mul_le_mul_nonnegative_left radiusQuiet (le_of_lt speedPositive))
          (le_of_equal (mul_div_cancel _ (nonzero_of_positive speedPositive))))
    exact le_of_lt (lt_of_le_of_lt (le_trans value reading) scaled)
  intro epsilon epsilonPositive
  refine ⟨radius, radiusPositive, fun step stepPositive small => ?_⟩
  simp only [secant, zero_add]
  rw [quietAt step (by rwa [abs_of_nonnegative (le_of_lt stepPositive)]),
    quietAt zero (by rw [abs_zero]; exact radiusPositive), sub_zero, sub_self, div, zero_mul,
    abs_zero]
  exact epsilonPositive

/-- A one-coordinate vector's size is its coordinate's. -/
private theorem supNorm_one (vector : carrier 1) : supNorm vector = abs (vector 0) :=
  le_antisymm (supNorm_le (abs_nonnegative _) fun coordinate => by
      have same : coordinate = 0 := Fin.ext (Nat.lt_one_iff.mp coordinate.isLt)
      rw [same]
      exact le_refl _)
    (coordinate_le_supNorm vector 0)

/-- **A dominator is forced up near zero.** If the samples' increments at zero
are at most the displacement's size times `dominator` on a ball of some radius,
then almost every outcome `X` below three halves of the radius has
`(2X/3)·dominator X ≥ height`, that is `dominator X ≥ 3·height/(2X)`. -/
public theorem forced (shape : Profile profile height) {radius : selection.Carrier}
    {dominator : UnitInterval → selection.Carrier}
    (lipschitz : uniform01.AE fun outcome => ∀ parameter : carrier 1,
      ball (zeroVector 1) radius parameter →
        le (abs (sub (family profile (parameter 0) outcome)
            (family profile (zeroVector 1 0) outcome)))
          (mul (supNorm (subVector parameter (zeroVector 1))) (dominator outcome))) :
    uniform01.AE fun outcome => lt zero (unitInclusion outcome) →
      lt (unitInclusion outcome) (mul (add one (half one)) radius) →
        le height (mul (div (mul (add one one) (unitInclusion outcome)) (add one (add one one)))
          (dominator outcome)) := by
  refine lipschitz.mono fun outcome bounded positive below => ?_
  have threePositive : lt zero (add one (add one one)) := by
    have := one_positive
    real_grind
  obtain ⟨probe, probeValue⟩ : ∃ probe,
      probe = div (mul (add one one) (unitInclusion outcome)) (add one (add one one)) := ⟨_, rfl⟩
  have cancel : mul probe (add one (add one one)) = mul (add one one) (unitInclusion outcome) := by
    rw [probeValue]
    exact div_mul_cancel _ (nonzero_of_positive threePositive)
  have probePositive : lt zero probe := by
    rw [probeValue]
    exact div_positive (mul_positive (by have := one_positive; real_grind) positive) threePositive
  -- The probe `2X/3` lies inside the ball and puts `X` in the bump's window.
  have probeInside : ball (zeroVector 1) radius fun _ => probe := fun _ => by
    show lt (abs (sub probe zero)) radius
    rw [sub_zero, abs_of_nonnegative (le_of_lt probePositive)]
    clear probeValue
    simp only [half, two] at below
    real_grind
  have high := family_window shape (outcome := outcome) probePositive (by
      clear probeValue
      have := positive
      simp only [half, two]
      real_grind) (by
      clear probeValue
      have := positive
      simp only [half, two]
      real_grind)
  have atZero : family profile (zeroVector 1 0) outcome = zero :=
    family_quiet shape (le_of_lt (half_positive positive))
  have size : supNorm (subVector (fun _ : Fin 1 => probe) (zeroVector 1)) = probe := by
    rw [supNorm_one]
    show abs (sub probe zero) = probe
    rw [sub_zero, abs_of_nonnegative (le_of_lt probePositive)]
  have atProbe := bounded _ probeInside
  rw [atZero, sub_zero, size, abs_of_nonnegative (family_nonnegative shape _ _)] at atProbe
  rw [← probeValue]
  exact le_trans high atProbe

/-- A value at least half of a positive product and at most a quarter of it in
size cannot exist. -/
private theorem bounds_contradict {height step value : selection.Carrier}
    (product : lt zero (mul height step))
    (upper : le (abs value) (mul (half (half height)) step))
    (lower : le (mul height (half step)) value) : False := by
  have absolute := le_abs value
  simp only [half, two] at upper lower
  real_grind

/-- **The bump is undominated.** At zero, no radius and no integrable dominator
bound the samples' increments by the displacement's size times the dominator.
Every other premise of Leibniz's rule along curves holds for the bump at zero,
with slope and mean zero, so a dominator would give its mean the derivative
zero at zero; but the mean is at least `height·θ/2` for small positive `θ`. -/
public theorem undominated (shape : Profile profile height) :
    ¬∃ (radius : selection.Carrier) (dominator : UnitInterval → selection.Carrier)
      (dominatorValue : selection.Carrier), lt zero radius ∧
      (uniform01.AE fun outcome => ∀ parameter : carrier 1,
        ball (zeroVector 1) radius parameter →
          le (abs (sub (family profile (parameter 0) outcome)
              (family profile (zeroVector 1 0) outcome)))
            (mul (supNorm (subVector parameter (zeroVector 1))) (dominator outcome))) ∧
      HasRealIntegral uniform01 dominator dominatorValue := by
  rintro ⟨radius, dominator, dominatorValue, radiusPositive, lipschitz, dominatorIntegral⟩
  let mean : selection.Carrier → selection.Carrier :=
    fun parameter => Classical.choose (integrable shape parameter)
  have meanIntegral : ∀ parameter,
      HasRealIntegral uniform01 (family profile parameter) (mean parameter) :=
    fun parameter => Classical.choose_spec (integrable shape parameter)
  obtain ⟨total, _⟩ := Estimates.interchange_curves (law := uniform01)
    (family := fun parameter => family profile (parameter 0))
    (objective := fun parameter => mean (parameter 0)) (error := fun _ => zero)
    (slope := fun _ _ => zero) (dominator := dominator) (point := zeroVector 1)
    (mean := zeroVector 1) radiusPositive
    (fun parameter _ => by
      rw [add_zero]
      exact meanIntegral _)
    rfl
    (fun epsilon positive => ⟨one, one_positive, fun parameter _ => by
      show le (abs zero) (mul epsilon (supNorm (subVector parameter (zeroVector 1))))
      rw [abs_zero]
      exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative _)⟩)
    (fun _ => MeasurableMap.constant _ _ zero)
    (fun _ _ start moving => positive_ae.mono fun _ positive =>
      quiet_slope shape start moving positive)
    lipschitz dominatorIntegral
    (fun velocity => by
      have value : dotVector (zeroVector 1) velocity = zero := by
        show add zero (mul zero (velocity 0)) = zero
        rw [zero_mul, add_zero]
      rw [value]
      exact HasRealIntegral.const uniform01_isProbability zero)
  -- A derivative zero at zero would keep the mean below a quarter of the height times θ.
  have quarterPositive : lt zero (half (half height)) :=
    half_positive (half_positive shape.heightPositive)
  obtain ⟨near, nearPositive, close⟩ := total _ quarterPositive
  have widthPositive : lt zero (sub (add one one) (half (half one))) := by
    have := one_positive
    simp only [half, two]
    real_grind
  obtain ⟨step, stepPositive, stepNear, stepSmall⟩ :=
    small_positive (half_positive nearPositive) (div_positive one_positive widthPositive)
  have stepBelow : lt (supNorm fun _ : Fin 1 => step) near := by
    rw [supNorm_one, abs_of_nonnegative (le_of_lt stepPositive)]
    exact lt_of_le_of_lt stepNear (half_lt nearPositive)
  have bound := close (fun _ => step) stepBelow
  have small : le (mul (sub (add one one) (half (half one))) step) one := by
    have scaled := mul_le_mul_nonnegative_left stepSmall (le_of_lt widthPositive)
    rwa [mul_div_cancel _ (nonzero_of_positive widthPositive)] at scaled
  have lower := mean_lower shape stepPositive small (meanIntegral step)
  have quietZero : ∀ outcome, family profile zero outcome = zero := fun _ => by
    rw [family, ite_eq_right (lt_irrefl zero)]
  have atZero : mean zero = zero := (meanIntegral zero).unique
    ((HasRealIntegral.const uniform01_isProbability zero).congr fun outcome =>
      (quietZero outcome).symm)
  have reading : le (abs (sub (sub (mean (add zero step)) (mean zero)) (add zero (mul zero step))))
      (mul (half (half height)) step) := by
    have raw := le_trans (coordinate_le_supNorm _ 0) bound
    rw [supNorm_one, abs_of_nonnegative (le_of_lt stepPositive)] at raw
    exact raw
  simp only [zero_add, atZero, zero_mul, add_zero, sub_zero] at reading
  exact bounds_contradict (mul_positive shape.heightPositive stepPositive) reading lower

/-! The instance `(y − 1)²(2 − y)²` on `(1, 2)`, whose least value on
`[5/4, 7/4]` is `(1/4 · 3/4)² = 9/256`. -/

open Classical in
/-- The polynomial bump: `(y − 1)²(2 − y)²` on `(1, 2)`, zero elsewhere. -/
@[expose] public noncomputable def polynomial (value : selection.Carrier) : selection.Carrier :=
  if lt one value ∧ lt value (add one one) then
    mul (mul (sub value one) (sub value one))
      (mul (sub (add one one) value) (sub (add one one) value))
  else zero

/-- The polynomial bump's height on `[5/4, 7/4]`, `9/256`. -/
@[expose] public noncomputable def polynomialHeight : selection.Carrier :=
  mul (mul (half (half one)) (sub one (half (half one))))
    (mul (half (half one)) (sub one (half (half one))))

private theorem mul_le_one_of_le_one {left right : selection.Carrier} (leftNonnegative : le zero left)
    (leftBelow : le left one) (rightBelow : le right one) :
    le (mul left right) one :=
  le_trans (mul_le_mul_nonnegative_left rightBelow leftNonnegative)
    (by rw [mul_one]; exact leftBelow)

private theorem mul_self_le_mul_self' {left right : selection.Carrier} (leftNonnegative : le zero left)
    (ordered : le left right) : le (mul left left) (mul right right) :=
  le_trans (mul_le_mul_nonnegative_left ordered leftNonnegative)
    (mul_le_mul_nonnegative_right ordered (le_trans leftNonnegative ordered))

/-- The polynomial is a bump profile with height `9/256`. -/
public theorem polynomial_profile : Profile polynomial polynomialHeight where
  measurable := MeasurableMap.ite (measurable_ioo one (add one one))
    (measurable_mul
      (measurable_mul (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant _ _ one))
        (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant _ _ one)))
      (measurable_mul
        (measurable_sub (MeasurableMap.constant _ _ (add one one)) (MeasurableMap.identity borel))
        (measurable_sub (MeasurableMap.constant _ _ (add one one)) (MeasurableMap.identity borel))))
    (MeasurableMap.constant _ _ zero)
  bounded := ⟨one, fun value => by
    by_cases inside : lt one value ∧ lt value (add one one)
    · rw [polynomial, ite_eq_left inside]
      have nearNonnegative : le zero (sub value one) := by have := inside.1; real_grind
      have nearBelow : le (sub value one) one := by have := inside.2; real_grind
      have farNonnegative : le zero (sub (add one one) value) := by have := inside.2; real_grind
      have farBelow : le (sub (add one one) value) one := by have := inside.1; real_grind
      rw [abs_of_nonnegative (mul_nonnegative (mul_self_nonnegative _) (mul_self_nonnegative _))]
      exact mul_le_one_of_le_one (mul_self_nonnegative _)
        (mul_le_one_of_le_one nearNonnegative nearBelow nearBelow)
        (mul_le_one_of_le_one farNonnegative farBelow farBelow)
    · rw [polynomial, ite_eq_right inside, abs_zero]
      exact le_of_lt one_positive⟩
  nonnegative := fun value => by
    by_cases inside : lt one value ∧ lt value (add one one)
    · rw [polynomial, ite_eq_left inside]
      exact mul_nonnegative (mul_self_nonnegative _) (mul_self_nonnegative _)
    · rw [polynomial, ite_eq_right inside]
      exact le_refl zero
  outside := fun value outside => by rw [polynomial, ite_eq_right outside]
  heightPositive := by
    have quarter : lt zero (half (half one)) := half_positive (half_positive one_positive)
    have rest : lt zero (sub one (half (half one))) := by
      have := one_positive
      simp only [half, two]
      real_grind
    exact mul_positive (mul_positive quarter rest) (mul_positive quarter rest)
  inside := fun value above below => by
    have inside : lt one value ∧ lt value (add one one) := by
      have := one_positive
      simp only [half, two] at above below
      constructor <;> real_grind
    rw [polynomial, ite_eq_left inside]
    -- With `a = y − 1` in `[1/4, 3/4]`, `a·(1 − a) ≥ 1/4 · 3/4`.
    have least : le (mul (half (half one)) (sub one (half (half one))))
        (mul (sub value one) (sub (add one one) value)) := by
      have gap : le zero (mul (sub (sub value one) (half (half one)))
          (sub (sub (add one one) value) (half (half one)))) :=
        mul_nonnegative (by real_grind) (by real_grind)
      real_grind
    have leastNonnegative : le zero (mul (half (half one)) (sub one (half (half one)))) :=
      le_of_lt (mul_positive (half_positive (half_positive one_positive)) (by
        have := one_positive
        simp only [half, two]
        real_grind))
    refine le_trans (mul_self_le_mul_self' leastNonnegative least) (le_of_equal ?_)
    real_grind

/-- **The polynomial bump is undominated** at zero. -/
public theorem polynomial_undominated :
    ¬∃ (radius : selection.Carrier) (dominator : UnitInterval → selection.Carrier)
      (dominatorValue : selection.Carrier), lt zero radius ∧
      (uniform01.AE fun outcome => ∀ parameter : carrier 1,
        ball (zeroVector 1) radius parameter →
          le (abs (sub (family polynomial (parameter 0) outcome)
              (family polynomial (zeroVector 1 0) outcome)))
            (mul (supNorm (subVector parameter (zeroVector 1))) (dominator outcome))) ∧
      HasRealIntegral uniform01 dominator dominatorValue :=
  undominated polynomial_profile

end Bump

/-! ### The kink through curves -/

namespace Kink

/-- **The kink is unlinear.** Read at a one-coordinate parameter on its point
mass, every sample has right slope `|v|` along every curve through zero with
velocity `v`, and moves by at most the displacement's size. These are the
premises of Leibniz's rule along curves, but for `linear`: no pairing with a
fixed vector gives `|v|`. -/
public theorem unlinear :
    (∀ (curve : selection.Carrier → carrier 1) (velocity : carrier 1),
      curve zero = zeroVector 1 → HasCurveDerivative curve velocity →
        HasRightDerivative (fun step => family (curve step 0) ()) zero (abs (velocity 0))) ∧
      (∀ parameter : carrier 1,
        le (abs (sub (family (parameter 0) ()) (family (zeroVector 1 0) ())))
          (mul (supNorm (subVector parameter (zeroVector 1))) one)) ∧
      ¬∃ mean : carrier 1, ∀ velocity : carrier 1,
        HasRealIntegral (Measure.dirac point ()) (fun _ => abs (velocity 0))
          (dotVector mean velocity) := by
  refine ⟨fun curve velocity start moving =>
      abs_right_of_vanishing (path := fun step => curve step 0)
        (by
          show curve zero 0 = zero
          rw [start]
          rfl)
        (moving 0),
    fun parameter => ?_, fun ⟨mean, linear⟩ => ?_⟩
  · show le (abs (sub (abs (parameter 0)) (abs zero)))
      (mul (supNorm (subVector parameter (zeroVector 1))) one)
    rw [abs_zero, sub_zero, abs_of_nonnegative (abs_nonnegative _), mul_one]
    have reading := coordinate_le_supNorm (subVector parameter (zeroVector 1)) 0
    rwa [show subVector parameter (zeroVector 1) 0 = parameter 0 from sub_zero _] at reading
  · -- At the velocities one and minus one the means would be `mean 0` and `-mean 0`.
    have reading : ∀ value : selection.Carrier, abs value = add zero (mul (mean 0) value) :=
      fun value => by
        have atom : HasRealIntegral (Measure.dirac point ()) (fun _ => abs value) (abs value) :=
          hasRealIntegral_dirac point () (fun _ => Space.discrete_measurable _)
        exact atom.unique (linear fun _ => value)
    have up := reading one
    have down := reading (neg one)
    rw [abs_of_nonnegative (le_of_lt one_positive)] at up
    rw [abs_neg, abs_of_nonnegative (le_of_lt one_positive)] at down
    have := one_positive
    real_grind

end Kink

end Probability.Inference.Derivative.Continuous
