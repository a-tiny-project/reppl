module

public import Probability.Analysis.Real.FiniteVector.Compact
public import Probability.Analysis.Real.FiniteVector.Derivative
public import Probability.Analysis.Real.Sided
import Probability.Real.Grind

/-! Curves through a point, and the total derivative they detect.

A curve has a velocity at zero when each coordinate has the ordinary
derivative there. As a map of one coordinate it then has a total derivative,
the line map of its velocity, so by the chain rule a map with a total
derivative at the curve's point has, along the curve, that derivative applied
to the velocity (`HasFrechetDerivative.comp_curve`).

In finite dimension the converse holds (`hasFrechetDerivative_of_curves`).
Suppose a fixed linear map gives, at a side of zero, the derivative of a map
along every curve through a point with a velocity, applied to that velocity.
Then it is the map's total derivative at the point. The proof is by
contradiction. Displacements on which the linear map fails to approximate the
map would shrink to zero. Their directions have a convergent subsequence by
Bolzano–Weierstrass, and their sizes a falling one, so one curve passes through
every displacement of the subsequence, with the limit direction for its
velocity. Along that curve the derivative the hypothesis gives contradicts the
failure. The curve is not continuous away from zero, and need not be, so the
hypothesis asks nothing of the map between the displacements.

Lines do not suffice. The indicator of the parabola y = x² without the origin
vanishes near zero along every line through the origin. So its derivative
along each line there is zero, linear and continuous in the direction, yet the
indicator is one at points of the parabola arbitrarily near the origin, and it
has no total derivative there (`Lines.not_frechet`). This bears only on
criteria that read lines through the point and nothing more: not on criteria
with uniformity across directions or continuity near the point.
-/

set_option autoImplicit false

namespace Probability.Analysis.Real

open Probability.Real.Construction.Dedekind

/-- Finitely many properties near zero hold together near zero. -/
public theorem NearZero.forall_fin {count : Nat}
    {property : Fin count → selection.Carrier → Prop}
    (near : ∀ index, NearZero (property index)) :
    NearZero fun step => ∀ index, property index step := by
  have listed : ∀ indices : List (Fin count),
      NearZero fun step => ∀ index ∈ indices, property index step := by
    intro indices
    induction indices with
    | nil => exact NearZero.of_forall fun _ _ member => False.elim (List.not_mem_nil member)
    | cons first rest induction =>
        refine NearZero.mono (NearZero.and (near first) induction)
          fun step holds index member => ?_
        rcases List.mem_cons.mp member with equal | inRest
        · rw [equal]
          exact holds.1
        · exact holds.2 index inRest
  exact NearZero.mono (listed (List.finRange count)) fun _ holds index =>
    holds index (List.mem_finRange index)

end Probability.Analysis.Real

namespace Probability.Analysis.Real.FiniteVector

open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real

noncomputable section

/-- A curve has `velocity` at zero: each coordinate has the ordinary derivative
there. -/
@[expose] public def HasCurveDerivative {dimension : Nat}
    (curve : selection.Carrier → carrier dimension) (velocity : carrier dimension) : Prop :=
  ∀ coordinate, HasDerivative (fun step => curve step coordinate) zero (velocity coordinate)

/-- The line map of a velocity: a step goes to that multiple of the velocity. -/
@[expose] public def BoundedLinear.line {dimension : Nat} (velocity : carrier dimension) :
    BoundedLinear 1 dimension where
  map := fun step => scaleVector (step ⟨0, Nat.zero_lt_one⟩) velocity
  additive := fun _ _ => funext fun _ => add_mul _ _ _
  homogeneous := fun _ _ => funext fun _ => mul_assoc _ _ _
  bound := supNorm velocity
  boundNonnegative := supNorm_nonnegative velocity
  bounded := fun step => by
    rw [supNorm_scaleVector, mul_comm (abs _)]
    exact mul_le_mul_nonnegative_left (coordinate_le_supNorm step _)
      (supNorm_nonnegative velocity)

/-- A difference the step times a quotient recovers, less the step times a
value, is the step times the quotient less the value. -/
private theorem factor_step {difference quotient value step : selection.Carrier}
    (cancel : mul step quotient = difference) :
    sub difference (mul step value) = mul step (sub quotient value) := by
  rw [← cancel]
  real_grind

private theorem half_lt {value : selection.Carrier} (positive : lt zero value) :
    lt (half value) value := by
  simp only [half, two]
  real_grind

private theorem lt_add_one (value : selection.Carrier) : lt value (add value one) := by
  have := one_positive
  real_grind

/-- A difference whose quotient by a nonzero step is within one of a slope
is at most the step's size times one more than a bound on the slope. -/
private theorem abs_le_of_quotient {difference step slope bound : selection.Carrier}
    (nonzero : step ≠ zero) (close : lt (abs (sub (div difference step) slope)) one)
    (slopeBound : le (abs slope) bound) :
    le (abs difference) (mul (add bound one) (abs step)) := by
  have quotientBound : le (abs (div difference step)) (add bound one) := by
    have split := abs_add_le (sub (div difference step) slope) slope
    rw [sub_add_cancel] at split
    refine le_trans split ?_
    rw [add_comm bound one]
    exact add_le_add (le_of_lt close) slopeBound
  rw [← mul_div_cancel difference nonzero, abs_mul, mul_comm (add bound one)]
  exact mul_le_mul_nonnegative_left quotientBound (abs_nonnegative step)

/-- A curve with a velocity at zero stays, near zero, within one more than the
velocity's size times the step of its point. -/
public theorem HasCurveDerivative.near {dimension : Nat}
    {curve : selection.Carrier → carrier dimension} {velocity : carrier dimension}
    (moving : HasCurveDerivative curve velocity) :
    NearZero fun step => le (supNorm (subVector (curve step) (curve zero)))
      (mul (add (supNorm velocity) one) (abs step)) := by
  have speedNonnegative : le zero (add (supNorm velocity) one) :=
    add_nonnegative (supNorm_nonnegative velocity) (le_of_lt one_positive)
  obtain ⟨radius, radiusPositive, close⟩ := NearZero.forall_fin fun coordinate =>
    (show NearZero fun step => le (abs (sub (curve step coordinate) (curve zero coordinate)))
        (mul (add (supNorm velocity) one) (abs step)) from by
      obtain ⟨radius, radiusPositive, close⟩ := moving coordinate one one_positive
      refine ⟨radius, radiusPositive, fun step small => ?_⟩
      show le (abs (sub (curve step coordinate) (curve zero coordinate)))
        (mul (add (supNorm velocity) one) (abs step))
      by_cases vanishes : step = zero
      · rw [vanishes, sub_self, abs_zero, mul_zero]
        exact le_refl zero
      · have near := close step vanishes small
        simp only [secant, zero_add] at near
        exact abs_le_of_quotient vanishes near (coordinate_le_supNorm velocity coordinate))
  exact ⟨radius, radiusPositive, fun step small => supNorm_le
    (mul_nonnegative speedNonnegative (abs_nonnegative step)) (close step small)⟩

/-- A curve with a velocity at zero is, as a map of one coordinate, totally
differentiable there, with the line map of its velocity. -/
public theorem HasCurveDerivative.frechet {dimension : Nat}
    {curve : selection.Carrier → carrier dimension} {velocity : carrier dimension}
    (moving : HasCurveDerivative curve velocity) :
    HasFrechetDerivative (fun step => curve (step ⟨0, Nat.zero_lt_one⟩)) (zeroVector 1)
      (BoundedLinear.line velocity) := by
  intro epsilon positive
  obtain ⟨radius, radiusPositive, close⟩ := NearZero.forall_fin fun coordinate =>
    (show NearZero fun step => step ≠ zero → lt (abs (sub
        (secant (fun parameter => curve parameter coordinate) zero step) (velocity coordinate)))
        epsilon from
      let ⟨radius, radiusPositive, close⟩ := moving coordinate epsilon positive
      ⟨radius, radiusPositive, fun step small nonzero => close step nonzero small⟩)
  refine ⟨radius, radiusPositive, fun displacement small => ?_⟩
  let step := displacement ⟨0, Nat.zero_lt_one⟩
  have stepSmall : lt (abs step) radius :=
    lt_of_le_of_lt (coordinate_le_supNorm displacement _) small
  apply supNorm_le (mul_nonnegative (le_of_lt positive) (supNorm_nonnegative displacement))
  intro coordinate
  show le (abs (sub (sub (curve (add zero step) coordinate) (curve zero coordinate))
    (mul step (velocity coordinate)))) (mul epsilon (supNorm displacement))
  rw [zero_add]
  by_cases vanishes : step = zero
  · rw [vanishes, sub_self, zero_mul, sub_zero, abs_zero]
    exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative displacement)
  · have near : lt (abs (sub (div (sub (curve step coordinate) (curve zero coordinate)) step)
        (velocity coordinate))) epsilon := by
      have secantNear := close step stepSmall coordinate vanishes
      simp only [secant, zero_add] at secantNear
      exact secantNear
    rw [factor_step (mul_div_cancel _ vanishes), abs_mul]
    refine le_trans (mul_le_mul_nonnegative_left (le_of_lt near) (abs_nonnegative step)) ?_
    rw [mul_comm (abs step) epsilon]
    exact mul_le_mul_nonnegative_left (coordinate_le_supNorm displacement _) (le_of_lt positive)

/-- Along a curve with a velocity, a map with a total derivative at the curve's
point has that derivative applied to the velocity. -/
public theorem HasFrechetDerivative.comp_curve {source target : Nat}
    {function : carrier source → carrier target} {curve : selection.Carrier → carrier source}
    {velocity : carrier source} {derivative : BoundedLinear source target}
    (differentiable : HasFrechetDerivative function (curve zero) derivative)
    (moving : HasCurveDerivative curve velocity) (coordinate : Fin target) :
    HasDerivative (fun step => function (curve step) coordinate) zero
      (derivative.map velocity coordinate) := by
  have composite := HasFrechetDerivative.comp
    (inner := fun step => curve (step ⟨0, Nat.zero_lt_one⟩)) (point := zeroVector 1)
    differentiable moving.frechet
  have origin : addVector (zeroVector 1) (scaleVector zero fun _ => one) = zeroVector 1 :=
    funext fun _ => by
      show add zero (mul zero one) = zero
      rw [zero_mul, add_zero]
  rw [← origin] at composite
  have along : HasDerivative
      (fun parameter => function (curve (add zero (mul parameter one))) coordinate) zero
      (derivative.map (scaleVector one velocity) coordinate) := composite.along coordinate
  have still : (fun parameter => function (curve (add zero (mul parameter one))) coordinate) =
      fun step => function (curve step) coordinate :=
    funext fun parameter => by rw [zero_add, mul_one]
  have unit : scaleVector one velocity = velocity := funext fun _ => one_mul _
  rw [still, unit] at along
  exact along

/-! ### Curves detect the total derivative -/

/-- What a linear map misses of a map's increment at a displacement. -/
private def residual {source target : Nat} (function : carrier source → carrier target)
    (point : carrier source) (derivative : BoundedLinear source target)
    (displacement : carrier source) : carrier target :=
  subVector (subVector (function (addVector point displacement)) (function point))
    (derivative.map displacement)

private theorem supNorm_zeroVector (dimension : Nat) : supNorm (zeroVector dimension) = zero :=
  le_antisymm (supNorm_le (le_refl zero) fun _ => by
    show le (abs zero) zero
    rw [abs_zero]
    exact le_refl zero) (supNorm_nonnegative _)

/-- A linear map misses nothing at the zero displacement. -/
private theorem residual_zero {source target : Nat} (function : carrier source → carrier target)
    (point : carrier source) (derivative : BoundedLinear source target) :
    residual function point derivative (zeroVector source) = zeroVector target := by
  have still : addVector point (zeroVector source) = point := funext fun _ => add_zero _
  have fixed : derivative.map (zeroVector source) = zeroVector target := by
    have cancel := derivative.map_sub (zeroVector source) (zeroVector source)
    have same : subVector (zeroVector source) (zeroVector source) = zeroVector source :=
      funext fun _ => sub_self _
    rw [same] at cancel
    rw [cancel]
    funext _
    exact sub_self _
  funext coordinate
  simp only [residual, still, fixed]
  show sub (sub (function point coordinate) (function point coordinate)) zero = zero
  rw [sub_self, sub_zero]

/-- A displacement the linear map fails to approximate is not zero. -/
private theorem failing_positive {source target : Nat}
    {function : carrier source → carrier target} {point : carrier source}
    {derivative : BoundedLinear source target} {epsilon : selection.Carrier}
    {displacement : carrier source}
    (failing : lt (mul epsilon (supNorm displacement))
      (supNorm (residual function point derivative displacement))) :
    lt zero (supNorm displacement) := by
  refine lt_of_not_le fun nonpositive => ?_
  have vanishes : displacement = zeroVector source :=
    eq_of_supNorm_sub_nonpositive (by rwa [subVector_zero])
  rw [vanishes, residual_zero, supNorm_zeroVector, supNorm_zeroVector, mul_zero] at failing
  exact lt_irrefl _ failing

/-- Displacements that the linear map fails to approximate, inside every
radius, make a sequence of positive sizes falling to zero. -/
private theorem exists_failing_sequence {source target : Nat}
    {function : carrier source → carrier target} {point : carrier source}
    {derivative : BoundedLinear source target} {epsilon : selection.Carrier}
    (failing : ∀ radius, lt zero radius → ∃ displacement, lt (supNorm displacement) radius ∧
      lt (mul epsilon (supNorm displacement))
        (supNorm (residual function point derivative displacement))) :
    ∃ displacements : Nat → carrier source,
      (∀ position, lt zero (supNorm (displacements position))) ∧
        Probability.Analysis.Real.ConvergesTo (fun position => supNorm (displacements position))
          zero ∧
        ∀ position, lt (mul epsilon (supNorm (displacements position)))
          (supNorm (residual function point derivative (displacements position))) := by
  have radii : ∀ position : Nat,
      lt zero (inverse (selection.ofRat ((position + 1 : Nat) : Rat))) := by
    intro position
    apply inverse_of_positive_positive
    have embedded := (ofRat_lt_iff 0 ((position + 1 : Nat) : Rat)).mpr
      (Rat.natCast_pos.mpr (Nat.succ_pos position))
    rwa [ofRat_zero] at embedded
  have spec := fun position => Classical.choose_spec (failing _ (radii position))
  refine ⟨fun position => Classical.choose (failing _ (radii position)),
    fun position => failing_positive (spec position).2, ?_, fun position => (spec position).2⟩
  exact convergesTo_of_le_inverse (le_of_lt one_positive)
    (fun _ => supNorm_nonnegative _) fun position => by
      rw [one_mul]
      exact le_of_lt (spec position).1

/-- The difference quotient over a positive step, from a derivative at either
side. -/
private theorem positive_steps {side : Side} {function : selection.Carrier → selection.Carrier}
    {point slope : selection.Carrier} (differentiable : HasDerivativeOn side function point slope)
    {epsilon : selection.Carrier} (positive : lt zero epsilon) :
    NearZero fun step => lt zero step →
      lt (abs (sub (secant function point step) slope)) epsilon := by
  obtain ⟨radius, radiusPositive, close⟩ := differentiable epsilon positive
  refine ⟨radius, radiusPositive, fun step small stepPositive => ?_⟩
  have near : lt (abs (sub (secant function point (side.along step)) slope)) epsilon :=
    close step (nonzero_of_positive stepPositive) small
  have reached : side.along step = step := by
    cases side
    · rfl
    · exact abs_of_nonnegative (le_of_lt stepPositive)
  rwa [reached] at near

/-- A curve leaving the point along `step` times a heading has the heading for
its difference quotient at every nonzero step. -/
private theorem secant_heading {dimension : Nat} (point : carrier dimension)
    (heading : selection.Carrier → carrier dimension) (coordinate : Fin dimension)
    {step : selection.Carrier} (nonzero : step ≠ zero) :
    secant (fun parameter => addVector point (scaleVector parameter (heading parameter))
      coordinate) zero step = heading step coordinate := by
  simp only [secant, addVector, scaleVector]
  rw [zero_add, zero_mul, add_zero,
    show sub (add (point coordinate) (mul step (heading step coordinate))) (point coordinate) =
      mul (heading step coordinate) step by real_grind,
    div, mul_assoc, mul_inverse_cancel nonzero, mul_one]

/-- What the linear map misses at one coordinate, from the difference quotient
along a curve and the linear map's error at the curve's direction. -/
private theorem residual_lt {first second slope value step epsilon : selection.Carrier}
    (stepPositive : lt zero step)
    (secantClose : lt (abs (sub (div (sub first second) step) slope)) (half epsilon))
    (slopeClose : lt (abs (sub slope value)) (half epsilon)) :
    lt (abs (sub (sub first second) (mul step value))) (mul epsilon step) := by
  have split : sub (div (sub first second) step) value =
      add (sub (div (sub first second) step) slope) (sub slope value) := by
    real_grind
  rw [factor_step (mul_div_cancel _ (nonzero_of_positive stepPositive)), split, abs_mul,
    abs_of_nonnegative (le_of_lt stepPositive), mul_comm epsilon step]
  refine mul_lt_mul_positive_left ?_ stepPositive
  rw [← add_half epsilon]
  exact lt_of_le_of_lt (abs_add_le _ _) (add_lt_add secantClose slopeClose)

/-- **Curves detect the total derivative.** In finite dimension, a linear map
that gives, at a side of zero, the derivative of a map along every curve
through a point with a velocity, applied to that velocity, is the map's total
derivative at the point. -/
public theorem hasFrechetDerivative_of_curves {source target : Nat} (side : Side)
    {function : carrier source → carrier target} {point : carrier source}
    {derivative : BoundedLinear source target}
    (curves : ∀ (curve : selection.Carrier → carrier source) (velocity : carrier source),
      curve zero = point → HasCurveDerivative curve velocity → ∀ coordinate,
        HasDerivativeOn side (fun step => function (curve step) coordinate) zero
          (derivative.map velocity coordinate)) :
    HasFrechetDerivative function point derivative := by
  classical
  intro epsilon epsilonPositive
  refine Classical.byContradiction fun failure => ?_
  have failing : ∀ radius, lt zero radius → ∃ displacement,
      lt (supNorm displacement) radius ∧ lt (mul epsilon (supNorm displacement))
        (supNorm (residual function point derivative displacement)) := by
    intro radius radiusPositive
    refine Classical.byContradiction fun none =>
      failure ⟨radius, radiusPositive, fun displacement small => ?_⟩
    exact Classical.byContradiction fun exceeds =>
      none ⟨displacement, small, lt_of_not_le exceeds⟩
  obtain ⟨displacements, displacementPositive, shrinking, bad⟩ :=
    exists_failing_sequence failing
  -- The directions have a convergent subsequence, and its sizes a falling one.
  let direction := fun position =>
    scaleVector (inverse (supNorm (displacements position))) (displacements position)
  have unit : ∀ position, le (supNorm (direction position)) one := fun position => by
    show le (supNorm (scaleVector (inverse (supNorm (displacements position)))
      (displacements position))) one
    rw [supNorm_scaleVector, abs_of_nonnegative
      (le_of_lt (inverse_of_positive_positive (displacementPositive position))),
      inverse_mul_cancel (nonzero_of_positive (displacementPositive position))]
    exact le_refl one
  obtain ⟨first, limit, firstIncreasing, firstConverges⟩ :=
    FiniteVector.exists_convergent_subsequence unit
  obtain ⟨second, secondIncreasing, falling⟩ := exists_strictly_decreasing_subsequence
    (values := fun position => supNorm (displacements (first position)))
    (fun position => displacementPositive (first position))
    (shrinking.subsequence firstIncreasing)
  let index := fun position => first (second position)
  let time := fun position => supNorm (displacements (index position))
  let velocityAt := fun position => direction (index position)
  have timePositive : ∀ position, lt zero (time position) := fun position =>
    displacementPositive (index position)
  have timeFalling : StrictlyDecreasing time := falling
  have timeShrinks : Probability.Analysis.Real.ConvergesTo time zero :=
    shrinking.subsequence (firstIncreasing.comp secondIncreasing)
  have velocityConverges : ConvergesTo velocityAt limit :=
    firstConverges.subsequence secondIncreasing
  -- One curve passes through every displacement of the subsequence.
  let heading : selection.Carrier → carrier source := fun step =>
    if found : ∃ position, time position = step then velocityAt (Classical.choose found)
    else limit
  let path : selection.Carrier → carrier source := fun step =>
    addVector point (scaleVector step (heading step))
  have pathZero : path zero = point := funext fun coordinate => by
    show add (point coordinate) (mul zero (heading zero coordinate)) = point coordinate
    rw [zero_mul, add_zero]
  have scaled : ∀ position,
      scaleVector (time position) (velocityAt position) = displacements (index position) :=
    fun position => funext fun coordinate => by
      show mul (time position) (mul (inverse (time position))
        (displacements (index position) coordinate)) = displacements (index position) coordinate
      rw [← mul_assoc, mul_inverse_cancel (nonzero_of_positive (timePositive position)), one_mul]
  have pathAt : ∀ position,
      path (time position) = addVector point (displacements (index position)) := by
    intro position
    have found : ∃ other, time other = time position := ⟨position, rfl⟩
    have chosen : Classical.choose found = position :=
      timeFalling.injective (Classical.choose_spec found)
    show addVector point (scaleVector (time position) (heading (time position))) = _
    have headed : heading (time position) = velocityAt position := by
      show (if found : ∃ other, time other = time position then
        velocityAt (Classical.choose found) else limit) = velocityAt position
      rw [dite_eq_left found, chosen]
    rw [headed, scaled position]
  have moving : HasCurveDerivative path limit := by
    intro coordinate tolerance tolerancePositive
    obtain ⟨stage, close⟩ := velocityConverges tolerance tolerancePositive
    refine ⟨time stage, timePositive stage, fun step nonzero small => ?_⟩
    show lt (abs (sub (secant (fun parameter => addVector point
      (scaleVector parameter (heading parameter)) coordinate) zero step) (limit coordinate)))
      tolerance
    rw [secant_heading point heading coordinate nonzero]
    by_cases found : ∃ position, time position = step
    · have reached := Classical.choose_spec found
      have late : stage ≤ Classical.choose found := Nat.le_of_not_lt fun early => by
        have before : lt (time stage) (time (Classical.choose found)) := timeFalling.lt early
        rw [reached] at before
        exact lt_irrefl _ (lt_trans before (lt_of_le_of_lt (le_abs step) small))
      show lt (abs (sub ((if found : ∃ position, time position = step then
        velocityAt (Classical.choose found) else limit) coordinate) (limit coordinate))) tolerance
      rw [dite_eq_left found]
      exact close _ late coordinate
    · show lt (abs (sub ((if found : ∃ position, time position = step then
        velocityAt (Classical.choose found) else limit) coordinate) (limit coordinate))) tolerance
      rw [dite_eq_right found, sub_self, abs_zero]
      exact tolerancePositive
  -- Along that curve the hypothesis gives the derivative; the failure contradicts it.
  have along := curves path limit pathZero moving
  have halfPositive := half_positive epsilonPositive
  obtain ⟨radius, radiusPositive, near⟩ := NearZero.forall_fin fun coordinate =>
    positive_steps (along coordinate) halfPositive
  let bound := add derivative.bound one
  have boundPositive : lt zero bound := lt_of_lt_of_le one_positive (by
    have raised := add_le_add derivative.boundNonnegative (le_refl one)
    rwa [zero_add] at raised)
  obtain ⟨stage, close⟩ := velocityConverges (div (half epsilon) bound)
    (div_positive halfPositive boundPositive)
  obtain ⟨timeStage, timeClose⟩ := timeShrinks radius radiusPositive
  let position := max stage timeStage
  have small : lt (abs (sub (time position) zero)) radius :=
    timeClose position (Nat.le_max_right stage timeStage)
  rw [sub_zero] at small
  refine lt_irrefl _ (lt_trans (bad (index position)) ?_)
  apply supNorm_lt (mul_positive epsilonPositive (timePositive position))
  intro coordinate
  have secantAt : secant (fun step => function (path step) coordinate) zero (time position) =
      div (sub (function (addVector point (displacements (index position))) coordinate)
        (function point coordinate)) (time position) := by
    simp only [secant]
    rw [zero_add, pathAt position, pathZero]
  have secantClose : lt (abs (sub (secant (fun step => function (path step) coordinate) zero
      (time position)) (derivative.map limit coordinate))) (half epsilon) :=
    near (time position) small coordinate (timePositive position)
  rw [secantAt] at secantClose
  have slopeClose : lt (abs (sub (derivative.map limit coordinate)
      (derivative.map (velocityAt position) coordinate))) (half epsilon) := by
    have within : lt (supNorm (subVector (velocityAt position) limit)) (div (half epsilon) bound) :=
      (ball_iff_supNorm (div_positive halfPositive boundPositive)).mp
        (close position (Nat.le_max_left stage timeStage))
    refine lt_of_le_of_lt (coordinate_le_supNorm (subVector (derivative.map limit)
      (derivative.map (velocityAt position))) coordinate) ?_
    refine lt_of_le_of_lt (derivative.bounded_sub limit (velocityAt position)) ?_
    rw [supNorm_sub_comm]
    refine lt_of_le_of_lt (mul_le_mul_nonnegative_left (le_of_lt within)
      derivative.boundNonnegative) ?_
    exact lt_of_lt_of_le (mul_lt_mul_positive_right (lt_add_one derivative.bound)
        (div_positive halfPositive boundPositive))
      (le_of_equal (mul_div_cancel _ (nonzero_of_positive boundPositive)))
  have linear : derivative.map (displacements (index position)) coordinate =
      mul (time position) (derivative.map (velocityAt position) coordinate) := by
    rw [← scaled position, derivative.homogeneous]
    rfl
  show lt (abs (sub (sub (function (addVector point (displacements (index position))) coordinate)
      (function point coordinate)) (derivative.map (displacements (index position)) coordinate)))
    (mul epsilon (time position))
  rw [linear]
  exact residual_lt (timePositive position) secantClose slopeClose

/-! ### Lines do not suffice -/

namespace Lines

open Classical in
/-- The indicator of the parabola y = x² with the origin removed. -/
@[expose] public def parabola (value : carrier 2) : carrier 1 := fun _ =>
  if value 1 = mul (value 0) (value 0) ∧ value 0 ≠ zero then one else zero

/-- Near zero, each line through the origin misses the parabola. -/
private theorem off_parabola (direction : carrier 2) :
    NearZero fun step => step ≠ zero → parabola (scaleVector step direction) 0 = zero := by
  by_cases flat : direction 1 = zero
  · refine NearZero.of_forall fun step _ => ite_eq_right ?_
    rintro ⟨on, off⟩
    have vanishing : mul (scaleVector step direction 0) (scaleVector step direction 0) = zero := by
      rw [← on]
      show mul step (direction 1) = zero
      rw [flat, mul_zero]
    rcases mul_eq_zero_iff.mp vanishing with vanished | vanished <;> exact off vanished
  · let size := add (mul (direction 0) (direction 0)) one
    have sizePositive : lt zero size := lt_of_lt_of_le one_positive (by
      have raised := add_le_add (mul_self_nonnegative (direction 0)) (le_refl one)
      rwa [zero_add] at raised)
    refine ⟨div (abs (direction 1)) size,
      div_positive (abs_positive_of_nonzero flat) sizePositive, fun step small nonzero => ite_eq_right ?_⟩
    rintro ⟨on, _⟩
    -- On the parabola, the line's second coordinate is the step times the square.
    have cancelled : direction 1 = mul step (mul (direction 0) (direction 0)) := by
      apply mul_left_cancel_of_nonzero nonzero
      have onLine : mul step (direction 1) =
          mul (mul step (direction 0)) (mul step (direction 0)) := on
      rw [onLine]
      real_grind
    -- Then the second coordinate is below its own magnitude.
    have scaledSmall := mul_lt_mul_positive_right small sizePositive
    rw [div_mul_cancel _ (nonzero_of_positive sizePositive)] at scaledSmall
    have reached : le (abs (direction 1)) (mul (abs step) size) := by
      rw [cancelled, abs_mul, abs_of_nonnegative (mul_self_nonnegative (direction 0))]
      refine mul_le_mul_nonnegative_left ?_ (abs_nonnegative step)
      have := one_positive
      simp only [size]
      real_grind
    exact lt_irrefl _ (lt_of_le_of_lt reached scaledSmall)

/-- **Lines do not suffice.** Along every line through the origin, the
parabola's indicator has derivative zero there, the value of the zero linear
map; yet it has no total derivative there, for any linear map. -/
public theorem not_frechet :
    (∀ direction : carrier 2,
      HasDerivative (fun step => parabola (scaleVector step direction) 0) zero zero) ∧
      ∀ derivative : BoundedLinear 2 1, ¬HasFrechetDerivative parabola (zeroVector 2) derivative := by
  refine ⟨fun direction epsilon positive => ?_, fun derivative differentiable => ?_⟩
  · obtain ⟨radius, radiusPositive, off⟩ := off_parabola direction
    refine ⟨radius, radiusPositive, fun step nonzero small => ?_⟩
    have atOrigin : parabola (scaleVector zero direction) 0 = zero := by
      refine ite_eq_right ?_
      rintro ⟨_, off⟩
      exact off (zero_mul _)
    simp only [secant]
    rw [zero_add, off step small nonzero, atOrigin, sub_self, div, zero_mul, sub_self, abs_zero]
    exact positive
  · -- A total derivative would keep the indicator below one half near the origin.
    obtain ⟨radius, radiusPositive, close⟩ := differentiable one one_positive
    let size := add derivative.bound one
    have sizePositive : lt zero size := lt_of_lt_of_le one_positive (by
      have raised := add_le_add derivative.boundNonnegative (le_refl one)
      rwa [zero_add] at raised)
    obtain ⟨cap, capPositive, capOne, capShare⟩ := small_positive one_positive
      (div_positive (half_positive one_positive) sizePositive)
    obtain ⟨step, stepPositive, stepHalf, stepCap⟩ :=
      small_positive (half_positive radiusPositive) capPositive
    have stepOne : le step one := le_trans stepCap capOne
    let onParabola : carrier 2 := fun coordinate =>
      if coordinate.val = 0 then step else mul step step
    have first : onParabola 0 = step := ite_eq_left rfl
    have second : onParabola 1 = mul step step := ite_eq_right (by decide)
    have sizeBound : le (supNorm onParabola) step :=
      supNorm_le (le_of_lt stepPositive) fun coordinate => by
        show le (abs (if coordinate.val = 0 then step else mul step step)) step
        by_cases atFirst : coordinate.val = 0
        · rw [ite_eq_left atFirst, abs_of_nonnegative (le_of_lt stepPositive)]
          exact le_refl step
        · rw [ite_eq_right atFirst, abs_of_nonnegative (mul_self_nonnegative step)]
          have shrunk := mul_le_mul_nonnegative_left stepOne (le_of_lt stepPositive)
          rwa [mul_one] at shrunk
    have residualBound := close onParabola
      (lt_of_le_of_lt sizeBound (lt_of_le_of_lt stepHalf (half_lt radiusPositive)))
    have shifted : addVector (zeroVector 2) onParabola = onParabola := funext fun _ => zero_add _
    have hit : parabola onParabola 0 = one := ite_eq_left ⟨by rw [first, second],
      by rw [first]; exact nonzero_of_positive stepPositive⟩
    have miss : parabola (zeroVector 2) 0 = zero := ite_eq_right fun ⟨_, off⟩ => off rfl
    have atFirst : le (abs (sub (sub (parabola (addVector (zeroVector 2) onParabola) 0)
        (parabola (zeroVector 2) 0)) (derivative.map onParabola 0)))
        (mul one (supNorm onParabola)) :=
      le_trans (coordinate_le_supNorm (subVector (subVector
        (parabola (addVector (zeroVector 2) onParabola)) (parabola (zeroVector 2)))
        (derivative.map onParabola)) 0) residualBound
    rw [shifted, hit, miss, sub_zero, one_mul] at atFirst
    have linearBound : le (abs (derivative.map onParabola 0))
        (mul derivative.bound (supNorm onParabola)) :=
      le_trans (coordinate_le_supNorm _ 0) (derivative.bounded onParabola)
    have total : le one (mul size (supNorm onParabola)) := by
      have triangle := abs_add_le (sub one (derivative.map onParabola 0))
        (derivative.map onParabola 0)
      rw [sub_add_cancel, abs_of_nonnegative (le_of_lt one_positive)] at triangle
      refine le_trans triangle (le_trans (add_le_add atFirst linearBound) (le_of_equal ?_))
      show add (supNorm onParabola) (mul derivative.bound (supNorm onParabola)) =
        mul (add derivative.bound one) (supNorm onParabola)
      rw [add_mul, one_mul, add_comm]
    have capped : le (mul size (supNorm onParabola)) (half one) :=
      le_trans (mul_le_mul_nonnegative_left (le_trans sizeBound (le_trans stepCap capShare))
        (le_of_lt sizePositive)) (le_of_equal (mul_div_cancel _ (nonzero_of_positive sizePositive)))
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans total capped) (half_lt one_positive))

end Lines

end

end Probability.Analysis.Real.FiniteVector
