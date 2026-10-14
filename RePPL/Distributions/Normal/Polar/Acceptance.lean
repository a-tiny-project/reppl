import RePPL.Distributions.Normal.Polar.Proposal
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

private abbrev half : Rat := Rat.divInt 1 2
private abbrev upper : Rat := Rat.divInt 3 4
private abbrev quarter : Rat := Rat.divInt 1 4

private noncomputable def affine (value : Carrier) : Carrier :=
  sub (mul (selection.ofRat 2) value) one

private theorem affine_rat (value : Rat) :
    affine (selection.ofRat value) = selection.ofRat (2 * value - 1) := by
  unfold affine
  rw [← ofRat_one, ← ofRat_mul, ← ofRat_sub]

private theorem half_positive : lt zero (selection.ofRat half) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 half).mpr (by decide +kernel)

private theorem half_below_one : lt (selection.ofRat half) one := by
  rw [← ofRat_one]
  exact (ofRat_lt_iff half 1).mpr (by decide +kernel)

private theorem affine_strict {left right : Carrier} (less : lt left right) :
    lt (affine left) (affine right) := by
  simp only [affine, sub_eq_add_neg, add_lt_add_right_iff]
  exact mul_lt_mul_positive_left less ofRat_two_positive

private theorem affine_monotone {left right : Carrier} (included : le left right) :
    le (affine left) (affine right) := by
  simp only [affine, sub_eq_add_neg, add_le_add_right_iff]
  exact mul_le_mul_nonnegative_left included ofRat_two_positive.1

private theorem affine_half : affine (selection.ofRat half) = zero := by
  rw [affine_rat, show (2 : Rat) * half - 1 = 0 by decide +kernel, ofRat_zero]

private theorem affine_upper : affine (selection.ofRat upper) = selection.ofRat half := by
  rw [affine_rat, show (2 : Rat) * upper - 1 = half by decide +kernel]

private theorem coordinate_bounds {value : Carrier}
    (member : Ioc (selection.ofRat half) (selection.ofRat upper) value) :
    lt zero (affine value) ∧ le (affine value) (selection.ofRat half) := by
  have positive := affine_strict member.1
  have bounded := affine_monotone member.2
  rw [affine_half] at positive
  rw [affine_upper] at bounded
  exact ⟨positive, bounded⟩

private theorem square_bound {value : Carrier} (positive : lt zero value)
    (bounded : le value (selection.ofRat half)) :
    le (mul value value) (selection.ofRat quarter) := by
  have first := mul_le_mul_nonnegative_right bounded positive.1
  have second := mul_le_mul_nonnegative_left bounded half_positive.1
  have total := le_trans first second
  rw [← ofRat_mul, show half * half = quarter by decide +kernel] at total
  exact total

/-- A fixed positive-area rectangle lies strictly inside the accepted disk after the square map. -/
private theorem acceptance_rectangle : Set.Subset
    (Set.product (Ioc (selection.ofRat half) (selection.ofRat upper))
      (Ioc (selection.ofRat half) (selection.ofRat upper)))
    (Set.preimage squareMap disk) := by
  intro point member
  have left := coordinate_bounds member.1
  have right := coordinate_bounds member.2
  change lt zero (add (mul (affine point.1) (affine point.1))
      (mul (affine point.2) (affine point.2))) ∧
    lt (add (mul (affine point.1) (affine point.1))
      (mul (affine point.2) (affine point.2))) one
  constructor
  · have positive := mul_positive left.1 left.1
    have added : le (mul (affine point.1) (affine point.1))
        (add (mul (affine point.1) (affine point.1)) (mul (affine point.2) (affine point.2))) := by
      have included := (add_le_add_left_iff (shift := mul (affine point.1) (affine point.1))).mpr
        (mul_nonnegative right.1.1 right.1.1)
      simpa only [add_zero] using included
    exact lt_of_lt_of_le positive added
  · have first := (add_le_add_right_iff (shift := mul (affine point.2) (affine point.2))).mpr
      (square_bound left.1 left.2)
    have second := (add_le_add_left_iff (shift := selection.ofRat quarter)).mpr
      (square_bound right.1 right.2)
    have bounded := le_trans first second
    rw [← ofRat_add, show quarter + quarter = half by decide +kernel] at bounded
    exact lt_of_le_of_lt bounded half_below_one

private theorem interval_in_unit : Set.Subset
    (Ioc (selection.ofRat half) (selection.ofRat upper)) unitSet := by
  intro value member
  exact ⟨le_trans half_positive.1 member.1.1,
    le_trans member.2 (by rw [← ofRat_one]; exact (ofRat_le_iff upper 1).mpr (by decide +kernel))⟩

private theorem interval_mass :
    restrictedUnit (Ioc (selection.ofRat half) (selection.ofRat upper)) =
      ENNReal.ofReal (selection.ofRat quarter) := by
  rw [restrictedUnit, Measure.restrict_apply _ _ (measurable_ioc _ _)]
  have intersect : Set.inter (Ioc (selection.ofRat half) (selection.ofRat upper)) unitSet =
      Ioc (selection.ofRat half) (selection.ofRat upper) := by
    apply Set.ext
    intro value
    exact ⟨fun member => member.1, fun member => ⟨member, interval_in_unit member⟩⟩
  rw [intersect, volume_ioc, ← ofRat_sub, show upper - half = quarter by decide +kernel]

/-- The actual polar attempt accepts with probability at least one sixteenth.
The bound uses a rectangle and does not assume a value for the area of the disk. -/
@[trust_claim] theorem acceptance_lower_bound :
    ENNReal.le (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16)))
      (Interpretation.retryAccepted pointOrder attemptMeaning () Set.univ) := by
  have productMass := Measure.prod_apply_product restrictedUnit restrictedUnit
    (Measure.SFinite.ofFinite restrictedUnit_isProbability.to_finite)
    (measurable_ioc (selection.ofRat half) (selection.ofRat upper))
    (measurable_ioc (selection.ofRat half) (selection.ofRat upper))
  rw [interval_mass] at productMass
  have nonnegative : le zero (selection.ofRat quarter) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 quarter).mpr (by decide +kernel)
  rw [← ofReal_mul nonnegative nonnegative, ← ofRat_mul,
    show quarter * quarter = Rat.divInt 1 16 by decide +kernel] at productMass
  have included := unitSquare.mono acceptance_rectangle
  unfold unitSquare at included
  rw [productMass] at included
  have mass := congrArg (fun measure : Measure (Space.product borel borel) => measure disk) proposal_product
  rw [Measure.map_apply _ _ _ disk_measurable] at mass
  exact (acceptance_mass.trans mass).symm ▸ included

/-- Positive acceptance is a theorem about the actual Church proposal, not a supplied hypothesis. -/
@[trust_claim] theorem acceptance_positive : ENNReal.lt ENNReal.zero
    (Interpretation.retryAccepted pointOrder attemptMeaning () Set.univ) := by
  refine ⟨ENNReal.zero_le _, ?_⟩
  intro zeroBound
  have collapsed := ENNReal.le_antisymm (ENNReal.le_trans acceptance_lower_bound zeroBound) (ENNReal.zero_le _)
  have positive : lt zero (selection.ofRat (Rat.divInt 1 16)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 (Rat.divInt 1 16)).mpr (by decide +kernel)
  exact positive.2 (ENNReal.ofReal_eq_zero_iff.mp collapsed)

private theorem rat_nonnegative (value : Rat) (nonnegative : 0 ≤ value) :
    le zero (selection.ofRat value) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 value).mpr nonnegative

/-- The one-attempt rejection mass is bounded away from one. -/
@[trust_claim] theorem rejection_upper_bound :
    ENNReal.le (Interpretation.retryWeight pointOrder attemptMeaning ())
      (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) := by
  have conservative := Interpretation.retry_conservative pointOrder attemptMeaning ()
  have bounded := ENNReal.add_le_add_left acceptance_lower_bound
    (Interpretation.retryWeight pointOrder attemptMeaning ())
  have boundedOne : ENNReal.le
      (ENNReal.add (Interpretation.retryWeight pointOrder attemptMeaning ())
        (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16)))) ENNReal.one :=
    conservative ▸ bounded
  have total : ENNReal.add (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16)))
      (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16))) = ENNReal.one := by
    rw [← ENNReal.ofReal_add (rat_nonnegative _ (by decide +kernel))
      (rat_nonnegative _ (by decide +kernel)), ← ofRat_add,
      show Rat.divInt 15 16 + Rat.divInt 1 16 = 1 by decide +kernel, ofRat_one]
    exact ENNReal.ofReal_toReal_finite NNReal.one
  apply ENNReal.le_of_add_le_add_right_of_finite (ENNReal.ofReal_finite (selection.ofRat (Rat.divInt 1 16)))
  exact total.symm ▸ boundedOne

/-- A conservative geometric tail bound for every finite attempt budget. -/
@[trust_claim] theorem exhaustion_bound (count : Nat) :
    ENNReal.le
      (ENNReal.pow (Interpretation.retryWeight pointOrder attemptMeaning ()) count)
      (ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count) := by
  induction count with
  | zero => exact ENNReal.le_refl _
  | succ count induction => exact ENNReal.mul_le_mul rejection_upper_bound induction

/-- The accepted one-attempt law is normalizable without an analytic premise. -/
@[trust_claim] theorem attempt_normalizable :
    Measure.IsNormalizable (Interpretation.retryAccepted pointOrder attemptMeaning ()) :=
  Kernel.retry_exit_normalizable (Interpretation.retryWeight pointOrder attemptMeaning)
    (Interpretation.retryWeight_measurable pointOrder attemptMeaning)
    (Interpretation.retryAccepted pointOrder attemptMeaning)
    (Interpretation.retry_conservative pointOrder attemptMeaning) () acceptance_positive

/-- The mathematical parameter-preserving continuation kernel for repeated disk proposals. -/
noncomputable def rejectionStep : Kernel emptyEnvironment.space emptyEnvironment.space :=
  Kernel.retry (Interpretation.retryWeight pointOrder attemptMeaning)
    (Interpretation.retryWeight_measurable pointOrder attemptMeaning)

/-- The ideal retry kernel terminates almost surely. This is not a Church recursion or native execution certificate. -/
@[trust_claim] theorem rejection_terminates : Kernel.VanishingContinuation rejectionStep :=
  Kernel.retry_vanishingContinuation (Interpretation.retryWeight pointOrder attemptMeaning)
    (Interpretation.retryWeight_measurable pointOrder attemptMeaning)
    (Interpretation.retryAccepted pointOrder attemptMeaning)
    (Interpretation.retry_conservative pointOrder attemptMeaning)
    (fun input => by cases input; exact acceptance_positive)

/-- The mathematical unbounded accepted-point law, independently of any execution backend. -/
@[trust_claim] noncomputable def acceptedLimit : Measure (Space.product borel borel) :=
  Kernel.loop rejectionStep (Interpretation.retryAccepted pointOrder attemptMeaning) ()

@[trust_claim] theorem acceptedLimit_probability : Measure.IsProbability acceptedLimit :=
  Kernel.loop_retry_isProbability (Interpretation.retryWeight pointOrder attemptMeaning)
    (Interpretation.retryWeight_measurable pointOrder attemptMeaning)
    (Interpretation.retryAccepted pointOrder attemptMeaning)
    (Interpretation.retry_conservative pointOrder attemptMeaning) () acceptance_positive

/-- The unbounded accepted-point law equals normalized one-attempt acceptance. -/
@[trust_claim] theorem acceptedLimit_law : acceptedLimit =
    Measure.normalize (Interpretation.retryAccepted pointOrder attemptMeaning ()) attempt_normalizable :=
  Kernel.loop_retry_eq_normalize (Interpretation.retryWeight pointOrder attemptMeaning)
    (Interpretation.retryWeight_measurable pointOrder attemptMeaning)
    (Interpretation.retryAccepted pointOrder attemptMeaning)
    (Interpretation.retry_conservative pointOrder attemptMeaning) () acceptance_positive

end RePPL.Distributions.Normal.Polar
