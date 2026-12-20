module

public import RePPL.Distributions.Normal.Polar.Proposal
public import RePPL.Ch.Meaning.Retry.Kernel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Acceptance

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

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
private theorem acceptance_rectangle :
    Set.Subset
      (Set.product (Ioc (selection.ofRat half) (selection.ofRat upper))
        (Ioc (selection.ofRat half) (selection.ofRat upper)))
      (Set.preimage Proposal.squareMap Proposal.disk) := by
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
    have second :=
      (add_le_add_left_iff (shift := selection.ofRat quarter)).mpr (square_bound right.1 right.2)
    have bounded := le_trans first second
    rw [← ofRat_add, show quarter + quarter = half by decide +kernel] at bounded
    exact lt_of_le_of_lt bounded half_below_one

private theorem interval_in_unit :
    Set.Subset (Ioc (selection.ofRat half) (selection.ofRat upper)) unitSet := by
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

/-- The proposal law gives the disk mass at least one sixteenth. The bound uses
a rectangle and does not assume a value for the area of the disk. -/
@[trust_claim] theorem proposalLaw_disk_lower_bound :
    ENNReal.le (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16)))
      (Proposal.proposalLaw Proposal.disk) := by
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
  have included := Proposal.unitSquare.mono acceptance_rectangle
  unfold Proposal.unitSquare at included
  rw [productMass] at included
  rw [Proposal.proposalLaw, Measure.map_apply _ _ _ Proposal.disk_measurable]
  exact included

/-- The proposal law gives the disk positive mass. -/
@[trust_claim] theorem proposalLaw_disk_positive :
    ENNReal.lt ENNReal.zero (Proposal.proposalLaw Proposal.disk) := by
  refine ⟨ENNReal.zero_le _, ?_⟩
  intro zeroBound
  have collapsed := ENNReal.le_antisymm (ENNReal.le_trans proposalLaw_disk_lower_bound zeroBound)
    (ENNReal.zero_le _)
  have positive : lt zero (selection.ofRat (Rat.divInt 1 16)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 (Rat.divInt 1 16)).mpr (by decide +kernel)
  exact positive.2 (ENNReal.ofReal_eq_zero_iff.mp collapsed)

/-- The proposal law on the disk is finite and nonzero. -/
@[trust_claim] theorem proposalDisk_normalizable :
    Measure.IsNormalizable (Proposal.proposalLaw.restrict Proposal.disk) where
  finite := Proposal.proposalLaw_probability.to_finite.restrict Proposal.disk
  nonzero := by
    rw [Measure.restrict_apply_univ]
    intro vanishing
    exact proposalLaw_disk_positive.2 (vanishing ▸ ENNReal.le_refl _)

private theorem rat_nonnegative (value : Rat) (nonnegative : 0 ≤ value) :
    le zero (selection.ofRat value) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 value).mpr nonnegative

/-- A rejection mass that splits one with an acceptance mass of at least one
sixteenth is at most fifteen sixteenths. -/
private theorem rejection_bound {rejection accepted : ENNReal}
    (conservative : ENNReal.add rejection accepted = ENNReal.one)
    (lower : ENNReal.le (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16))) accepted) :
    ENNReal.le rejection (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) := by
  have bounded := ENNReal.add_le_add_left lower rejection
  have boundedOne : ENNReal.le
      (ENNReal.add rejection (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16)))) ENNReal.one :=
    conservative ▸ bounded
  have total : ENNReal.add (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16)))
        (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16))) = ENNReal.one := by
    rw [← ENNReal.ofReal_add (rat_nonnegative _
          (by decide +kernel)) (rat_nonnegative _
          (by decide +kernel)),
      ← ofRat_add, show Rat.divInt 15 16 + Rat.divInt 1 16 = 1 by decide +kernel, ofRat_one]
    exact ENNReal.ofReal_toReal_finite NNReal.one
  apply ENNReal.le_of_add_le_add_right_of_finite
    (ENNReal.ofReal_finite (selection.ofRat (Rat.divInt 1 16)))
  exact total.symm ▸ boundedOne

open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- At every reading of the proposalAttempt, the acceptance mass is the proposal law's mass of the disk. -/
@[trust_claim] theorem rawAttempt_lawMass
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    Kernel.accepted a.kernel () Set.univ = Proposal.proposalLaw Proposal.disk := by
  rw [Proposal.rawAttempt_acceptedLaw a, Measure.map_apply _ _ _ Proposal.pointOrder.space.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

/-- Every reading of the proposalAttempt accepts with probability at least one sixteenth. -/
@[trust_claim] theorem rawAcceptance_lawLowerBound
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    ENNReal.le (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 16)))
      (Kernel.accepted a.kernel () Set.univ) := by
  rw [rawAttempt_lawMass]
  exact proposalLaw_disk_lower_bound

/-- Every reading of the proposalAttempt accepts with positive mass. -/
@[trust_claim] theorem rawAttempt_lawAccepts
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    FirstOrderInterpretation.RetryAccepts (o := Proposal.pointOrder) a := by
  intro ρ
  cases ρ
  rw [rawAttempt_lawMass]
  exact proposalLaw_disk_positive

/-- Every reading of the proposalAttempt rejects with mass at most fifteen sixteenths. -/
@[trust_claim] theorem rawRejection_lawBound
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    ENNReal.le (Kernel.rejection a.kernel ())
      (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) := by
  have conservative := FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a ()
  rw [rawAttempt_lawMass] at conservative
  exact rejection_bound conservative proposalLaw_disk_lower_bound

/-- At every reading of the proposalAttempt, a conservative geometric tail bound holds for every finite budget. -/
@[trust_claim] theorem rawExhaustion_lawBound
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt)
    (count : Nat) :
    ENNReal.le (ENNReal.pow (Kernel.rejection a.kernel ()) count)
      (ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count) := by
  induction count with
  | zero => exact ENNReal.le_refl _
  | succ count induction => exact ENNReal.mul_le_mul (rawRejection_lawBound a) induction

/-- Every reading of the proposalAttempt has a normalizable accepted law, without an analytic premise. -/
@[trust_claim] theorem rawAttempt_lawNormalizable
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) : Measure.IsNormalizable (Kernel.accepted a.kernel ()) :=
  Kernel.retry_exit_normalizable (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel)
    (Kernel.accepted a.kernel)
    (FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a) ()
    (rawAttempt_lawAccepts a ())

/-- The mathematical parameter-preserving continuation kernel for repeated disk
proposals, at a reading of the proposalAttempt. -/
noncomputable def rejectionStep
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    Kernel Proposal.emptyEnvironment.space Proposal.emptyEnvironment.space :=
  Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel)

/-- At every reading of the proposalAttempt, the ideal retry kernel terminates almost
surely. This is not a Church recursion or native execution certificate. -/
@[trust_claim] theorem rejection_terminates
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) : Kernel.VanishingContinuation (rejectionStep a) :=
  Kernel.retry_vanishingContinuation _ _ (Kernel.accepted a.kernel)
    (FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a)
    (rawAttempt_lawAccepts a)

/-- The mathematical unbounded accepted-point law, independently of any execution
backend: the proposal law on the disk, normalized. -/
@[trust_claim] noncomputable def acceptedLimit : Measure (Space.product borel borel) :=
  Measure.normalize (Proposal.proposalLaw.restrict Proposal.disk) proposalDisk_normalizable

@[trust_claim] theorem acceptedLimit_probability : Measure.IsProbability acceptedLimit :=
  Measure.normalize_isProbability _ proposalDisk_normalizable

/-- The unbounded accepted-point law equals normalized one-proposalAttempt acceptance at every reading of the proposalAttempt. -/
@[trust_claim] theorem acceptedLimit_attemptLaw
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    acceptedLimit.map Proposal.pointLift Proposal.pointLift_measurable =
      Measure.normalize (Kernel.accepted a.kernel ()) (rawAttempt_lawNormalizable a) :=
  (Measure.normalize_map _ proposalDisk_normalizable Proposal.pointLift
      Proposal.pointLift_measurable).symm.trans
    (Measure.normalize_congr (Proposal.rawAttempt_acceptedLaw a).symm
      (proposalDisk_normalizable.map Proposal.pointLift Proposal.pointLift_measurable)
      (rawAttempt_lawNormalizable a))

end RePPL.Distributions.Normal.Polar.Acceptance
