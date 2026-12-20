module

public import RePPL.Distributions.Normal.Polar.Acceptance
public import Probability.Measure.Real.Affine
public import Probability.Measure.Kernel.Product.Uniqueness
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Geometry

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

private noncomputable def coordinate (value : Carrier) : Carrier :=
  sub (mul (selection.ofRat 2) value) one

private theorem coordinate_measurable : MeasurableMap borel borel coordinate :=
  measurable_sub
    (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2)) (MeasurableMap.identity borel))
    (MeasurableMap.constant _ _ one)

private theorem coordinate_le {left right : Carrier} :
    le (coordinate left) (coordinate right) ↔ le left right := by
  simp only [coordinate, sub_eq_add_neg, add_le_add_right_iff]
  constructor
  · intro included
    apply not_lt_iff_le.mp
    intro reversed
    exact (mul_lt_mul_positive_left reversed ofRat_two_positive).2 included
  · intro included
    exact mul_le_mul_nonnegative_left included ofRat_two_positive.1

private theorem coordinate_zero : coordinate zero = neg one := by
  have zeroProduct : mul (selection.ofRat 2) zero = zero := multiplicativeSelection.ring.mul_zero _
  unfold coordinate
  rw [zeroProduct, sub_eq_add_neg]
  exact additive.group.zero_add _

private theorem coordinate_one : coordinate one = one := by
  unfold coordinate
  rw [mul_one, ← ofRat_one, ← ofRat_sub, show (2 : Rat) - 1 = 1 by decide +kernel]

/-- The square bounding the disk proposal. -/
def square : Set (Carrier × Carrier) := Set.product (Icc (neg one) one) (Icc (neg one) one)

@[trust_claim] theorem square_measurable : (Space.product borel borel).Measurable square :=
  Space.product_set_measurable borel borel (measurable_icc _ _) (measurable_icc _ _)

/-- Independent planar Lebesgue volume. -/
@[trust_claim] noncomputable def planeVolume : Measure (Space.product borel borel) :=
  Measure.prod volume volume volumeSFinite

private theorem coordinate_preimage : Set.preimage coordinate (Icc (neg one) one) = unitSet := by
  apply Set.ext
  intro value
  change (le (neg one) (coordinate value) ∧ le (coordinate value) one) ↔
    le zero value ∧ le value one
  have lower := coordinate_le (left := zero) (right := value)
  have upper := coordinate_le (left := value) (right := one)
  rw [coordinate_zero] at lower
  rw [coordinate_one] at upper
  exact and_congr lower upper

private theorem inverse_two : inverse (selection.ofRat 2) = selection.ofRat (Rat.divInt 1 2) := by
  apply mul_left_cancel_of_nonzero (factor := selection.ofRat 2)
    (positive_iff_nonnegative_and_nonzero.mp ofRat_two_positive).2
  rw [mul_inverse_cancel_of_positive ofRat_two_positive, ← ofRat_mul,
    show (2 : Rat) * Rat.divInt 1 2 = 1 by decide +kernel, ofRat_one]

private theorem coordinate_volume :
    volume.map coordinate coordinate_measurable =
      Measure.smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 2))) volume := by
  have affine := map_volume_affine (neg one) (selection.ofRat 2) ofRat_two_positive
  have same : coordinate = (fun value => add (neg one) (mul (selection.ofRat 2) value)) := by
    funext value
    exact (sub_eq_add_neg _ _).trans (add_comm _ _)
  rw [inverse_two] at affine
  apply Eq.trans ?_ affine
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable, Measure.map_apply _ _ _ measurable]
  exact congrArg (fun function => volume (Set.preimage function region)) same

private theorem coordinate_uniform :
    restrictedUnit.map coordinate coordinate_measurable =
      Measure.smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 2)))
        (volume.restrict (Icc (neg one) one)) := by
  have mapped :=
    Measure.map_restrict volume coordinate coordinate_measurable (measurable_icc (neg one) one)
  rw [coordinate_preimage, coordinate_volume,
    Measure.restrict_smul _ _ (measurable_icc (neg one) one)] at mapped
  exact mapped

private theorem square_finite : Measure.IsFinite (planeVolume.restrict square) := by
  constructor
  rw [Measure.restrict_apply_univ, planeVolume, square,
    Measure.prod_apply_product _ _ _ (measurable_icc _ _) (measurable_icc _ _), volume_icc]
  exact ENNReal.mul_finite (ENNReal.ofReal_finite _) (ENNReal.ofReal_finite _)

private theorem inter_rectangle (left right : Set Carrier) :
    Set.inter (Set.product left right) square =
      Set.product (Set.inter left (Icc (neg one) one)) (Set.inter right (Icc (neg one) one)) := by
  apply Set.ext
  intro point
  exact ⟨fun member => ⟨⟨member.1.1, member.2.1⟩, ⟨member.1.2, member.2.2⟩⟩,
    fun member => ⟨⟨member.1.1, member.2.1⟩, ⟨member.1.2, member.2.2⟩⟩⟩

private theorem coordinate_mass {region : Set Carrier} (measurable : borel.Measurable region) :
    restrictedUnit (Set.preimage coordinate region) =
      ENNReal.mul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 2)))
        (volume (Set.inter region (Icc (neg one) one))) := by
  have equal := congrArg (fun measure : Measure borel => measure region) coordinate_uniform
  rw [Measure.map_apply _ _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Measure.restrict_apply _ _ measurable] at equal
  exact equal

private theorem half_square :
    ENNReal.mul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 2)))
        (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 2))) =
      ENNReal.ofReal (selection.ofRat (Rat.divInt 1 4)) := by
  have positive : le zero (selection.ofRat (Rat.divInt 1 2)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 _).mpr (by decide +kernel)
  rw [← ofReal_mul positive positive, ← ofRat_mul,
    show Rat.divInt 1 2 * Rat.divInt 1 2 = Rat.divInt 1 4 by decide +kernel]

/-- The proposal law has constant density one quarter on the proposal square. -/
@[trust_claim] theorem proposalLaw_volume :
    Proposal.proposalLaw =
      Measure.smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 4)))
        (planeVolume.restrict square) := by
  apply Measure.ext_of_generate (Space.Rectangle borel borel)
    (Space.product_eq_generated_rectangles borel borel) (Space.rectangle_piSystem borel borel)
    (Space.rectangle_contains_univ borel borel) Proposal.proposalLaw_probability.to_finite
    (square_finite.smul _ (ENNReal.ofReal_finite _))
  intro region rectangle
  rcases rectangle with ⟨left, right, leftMeasurable, rightMeasurable, rfl⟩
  have measurable := Space.product_set_measurable borel borel leftMeasurable rightMeasurable
  rw [Proposal.proposalLaw, Measure.map_apply _ _ _ measurable]
  change Proposal.unitSquare (Set.product (Set.preimage coordinate left) (Set.preimage coordinate right)) = _
  rw [Proposal.unitSquare,
    Measure.prod_apply_product _ _ _ (coordinate_measurable leftMeasurable)
      (coordinate_measurable rightMeasurable),
    coordinate_mass leftMeasurable, coordinate_mass rightMeasurable,
    Measure.smul_apply_measurable _ _ measurable, Measure.restrict_apply _ _ measurable,
    inter_rectangle, planeVolume,
    Measure.prod_apply_product _ _ _ (borel.inter leftMeasurable (measurable_icc _ _))
      (borel.inter rightMeasurable (measurable_icc _ _))]
  rw [ENNReal.mul_assoc, ← ENNReal.mul_assoc (volume (Set.inter left (Icc (neg one) one))),
    ENNReal.mul_comm (volume (Set.inter left (Icc (neg one) one))), ENNReal.mul_assoc,
    ← ENNReal.mul_assoc, half_square]

private theorem coordinate_upper {value : Carrier} (bounded : lt (mul value value) one) :
    le value one := by
  apply not_lt_iff_le.mp
  intro above
  have positive := le_trans one_nonnegative above.1
  have product := mul_le_mul_nonnegative_left above.1 positive
  rw [mul_one] at product
  exact bounded.2 (le_trans above.1 product)

private theorem coordinate_in_square {value : Carrier} (bounded : lt (mul value value) one) :
    Icc (neg one) one value := by
  have same : mul (neg value) (neg value) = mul value value :=
    multiplicativeSelection.ring.neg_mul_neg value value
  have negative := coordinate_upper (same.symm ▸ bounded)
  have lower := neg_le_neg_iff.mpr negative
  rw [neg_neg] at lower
  exact ⟨lower, coordinate_upper bounded⟩

/-- The punctured open disk lies in the proposal square. -/
@[trust_claim] theorem disk_subset_square : Set.Subset Proposal.disk square := by
  intro point inside
  have leftBound : le (mul point.1 point.1) (Proposal.radius point) := by
    have bound :=
      (add_le_add_left_iff (shift := mul point.1 point.1)).mpr (mul_self_nonnegative point.2)
    simp only [add_zero] at bound
    exact bound
  have rightBound : le (mul point.2 point.2) (Proposal.radius point) := by
    have bound :=
      (add_le_add_right_iff (shift := mul point.2 point.2)).mpr (mul_self_nonnegative point.1)
    have zeroAdd : add zero (mul point.2 point.2) = mul point.2 point.2 := additive.group.zero_add _
    rw [zeroAdd] at bound
    exact bound
  exact ⟨coordinate_in_square (lt_of_le_of_lt leftBound inside.2),
    coordinate_in_square (lt_of_le_of_lt rightBound inside.2)⟩

/-- The proposal law on the disk is one quarter of planar volume there. -/
@[trust_claim] theorem proposalDisk_volume :
    Proposal.proposalLaw.restrict Proposal.disk =
      Measure.smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 4)))
        (planeVolume.restrict Proposal.disk) := by
  have restricted := congrArg
    (fun measure : Measure (Space.product borel borel) => measure.restrict Proposal.disk)
    proposalLaw_volume
  rw [Measure.restrict_smul _ _ Proposal.disk_measurable,
    Measure.restrict_restrict _ _ Proposal.disk_measurable] at restricted
  have intersection : Set.inter Proposal.disk square = Proposal.disk := by
    apply Set.ext
    intro point
    exact ⟨fun member => member.1, fun member => ⟨member, disk_subset_square member⟩⟩
  rw [intersection] at restricted
  exact restricted

/-- The reference disk volume is finite and nonzero, without evaluating its area. -/
@[trust_claim] theorem disk_normalizable :
    Measure.IsNormalizable (planeVolume.restrict Proposal.disk) := by
  constructor
  · constructor
    rw [Measure.restrict_apply_univ]
    have finite := square_finite.univ_finite
    rw [Measure.restrict_apply_univ] at finite
    exact ENNReal.finite_of_le (planeVolume.mono disk_subset_square) finite
  · intro zeroMass
    apply Acceptance.proposalDisk_normalizable.nonzero
    have mass := congrArg (fun measure : Measure (Space.product borel borel) => measure Set.univ)
      proposalDisk_volume
    rw [Measure.smul_apply_measurable _ _ (Space.product borel borel).univ, zeroMass,
      ENNReal.mul_zero] at mass
    exact mass

/-- Repeated accepted proposals are exactly normalized planar volume on the punctured disk. -/
@[trust_claim] theorem acceptedLimit_volume :
    Acceptance.acceptedLimit =
      Measure.normalize (planeVolume.restrict Proposal.disk) disk_normalizable := by
  apply Measure.normalize_eq_of_smul_eq
  have mass := congrArg (fun measure : Measure (Space.product borel borel) => measure Set.univ)
    proposalDisk_volume
  rw [Measure.smul_apply_measurable _ _ (Space.product borel borel).univ] at mass
  have first := congrArg
    (fun factor =>
      Measure.smul factor
        (Measure.normalize (planeVolume.restrict Proposal.disk) disk_normalizable))
    mass
  have second :=
    (Measure.smul_smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 4)))
      ((planeVolume.restrict Proposal.disk) Set.univ)
      (Measure.normalize (planeVolume.restrict Proposal.disk) disk_normalizable)).symm
  have third := congrArg (Measure.smul (ENNReal.ofReal (selection.ofRat (Rat.divInt 1 4))))
    (Measure.smul_normalize _ disk_normalizable)
  exact first.trans (second.trans (third.trans proposalDisk_volume.symm))

/-- The limiting accepted input lies strictly inside the nonsingular transform domain almost surely. -/
@[trust_claim] theorem acceptedLimit_disk :
    Acceptance.acceptedLimit Proposal.disk = ENNReal.one := by
  have supported : (Measure.normalize (planeVolume.restrict Proposal.disk) disk_normalizable)
        Proposal.disk =
      (Measure.normalize (planeVolume.restrict Proposal.disk) disk_normalizable) Set.univ := by
    rw [Measure.normalize_def]
    rw [Measure.smul_apply_measurable _ _ Proposal.disk_measurable,
      Measure.smul_apply_measurable _ _ (Space.product borel borel).univ]
    apply congrArg (ENNReal.mul _)
    rw [Measure.restrict_apply _ _ Proposal.disk_measurable, Measure.restrict_apply_univ]
    apply congrArg planeVolume
    exact Set.ext (fun _ => ⟨fun member => member.1, fun member => ⟨member, member⟩⟩)
  exact (congrArg (fun measure : Measure (Space.product borel borel) => measure Proposal.disk)
      acceptedLimit_volume).trans
    (supported.trans (Measure.normalize_isProbability _ disk_normalizable).univ_eq_one)

end RePPL.Distributions.Normal.Polar.Geometry
