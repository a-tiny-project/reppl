module

public import RePPL.Distributions.Normal.Polar.Geometry
public import Probability.Analysis.Sqrt
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Radial

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- A common positive dilation preserves direction. -/
noncomputable def dilation (scale : Carrier) (point : Carrier × Carrier) : Carrier × Carrier :=
  (mul scale point.1, mul scale point.2)

@[trust_claim] theorem dilation_measurable (scale : Carrier) :
    MeasurableMap (Space.product borel borel) (Space.product borel borel) (dilation scale) :=
  Space.product_map
    (measurable_mul (MeasurableMap.constant _ _ scale) (MeasurableMap.identity borel))
    (measurable_mul (MeasurableMap.constant _ _ scale) (MeasurableMap.identity borel))

/-- Planar volume scales quadratically under a positive common dilation. -/
@[trust_claim] theorem planeVolume_dilation (scale : Carrier) (positive : lt zero scale) :
    Measure.smul (ENNReal.ofReal (mul scale scale))
        (Geometry.planeVolume.map (dilation scale) (dilation_measurable scale)) =
      Geometry.planeVolume := by
  apply Measure.prod_unique volumeSigmaFinite volumeSigmaFinite
  intro left right leftMeasurable rightMeasurable
  have rectangle := Space.product_set_measurable borel borel leftMeasurable rightMeasurable
  rw [Measure.smul_apply_measurable _ _ rectangle, Measure.map_apply _ _ _ rectangle]
  change ENNReal.mul (ENNReal.ofReal (mul scale scale))
    (Geometry.planeVolume (Set.product (Set.preimage (mul scale) left) (Set.preimage (mul scale) right))) = _
  rw [Geometry.planeVolume,
    Measure.prod_apply_product _ _ _ (scale_measurable scale positive.1 leftMeasurable)
      (scale_measurable scale positive.1 rightMeasurable)]
  have leftMass :=
    congrArg (fun measure : Measure borel => measure left) (map_volume_scale scale positive)
  have rightMass :=
    congrArg (fun measure : Measure borel => measure right) (map_volume_scale scale positive)
  rw [Measure.map_apply _ _ _ leftMeasurable,
    Measure.smul_apply_measurable _ _ leftMeasurable] at leftMass
  rw [Measure.map_apply _ _ _ rightMeasurable,
    Measure.smul_apply_measurable _ _ rightMeasurable] at rightMass
  rw [leftMass, rightMass, ofReal_mul positive.1 positive.1,
    ENNReal.mul_mul_mul_comm (ENNReal.ofReal (inverse scale)), ← ENNReal.mul_assoc,
    ← ENNReal.mul_mul_mul_comm (ENNReal.ofReal scale) (ENNReal.ofReal (inverse scale)),
    ofReal_mul_ofReal_inverse positive, ENNReal.mul_one, ENNReal.one_mul]

/-- A measurable direction event is unchanged by every positive common dilation. -/
def DirectionInvariant (region : Set (Carrier × Carrier)) : Prop :=
  ∀ scale, lt zero scale → ∀ point, region (dilation scale point) ↔ region point

/-- A punctured disk described by an upper bound on squared radius. -/
def radialRegion (upper : Carrier) : Set (Carrier × Carrier) :=
  fun point => lt zero (Proposal.radius point) ∧ lt (Proposal.radius point) upper

@[trust_claim] theorem radialRegion_measurable (upper : Carrier) :
    (Space.product borel borel).Measurable (radialRegion upper) :=
  (Space.product borel borel).inter (Proposal.radius_measurable (measurable_ioi zero))
    (Proposal.radius_measurable (measurable_iio upper))

@[trust_claim] theorem radius_dilation (scale : Carrier) (point : Carrier × Carrier) :
    Proposal.radius (dilation scale point) = mul (mul scale scale) (Proposal.radius point) := by
  change add (mul (mul scale point.1) (mul scale point.1))
    (mul (mul scale point.2) (mul scale point.2)) =
      mul (mul scale scale) (add (mul point.1 point.1) (mul point.2 point.2))
  rw [mul_mul_mul_comm scale point.1 scale point.1, mul_mul_mul_comm scale point.2 scale point.2,
    mul_add]

private theorem radial_preimage (scale : Carrier) (positive : lt zero scale) :
    Set.preimage (dilation scale) (radialRegion (mul scale scale)) = Proposal.disk := by
  apply Set.ext
  intro point
  change (lt zero (Proposal.radius (dilation scale point)) ∧
    lt (Proposal.radius (dilation scale point)) (mul scale scale)) ↔ _
  rw [radius_dilation]
  have squarePositive := mul_positive positive positive
  have lower := mul_lt_mul_left_iff (left := zero) (right := Proposal.radius point) squarePositive
  have upper := mul_lt_mul_left_iff (left := Proposal.radius point) (right := one) squarePositive
  have zeroProduct : mul (mul scale scale) zero = zero := multiplicativeSelection.ring.mul_zero _
  rw [zeroProduct] at lower
  rw [mul_one] at upper
  exact and_congr lower upper

/-- Every direction event has the same quadratic volume scaling inside a radial threshold. -/
@[trust_claim] theorem radialRegion_volume (scale : Carrier) (positive : lt zero scale)
    {region : Set (Carrier × Carrier)} (measurable : (Space.product borel borel).Measurable region)
    (invariant : DirectionInvariant region) :
    Geometry.planeVolume (Set.inter (radialRegion (mul scale scale)) region) =
      ENNReal.mul (ENNReal.ofReal (mul scale scale))
        (Geometry.planeVolume (Set.inter Proposal.disk region)) := by
  have mass := congrArg
    (fun measure : Measure (Space.product borel borel) =>
      measure (Set.inter (radialRegion (mul scale scale)) region))
    (planeVolume_dilation scale positive)
  have intersection :=
    (Space.product borel borel).inter (radialRegion_measurable (mul scale scale)) measurable
  rw [Measure.smul_apply_measurable _ _ intersection, Measure.map_apply _ _ _ intersection] at mass
  have preimage : Set.preimage (dilation scale)
        (Set.inter (radialRegion (mul scale scale)) region) = Set.inter Proposal.disk region := by
    apply Set.ext
    intro point
    have radial :=
      congrArg (fun set : Set (Carrier × Carrier) => set point) (radial_preimage scale positive)
    exact and_congr (Iff.of_eq radial) (invariant scale positive point)
  rw [preimage] at mass
  exact mass.symm

private theorem normalize_mass_scale (measure : Measure (Space.product borel borel))
    (defined : Measure.IsNormalizable measure) {left right : Set (Carrier × Carrier)}
    (leftMeasurable : (Space.product borel borel).Measurable left)
    (rightMeasurable : (Space.product borel borel).Measurable right) (factor : ENNReal)
    (mass : measure left = ENNReal.mul factor (measure right)) :
    (Measure.normalize measure defined) left =
      ENNReal.mul factor ((Measure.normalize measure defined) right) := by
  rw [Measure.normalize_def]
  rw [Measure.smul_apply_measurable _ _ leftMeasurable,
    Measure.smul_apply_measurable _ _ rightMeasurable, mass, ← ENNReal.mul_assoc,
    ENNReal.mul_comm _ factor, ENNReal.mul_assoc]

private theorem radial_subset_disk (scale : Carrier) (positive : lt zero scale)
    (bounded : le scale one) : Set.Subset (radialRegion (mul scale scale)) Proposal.disk := by
  have squareBound := mul_le_mul_nonnegative_left bounded positive.1
  rw [mul_one] at squareBound
  intro point member
  exact ⟨member.1, lt_of_lt_of_le member.2 (le_trans squareBound bounded)⟩

/-- Under the actual accepted law, squared-radius thresholds scale every direction event equally. -/
@[trust_claim] theorem acceptedLimit_radial_square (scale : Carrier) (positive : lt zero scale)
    (bounded : le scale one) {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : DirectionInvariant region) :
    Acceptance.acceptedLimit (Set.inter (radialRegion (mul scale scale)) region) =
      ENNReal.mul (ENNReal.ofReal (mul scale scale)) (Acceptance.acceptedLimit region) := by
  have intersection :=
    (Space.product borel borel).inter (radialRegion_measurable (mul scale scale)) measurable
  have inside : Set.inter (Set.inter (radialRegion (mul scale scale)) region) Proposal.disk =
      Set.inter (radialRegion (mul scale scale)) region := by
    apply Set.ext
    intro point
    exact ⟨fun member => member.1,
      fun member => ⟨member, radial_subset_disk scale positive bounded member.1⟩⟩
  have mass : (Geometry.planeVolume.restrict Proposal.disk)
        (Set.inter (radialRegion (mul scale scale)) region) =
      ENNReal.mul (ENNReal.ofReal (mul scale scale))
        ((Geometry.planeVolume.restrict Proposal.disk) region) := by
    rw [Measure.restrict_apply _ _ intersection, inside, Measure.restrict_apply _ _ measurable,
      Set.inter_comm region Proposal.disk]
    exact radialRegion_volume scale positive measurable invariant
  rw [Geometry.acceptedLimit_volume]
  exact normalize_mass_scale _ Geometry.disk_normalizable intersection measurable _ mass

/-- The squared radius is Uniform on (0,1), independently of any measurable direction event. -/
@[trust_claim] theorem acceptedLimit_radial (upper : Carrier) (positive : lt zero upper)
    (bounded : le upper one) {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : DirectionInvariant region) :
    Acceptance.acceptedLimit (Set.inter (radialRegion upper) region) =
      ENNReal.mul (ENNReal.ofReal upper) (Acceptance.acceptedLimit region) := by
  let value : NNReal := ⟨upper, positive.1⟩
  let root := Probability.Analysis.sqrt value
  have squared : mul root.val root.val = upper :=
    congrArg (fun number : NNReal => number.val) (Probability.Analysis.sqrt_square value)
  have rootPositive : lt zero root.val := Probability.Analysis.sqrt_positive value positive
  have rootBounded : le root.val one := by
    apply (Probability.Analysis.square_le_iff root NNReal.one).mp
    change le (mul root.val root.val) (mul one one)
    rw [squared, mul_one]
    exact bounded
  have mass := acceptedLimit_radial_square root.val rootPositive rootBounded measurable invariant
  rw [squared] at mass
  exact mass

/-- Exact radial CDF of accepted proposals at every positive threshold through one. -/
@[trust_claim] theorem acceptedLimit_radius_cdf (upper : Carrier) (positive : lt zero upper)
    (bounded : le upper one) :
    Acceptance.acceptedLimit (radialRegion upper) = ENNReal.ofReal upper := by
  have mass := acceptedLimit_radial upper positive bounded (region := Set.univ)
    (Space.product borel borel).univ (fun _ _ _ => Iff.rfl)
  rw [Set.inter_univ_right, Acceptance.acceptedLimit_probability.univ_eq_one,
    ENNReal.mul_one] at mass
  exact mass

/-- Accepted-law events are determined by their intersection with the nonsingular disk. -/
@[trust_claim] theorem acceptedLimit_congr_on_disk {left right : Set (Carrier × Carrier)}
    (leftMeasurable : (Space.product borel borel).Measurable left)
    (rightMeasurable : (Space.product borel borel).Measurable right)
    (agree : ∀ point, Proposal.disk point → (left point ↔ right point)) :
    Acceptance.acceptedLimit left = Acceptance.acceptedLimit right := by
  rw [Geometry.acceptedLimit_volume, Measure.normalize_def]
  rw [Measure.smul_apply_measurable _ _ leftMeasurable,
    Measure.smul_apply_measurable _ _ rightMeasurable]
  apply congrArg (ENNReal.mul _)
  rw [Measure.restrict_apply _ _ leftMeasurable, Measure.restrict_apply _ _ rightMeasurable]
  apply congrArg Geometry.planeVolume
  apply Set.ext
  intro point
  exact ⟨fun member => ⟨(agree point member.2).mp member.1, member.2⟩,
    fun member => ⟨(agree point member.2).mpr member.1, member.2⟩⟩

private theorem radius_initial (upper : Carrier) :
    Acceptance.acceptedLimit (Set.preimage Proposal.radius (Iio upper)) =
      restrictedUnit (Iio upper) := by
  have measured := Proposal.radius_measurable (measurable_iio upper)
  by_cases positive : lt zero upper
  · by_cases bounded : le upper one
    · have same := acceptedLimit_congr_on_disk measured (radialRegion_measurable upper)
        (fun point inside => ⟨fun below => ⟨inside.1, below⟩, fun member => member.2⟩)
      rw [same, acceptedLimit_radius_cdf upper positive bounded]
      have intersection : Set.inter (Iio upper) unitSet = Ico zero upper := by
        apply Set.ext
        intro value
        exact ⟨fun member => ⟨member.2.1, member.1⟩,
          fun member => ⟨member.2, member.1, le_trans member.2.1 bounded⟩⟩
      rw [restrictedUnit, Measure.restrict_apply _ _ (measurable_iio upper), intersection,
        volume_ico, sub_eq_add_neg, neg_zero, add_zero]
    · have above := not_le_iff_lt.mp bounded
      have same := acceptedLimit_congr_on_disk measured (Space.product borel borel).univ
        (fun point inside => ⟨fun _ => True.intro, fun _ => lt_of_lt_of_le inside.2 above.1⟩)
      rw [same, Acceptance.acceptedLimit_probability.univ_eq_one]
      have intersection : Set.inter (Iio upper) unitSet = unitSet := by
        apply Set.ext
        intro value
        exact ⟨fun member => member.2, fun member => ⟨lt_of_le_of_lt member.2 above, member⟩⟩
      rw [restrictedUnit, Measure.restrict_apply _ _ (measurable_iio upper), intersection,
        volume_icc_zero_one]
  · have nonpositive := not_lt_iff_le.mp positive
    have same := acceptedLimit_congr_on_disk measured (Space.product borel borel).empty
      (fun point inside => ⟨fun below => inside.1.2 (le_trans below.1 nonpositive), False.elim⟩)
    rw [same, Acceptance.acceptedLimit.empty_apply]
    have intersection : Set.inter (Iio upper) unitSet = Set.empty := by
      apply Set.ext
      intro value
      exact ⟨fun member => member.1.2 (le_trans nonpositive member.2.1), False.elim⟩
    rw [restrictedUnit, Measure.restrict_apply _ _ (measurable_iio upper), intersection,
      volume.empty_apply]

/-- Squared radius of the actual ideal accepted proposal has the real Uniform law. -/
@[trust_claim] theorem acceptedLimit_radius_law :
    Acceptance.acceptedLimit.map Proposal.radius Proposal.radius_measurable = restrictedUnit := by
  apply finite_measure_ext_iio
    (Acceptance.acceptedLimit_probability.map Proposal.radius Proposal.radius_measurable).to_finite
    restrictedUnit_isProbability.to_finite
  · rw [(Acceptance.acceptedLimit_probability.map Proposal.radius
        Proposal.radius_measurable).univ_eq_one,
      restrictedUnit_isProbability.univ_eq_one]
  · intro upper
    rw [Measure.map_apply _ _ _ (measurable_iio upper)]
    exact radius_initial upper

end RePPL.Distributions.Normal.Polar.Radial
