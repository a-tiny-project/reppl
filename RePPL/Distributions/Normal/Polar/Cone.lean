module

public import RePPL.Distributions.Normal.Polar.TransformRadial
public import Probability.Analysis.Exponential.Tail
public import Probability.Measure.Integral.Density.Basic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Cone

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis

/-- The plane with the singular zero-radius fiber removed. -/
def puncturedPlane : Set (Carrier × Carrier) := Set.preimage Proposal.radius (Ioi zero)

@[trust_claim] theorem puncturedPlane_measurable :
    (Space.product borel borel).Measurable puncturedPlane :=
  Proposal.radius_measurable (measurable_ioi zero)

/-- Planar volume restricted to a direction event and positive squared radius. -/
noncomputable def coneVolume (region : Set (Carrier × Carrier)) :
    Measure (Space.product borel borel) :=
  Geometry.planeVolume.restrict (Set.inter puncturedPlane region)

private theorem positive_ray_mass (upper : Carrier) :
    (volume.restrict (Ioi zero)) (Iio upper) = ENNReal.ofReal upper := by
  rw [Measure.restrict_apply _ _ (measurable_iio upper)]
  have intersection : Set.inter (Iio upper) (Ioi zero) = Ioo zero upper :=
    Set.ext (fun _ => and_comm)
  rw [intersection, volume_ioo, sub_eq_add_neg, neg_zero, add_zero]

/-- Every measurable direction event has finite reference area in the unit disk. -/
@[trust_claim] theorem disk_direction_finite (region : Set (Carrier × Carrier)) :
    ENNReal.Finite (Geometry.planeVolume (Set.inter Proposal.disk region)) := by
  have finite := Geometry.disk_normalizable.finite.univ_finite
  rw [Measure.restrict_apply_univ] at finite
  exact ENNReal.finite_of_le (Geometry.planeVolume.mono (fun _ member => member.1)) finite

/-- The squared-radius pushforward of a conical volume is constant-density positive Lebesgue volume. -/
@[trust_claim] theorem coneVolume_radius_law {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    (coneVolume region).map Proposal.radius Proposal.radius_measurable =
      Measure.smul (Geometry.planeVolume (Set.inter Proposal.disk region))
        (volume.restrict (Ioi zero)) := by
  apply measure_ext_iio
  · intro upper
    rw [Measure.smul_apply_measurable _ _ (measurable_iio upper), positive_ray_mass]
    exact ENNReal.mul_finite (disk_direction_finite region) (ENNReal.ofReal_finite upper)
  · intro upper
    rw [Measure.map_apply _ _ _ (measurable_iio upper), coneVolume,
      Measure.restrict_apply _ _ (Proposal.radius_measurable (measurable_iio upper)),
      Measure.smul_apply_measurable _ _ (measurable_iio upper), positive_ray_mass]
    have intersection : Set.inter (Set.preimage Proposal.radius (Iio upper))
          (Set.inter puncturedPlane region) = Set.inter (Radial.radialRegion upper) region := by
      apply Set.ext
      intro point
      exact ⟨fun member => ⟨⟨member.2.1, member.1⟩, member.2.2⟩,
        fun member => ⟨member.1.2, member.1.1, member.2⟩⟩
    rw [intersection]
    by_cases positive : lt zero upper
    · let value : NNReal := ⟨upper, positive.1⟩
      let root := sqrt value
      have squared : mul root.val root.val = upper :=
        congrArg (fun number : NNReal => number.val) (sqrt_square value)
      have rootPositive : lt zero root.val := sqrt_positive value positive
      have mass := Radial.radialRegion_volume root.val rootPositive measurable invariant
      rw [squared, ENNReal.mul_comm] at mass
      exact mass
    · have nonpositive := not_lt_iff_le.mp positive
      have empty : Set.inter (Radial.radialRegion upper) region = Set.empty := by
        apply Set.ext
        intro point
        exact ⟨fun member => member.1.1.2 (le_trans member.1.2.1 nonpositive), False.elim⟩
      rw [empty, Geometry.planeVolume.empty_apply, ENNReal.ofReal_eq_zero_iff.mpr nonpositive,
        ENNReal.mul_zero]

/-- The Gaussian radial weight as a function of squared radius. -/
noncomputable def gaussianRadialWeight (value : Carrier) : ENNReal :=
  ENNReal.ofReal (exp (neg (div value (selection.ofRat 2))))

@[trust_claim] theorem gaussianRadialWeight_measurable :
    ENNRealMeasurable borel gaussianRadialWeight :=
  ofReal_measurable.comp (exp_measurable.comp (neg_measurable.comp (measurable_div
    (MeasurableMap.identity borel) (MeasurableMap.constant _ _ (selection.ofRat 2)))))

private theorem gaussianRadialWeight_eq :
    gaussianRadialWeight = Exponential.weight (inverse (selection.ofRat 2)) := by
  funext value
  unfold gaussianRadialWeight Exponential.weight
  rw [div_eq_mul_inverse, mul_comm]

/-- The unnormalized squared-radius Gaussian weight has total mass two. -/
@[trust_claim] theorem gaussianRadialWeight_integral :
    lintegral (volume.restrict (Ioi zero)) gaussianRadialWeight =
      ENNReal.ofReal (selection.ofRat 2) := by
  rw [gaussianRadialWeight_eq,
    Exponential.integral _ (inverse_of_positive_positive ofRat_two_positive), inverse_inverse]

/-- The Gaussian radial weight splits under translation. -/
@[trust_claim] theorem gaussianRadialWeight_add (shift value : Carrier) :
    gaussianRadialWeight (add shift value) =
      ENNReal.mul (gaussianRadialWeight shift) (gaussianRadialWeight value) := by
  rw [gaussianRadialWeight_eq]
  exact Exponential.weight_add _ shift value

/-- The exact Gaussian radial tail integral at every real threshold. -/
@[trust_claim] theorem gaussianRadialWeight_tail (threshold : Carrier) :
    lintegral (volume.restrict (Ioi threshold)) gaussianRadialWeight =
      ENNReal.mul (gaussianRadialWeight threshold) (ENNReal.ofReal (selection.ofRat 2)) := by
  rw [gaussianRadialWeight_eq,
    Exponential.tail _ threshold (inverse_of_positive_positive ofRat_two_positive), inverse_inverse]

/-- The excluded zero-radius fiber is planar-null, so it changes no Gaussian or volume integral. -/
@[trust_claim] theorem puncturedPlane_complement_null :
    Geometry.planeVolume.NullSet (Set.complement puncturedPlane) := by
  have axisNull : Geometry.planeVolume.NullSet (Set.product (Set.singleton zero) Set.univ) := by
    change Geometry.planeVolume (Set.product (Set.singleton zero) Set.univ) = ENNReal.zero
    rw [Geometry.planeVolume,
      Measure.prod_apply_product _ _ _ (measurable_singleton zero) borel.univ, volume_singleton,
      ENNReal.zero_mul]
  apply axisNull.mono
  intro point outside
  have leftBound : le (mul point.1 point.1) (Proposal.radius point) := by
    have bound :=
      (add_le_add_left_iff (shift := mul point.1 point.1)).mpr (mul_self_nonnegative point.2)
    simp only [add_zero] at bound
    exact bound
  have nonpositive : le (Proposal.radius point) zero := not_lt_iff_le.mp outside
  have squareZero := le_antisymm (le_trans leftBound nonpositive) (mul_self_nonnegative point.1)
  have coordinateZero : point.1 = zero := (mul_eq_zero_iff.mp squareZero).elim id id
  exact ⟨coordinateZero, True.intro⟩

@[trust_claim] theorem coneVolume_eq_restrict {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region) :
    coneVolume region = Geometry.planeVolume.restrict region := by
  unfold coneVolume
  rw [Set.inter_comm puncturedPlane region, ← Measure.restrict_restrict _ _ measurable,
    Geometry.planeVolume.restrict_eq_self_of_complement_null puncturedPlane_complement_null]

/-- The unnormalized planar Gaussian density exp(-(x²+y²)/2). -/
noncomputable def gaussianPlane : Measure (Space.product borel borel) :=
  Geometry.planeVolume.withDensity (fun point => gaussianRadialWeight (Proposal.radius point))

/-- Every direction event has Gaussian mass twice its unit-disk area. -/
@[trust_claim] theorem gaussianPlane_direction {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    gaussianPlane region =
      ENNReal.mul (ENNReal.ofReal (selection.ofRat 2))
        (Geometry.planeVolume (Set.inter Proposal.disk region)) := by
  rw [gaussianPlane, Measure.withDensity_apply _ _ measurable, ← coneVolume_eq_restrict measurable,
    ← lintegral_map _ Proposal.radius Proposal.radius_measurable gaussianRadialWeight_measurable,
    coneVolume_radius_law measurable invariant, lintegral_smul_measure,
    gaussianRadialWeight_integral, ENNReal.mul_comm]

/-- Radial tails of the Gaussian density scale every direction event by the same exponential factor. -/
@[trust_claim] theorem gaussianPlane_direction_tail (threshold : Carrier)
    (nonnegative : le zero threshold) {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    gaussianPlane (Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) =
      ENNReal.mul (gaussianRadialWeight threshold) (gaussianPlane region) := by
  have tailMeasurable := Proposal.radius_measurable (measurable_ioi threshold)
  have intersection := (Space.product borel borel).inter tailMeasurable measurable
  rw [gaussianPlane, Measure.withDensity_apply _ _ intersection,
    ← Measure.restrict_restrict _ _ tailMeasurable, ← coneVolume_eq_restrict measurable,
    ← lintegral_map _ Proposal.radius Proposal.radius_measurable gaussianRadialWeight_measurable,
    Measure.map_restrict _ _ _ (measurable_ioi threshold),
    coneVolume_radius_law measurable invariant,
    Measure.restrict_smul _ _ (measurable_ioi threshold),
    Measure.restrict_restrict _ _ (measurable_ioi threshold)]
  have ray : Set.inter (Ioi threshold) (Ioi zero) = Ioi threshold := by
    apply Set.ext
    intro value
    exact ⟨fun member => member.1, fun member => ⟨member, lt_of_le_of_lt nonnegative member⟩⟩
  rw [ray, lintegral_smul_measure, gaussianRadialWeight_tail]
  change ENNReal.mul (Geometry.planeVolume (Set.inter Proposal.disk region))
    (ENNReal.mul (gaussianRadialWeight threshold) (ENNReal.ofReal (selection.ofRat 2))) =
      ENNReal.mul (gaussianRadialWeight threshold) (gaussianPlane region)
  rw [gaussianPlane_direction measurable invariant, ← ENNReal.mul_assoc,
    ENNReal.mul_comm (Geometry.planeVolume (Set.inter Proposal.disk region)), ENNReal.mul_assoc,
    ENNReal.mul_comm (Geometry.planeVolume (Set.inter Proposal.disk region))]

private theorem gaussianPlane_total :
    gaussianPlane Set.univ =
      ENNReal.mul (ENNReal.ofReal (selection.ofRat 2))
        ((Geometry.planeVolume.restrict Proposal.disk) Set.univ) := by
  have mass := gaussianPlane_direction (region := Set.univ) (Space.product borel borel).univ
    (fun _ _ _ => Iff.rfl)
  rw [Set.inter_univ_right] at mass
  rw [Measure.restrict_apply_univ]
  exact mass

/-- The planar Gaussian density has finite nonzero mass, proved from disk geometry and radial integration. -/
@[trust_claim] theorem gaussianPlane_normalizable : Measure.IsNormalizable gaussianPlane := by
  constructor
  · constructor
    rw [gaussianPlane_total]
    exact ENNReal.mul_finite (ENNReal.ofReal_finite _) Geometry.disk_normalizable.finite.univ_finite
  · intro empty
    rw [gaussianPlane_total] at empty
    rcases ENNReal.mul_eq_zero_iff.mp empty with factorZero | diskZero
    · exact ofRat_two_positive.2 (ENNReal.ofReal_eq_zero_iff.mp factorZero)
    · exact Geometry.disk_normalizable.nonzero diskZero

/-- Normalized analytic planar Gaussian density. -/
noncomputable def gaussianPlaneLaw : Measure (Space.product borel borel) :=
  Measure.normalize gaussianPlane gaussianPlane_normalizable

@[trust_claim] theorem gaussianPlaneLaw_probability : Measure.IsProbability gaussianPlaneLaw :=
  Measure.normalize_isProbability gaussianPlane gaussianPlane_normalizable

private theorem cancel_finite_positive {factor left right : ENNReal}
    (finite : ENNReal.Finite factor) (positive : ENNReal.lt ENNReal.zero factor)
    (equal : ENNReal.mul factor left = ENNReal.mul factor right) : left = right := by
  apply ENNReal.le_antisymm
  · apply (ENNReal.mul_le_mul_left_iff finite positive).mp
    exact equal.symm ▸ ENNReal.le_refl (ENNReal.mul factor right)
  · apply (ENNReal.mul_le_mul_left_iff finite positive).mp
    exact equal ▸ ENNReal.le_refl (ENNReal.mul factor left)

/-- The analytic Gaussian density and the actual accepted proposal have identical direction laws. -/
@[trust_claim] theorem gaussianPlaneLaw_direction {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    gaussianPlaneLaw region = Acceptance.acceptedLimit region := by
  have gaussian := congrArg (fun measure : Measure (Space.product borel borel) => measure region)
    (Measure.smul_normalize gaussianPlane gaussianPlane_normalizable)
  rw [Measure.smul_apply_measurable _ _ measurable] at gaussian
  have diskMass := congrArg (fun measure : Measure (Space.product borel borel) => measure region)
    (Measure.smul_normalize (Geometry.planeVolume.restrict Proposal.disk)
      Geometry.disk_normalizable)
  rw [Measure.smul_apply_measurable _ _ measurable, ← Geometry.acceptedLimit_volume,
    Measure.restrict_apply _ _ measurable, Set.inter_comm region Proposal.disk] at diskMass
  apply cancel_finite_positive gaussianPlane_normalizable.finite.univ_finite
    (ENNReal.zero_lt_iff_ne_zero.mpr gaussianPlane_normalizable.nonzero)
  change ENNReal.mul (gaussianPlane Set.univ) ((Measure.normalize gaussianPlane gaussianPlane_normalizable) region) = _
  rw [gaussian, gaussianPlane_direction measurable invariant, gaussianPlane_total,
    ENNReal.mul_assoc, diskMass]

/-- The normalized analytic Gaussian has the same radius/direction tail factorization as the sampler. -/
@[trust_claim] theorem gaussianPlaneLaw_direction_tail (threshold : Carrier)
    (nonnegative : le zero threshold) {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    gaussianPlaneLaw (Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) =
      ENNReal.mul (gaussianRadialWeight threshold) (gaussianPlaneLaw region) := by
  unfold gaussianPlaneLaw
  rw [Measure.normalize_def]
  rw [Measure.smul_apply_measurable _ _
      ((Space.product borel borel).inter (Proposal.radius_measurable (measurable_ioi threshold))
        measurable),
    Measure.smul_apply_measurable _ _ measurable,
    gaussianPlane_direction_tail threshold nonnegative measurable invariant, ← ENNReal.mul_assoc,
    ENNReal.mul_comm _ (gaussianRadialWeight threshold), ENNReal.mul_assoc]

/-- The source output and normalized analytic Gaussian density agree on every direction event. -/
@[trust_claim] theorem limitingLaw_gaussian_direction {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) : limitingLaw region = gaussianPlaneLaw region :=
  (TransformRadial.limitingLaw_direction measurable invariant).trans
    (gaussianPlaneLaw_direction measurable invariant).symm

end RePPL.Distributions.Normal.Polar.Cone
