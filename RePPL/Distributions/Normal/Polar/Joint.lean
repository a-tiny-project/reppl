import RePPL.Distributions.Normal.Polar.Coordinates
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis

private theorem probability_restrict_full {measure : Measure (Space.product borel borel)}
    (probability : Measure.IsProbability measure) (full : measure puncturedPlane = ENNReal.one) :
    measure.restrict puncturedPlane = measure := by
  apply measure.restrict_eq_self_of_complement_null
  have sum := measure.add_complement puncturedPlane_measurable
  rw [full, probability.univ_eq_one] at sum
  exact ENNReal.add_left_cancel_of_finite (show ENNReal.Finite ENNReal.one from True.intro)
    (sum.trans (ENNReal.add_zero ENNReal.one).symm)

/-- The limiting source assigns zero mass to the singular coordinate fiber. -/
@[trust_claim] theorem limitingLaw_restrict_punctured : limitingLaw.restrict puncturedPlane = limitingLaw := by
  apply probability_restrict_full limitingLaw_probability
  have mass := limitingLaw_radius_tail zero (le_refl zero)
  rw [zero_div, neg_zero, exp_zero] at mass
  exact mass.trans (ENNReal.ofReal_toReal_finite NNReal.one)

/-- The normalized analytic Gaussian assigns zero mass to the singular coordinate fiber. -/
@[trust_claim] theorem gaussianPlaneLaw_restrict_punctured : gaussianPlaneLaw.restrict puncturedPlane = gaussianPlaneLaw := by
  apply probability_restrict_full gaussianPlaneLaw_probability
  have mass := gaussianPlaneLaw_direction_tail zero (le_refl zero)
    (region := Set.univ) (Space.product borel borel).univ (fun _ _ _ => Iff.rfl)
  rw [Set.inter_univ_right, gaussianPlaneLaw_probability.univ_eq_one, ENNReal.mul_one,
    gaussianRadialWeight, zero_div, neg_zero, exp_zero] at mass
  exact mass.trans (ENNReal.ofReal_toReal_finite NNReal.one)

theorem congr_on_punctured (measure : Measure (Space.product borel borel))
    (supported : measure.restrict puncturedPlane = measure)
    {left right : Set (Carrier × Carrier)}
    (leftMeasurable : (Space.product borel borel).Measurable left)
    (rightMeasurable : (Space.product borel borel).Measurable right)
    (agree : ∀ point, puncturedPlane point → (left point ↔ right point)) : measure left = measure right := by
  have leftMass := congrArg (fun measure : Measure (Space.product borel borel) => measure left) supported
  have rightMass := congrArg (fun measure : Measure (Space.product borel borel) => measure right) supported
  rw [Measure.restrict_apply _ _ leftMeasurable] at leftMass
  rw [Measure.restrict_apply _ _ rightMeasurable] at rightMass
  have intersection : Set.inter left puncturedPlane = Set.inter right puncturedPlane := by
    apply Set.ext
    intro point
    exact ⟨fun member => ⟨(agree point member.2).mp member.1, member.2⟩,
      fun member => ⟨(agree point member.2).mpr member.1, member.2⟩⟩
  exact leftMass.symm.trans ((congrArg measure intersection).trans rightMass)

private theorem reflect_twice (measure : Measure borel) :
    (measure.map neg neg_measurable).map neg neg_measurable = measure := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable, Measure.map_apply _ _ _ (neg_measurable measurable)]
  apply congrArg measure
  apply Set.ext
  intro value
  change region (neg (neg value)) ↔ region value
  rw [neg_neg]

private theorem finite_ext_ioi {left right : Measure borel}
    (leftFinite : Measure.IsFinite left) (rightFinite : Measure.IsFinite right)
    (total : left Set.univ = right Set.univ)
    (tails : ∀ threshold, left (Ioi threshold) = right (Ioi threshold)) : left = right := by
  have reflected : left.map neg neg_measurable = right.map neg neg_measurable := by
    apply finite_measure_ext_iio (leftFinite.map neg neg_measurable) (rightFinite.map neg neg_measurable)
    · rw [Measure.map_apply _ _ _ borel.univ, Measure.map_apply _ _ _ borel.univ, Set.preimage_univ]
      exact total
    · intro upper
      have preimage : Set.preimage neg (Iio upper) = Ioi (neg upper) := by
        apply Set.ext
        intro value
        have order := @neg_lt_neg_iff (neg upper) value
        rw [neg_neg] at order
        exact order
      rw [Measure.map_apply _ _ _ (measurable_iio upper), Measure.map_apply _ _ _ (measurable_iio upper), preimage]
      exact tails (neg upper)
  exact (reflect_twice left).symm.trans
    ((congrArg (fun measure : Measure borel => measure.map neg neg_measurable) reflected).trans (reflect_twice right))

/-- The source and analytic Gaussian laws agree on all direction events
intersected with radial tails, at every threshold. Below zero the tail holds
the whole punctured plane, where both laws live. -/
@[trust_claim] theorem limitingLaw_gaussian_direction_tail (threshold : Carrier)
    {region : Set (Carrier × Carrier)} (measurable : (Space.product borel borel).Measurable region)
    (invariant : DirectionInvariant region) :
    limitingLaw (Set.inter (Set.preimage radius (Ioi threshold)) region) =
      gaussianPlaneLaw (Set.inter (Set.preimage radius (Ioi threshold)) region) := by
  by_cases nonnegative : le zero threshold
  · rw [limitingLaw_radius_direction_tail threshold nonnegative measurable invariant,
      gaussianPlaneLaw_direction_tail threshold nonnegative measurable invariant,
      limitingLaw_gaussian_direction measurable invariant]
    rfl
  · have negative := not_le_iff_lt.mp nonnegative
    have intersection := (Space.product borel borel).inter (radius_measurable (measurable_ioi threshold)) measurable
    have agree : ∀ point, puncturedPlane point →
        ((Set.inter (Set.preimage radius (Ioi threshold)) region) point ↔ region point) := by
      intro point positive
      exact ⟨fun member => member.2, fun member => ⟨lt_of_lt_of_le negative positive.1, member⟩⟩
    exact (congr_on_punctured limitingLaw limitingLaw_restrict_punctured intersection measurable agree).trans
      ((limitingLaw_gaussian_direction measurable invariant).trans
        (congr_on_punctured gaussianPlaneLaw gaussianPlaneLaw_restrict_punctured intersection measurable agree).symm)

private theorem direction_radius_law {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region) :
    (limitingLaw.restrict (Set.preimage direction region)).map radius radius_measurable =
      (gaussianPlaneLaw.restrict (Set.preimage direction region)).map radius radius_measurable := by
  have directionMeasurable := direction_measurable measurable
  have invariant := direction_preimage_invariant region
  apply finite_ext_ioi ((limitingLaw_probability.to_finite.restrict _).map radius radius_measurable)
    ((gaussianPlaneLaw_probability.to_finite.restrict _).map radius radius_measurable)
  · rw [Measure.map_apply _ _ _ borel.univ, Measure.map_apply _ _ _ borel.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact limitingLaw_gaussian_direction directionMeasurable invariant
  · intro threshold
    rw [Measure.map_apply _ _ _ (measurable_ioi threshold), Measure.map_apply _ _ _ (measurable_ioi threshold),
      Measure.restrict_apply _ _ (radius_measurable (measurable_ioi threshold)),
      Measure.restrict_apply _ _ (radius_measurable (measurable_ioi threshold))]
    exact limitingLaw_gaussian_direction_tail threshold directionMeasurable invariant

/-- The source and analytic Gaussian have equal joint laws in radius/direction coordinates. -/
@[trust_claim] theorem radialCoordinates_law : limitingLaw.map radialCoordinates radialCoordinates_measurable =
    gaussianPlaneLaw.map radialCoordinates radialCoordinates_measurable := by
  apply Measure.ext_of_generate (Space.Rectangle borel (Space.product borel borel))
    (Space.product_eq_generated_rectangles _ _) (Space.rectangle_piSystem _ _)
    (Space.rectangle_contains_univ _ _)
    (limitingLaw_probability.map radialCoordinates radialCoordinates_measurable).to_finite
    (gaussianPlaneLaw_probability.map radialCoordinates radialCoordinates_measurable).to_finite
  intro rectangle member
  rcases member with ⟨radial, angular, radialMeasurable, angularMeasurable, rfl⟩
  have rectangleMeasurable := Space.product_set_measurable borel (Space.product borel borel)
    radialMeasurable angularMeasurable
  rw [Measure.map_apply _ _ _ rectangleMeasurable, Measure.map_apply _ _ _ rectangleMeasurable]
  have mass := congrArg (fun measure : Measure borel => measure radial) (direction_radius_law angularMeasurable)
  rw [Measure.map_apply _ _ _ radialMeasurable, Measure.map_apply _ _ _ radialMeasurable,
    Measure.restrict_apply _ _ (radius_measurable radialMeasurable),
    Measure.restrict_apply _ _ (radius_measurable radialMeasurable)] at mass
  exact mass

theorem reconstruct_measure (measure : Measure (Space.product borel borel))
    (supported : measure.restrict puncturedPlane = measure) :
    (measure.map radialCoordinates radialCoordinates_measurable).map radialReconstruction radialReconstruction_measurable =
      measure := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable,
    Measure.map_apply _ _ _ (radialReconstruction_measurable measurable)]
  apply congr_on_punctured measure supported
    (radialCoordinates_measurable (radialReconstruction_measurable measurable)) measurable
  intro point positive
  change region (radialReconstruction (radialCoordinates point)) ↔ region point
  rw [radialReconstruction_coordinates positive]

/-- The actual ideal polar output equals the normalized analytic Gaussian density on all measurable sets. -/
@[trust_claim] theorem limitingLaw_eq_gaussianPlaneLaw : limitingLaw = gaussianPlaneLaw :=
  (reconstruct_measure limitingLaw limitingLaw_restrict_punctured).symm.trans
    ((congrArg (fun measure : Measure (Space.product borel (Space.product borel borel)) =>
      measure.map radialReconstruction radialReconstruction_measurable) radialCoordinates_law).trans
        (reconstruct_measure gaussianPlaneLaw gaussianPlaneLaw_restrict_punctured))

/-- Every positive-budget Church sample conditioned on success has the analytic Gaussian pair density. -/
@[trust_claim] theorem sample_gaussianPlaneLaw (count : Nat) :
    Measure.normalize (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ())
      (sample_success_normalizable count) = gaussianPlaneLaw :=
  (sample_normalize_eq_limit count).trans limitingLaw_eq_gaussianPlaneLaw

end RePPL.Distributions.Normal.Polar
