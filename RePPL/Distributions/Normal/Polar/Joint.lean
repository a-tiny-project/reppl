module

public import RePPL.Distributions.Normal.Polar.Coordinates
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Joint

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Measurable.Substitution Ch.Meaning.Measurable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis

private theorem probability_restrict_full {measure : Measure (Space.product borel borel)}
    (probability : Measure.IsProbability measure)
    (full : measure Cone.puncturedPlane = ENNReal.one) :
    measure.restrict Cone.puncturedPlane = measure := by
  apply measure.restrict_eq_self_of_complement_null
  have sum := measure.add_complement Cone.puncturedPlane_measurable
  rw [full, probability.univ_eq_one] at sum
  exact ENNReal.add_left_cancel_of_finite (show ENNReal.Finite ENNReal.one from True.intro)
    (sum.trans (ENNReal.add_zero ENNReal.one).symm)

/-- The limiting source assigns zero mass to the singular coordinate fiber. -/
@[trust_claim] theorem limitingLaw_restrict_punctured :
    limitingLaw.restrict Cone.puncturedPlane = limitingLaw := by
  apply probability_restrict_full limitingLaw_probability
  have mass := TransformRadial.limitingLaw_radius_tail zero (le_refl zero)
  rw [zero_div, neg_zero, exp_zero] at mass
  exact mass.trans (ENNReal.ofReal_toReal_finite NNReal.one)

/-- The normalized analytic Gaussian assigns zero mass to the singular coordinate fiber. -/
@[trust_claim] theorem gaussianPlaneLaw_restrict_punctured :
    Cone.gaussianPlaneLaw.restrict Cone.puncturedPlane = Cone.gaussianPlaneLaw := by
  apply probability_restrict_full Cone.gaussianPlaneLaw_probability
  have mass := Cone.gaussianPlaneLaw_direction_tail zero (le_refl zero) (region := Set.univ)
    (Space.product borel borel).univ (fun _ _ _ => Iff.rfl)
  rw [Set.inter_univ_right, Cone.gaussianPlaneLaw_probability.univ_eq_one, ENNReal.mul_one,
    Cone.gaussianRadialWeight, zero_div, neg_zero, exp_zero] at mass
  exact mass.trans (ENNReal.ofReal_toReal_finite NNReal.one)

theorem congr_on_punctured (measure : Measure (Space.product borel borel))
    (supported : measure.restrict Cone.puncturedPlane = measure)
    {left right : Set (Carrier × Carrier)}
    (leftMeasurable : (Space.product borel borel).Measurable left)
    (rightMeasurable : (Space.product borel borel).Measurable right)
    (agree : ∀ point, Cone.puncturedPlane point → (left point ↔ right point)) :
    measure left = measure right := by
  have leftMass :=
    congrArg (fun measure : Measure (Space.product borel borel) => measure left) supported
  have rightMass :=
    congrArg (fun measure : Measure (Space.product borel borel) => measure right) supported
  rw [Measure.restrict_apply _ _ leftMeasurable] at leftMass
  rw [Measure.restrict_apply _ _ rightMeasurable] at rightMass
  have intersection : Set.inter left Cone.puncturedPlane = Set.inter right Cone.puncturedPlane := by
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

private theorem finite_ext_ioi {left right : Measure borel} (leftFinite : Measure.IsFinite left)
    (rightFinite : Measure.IsFinite right) (total : left Set.univ = right Set.univ)
    (tails : ∀ threshold, left (Ioi threshold) = right (Ioi threshold)) : left = right := by
  have reflected : left.map neg neg_measurable = right.map neg neg_measurable := by
    apply finite_measure_ext_iio (leftFinite.map neg neg_measurable)
      (rightFinite.map neg neg_measurable)
    · rw [Measure.map_apply _ _ _ borel.univ, Measure.map_apply _ _ _ borel.univ, Set.preimage_univ]
      exact total
    · intro upper
      have preimage : Set.preimage neg (Iio upper) = Ioi (neg upper) := by
        apply Set.ext
        intro value
        have order := @neg_lt_neg_iff (neg upper) value
        rw [neg_neg] at order
        exact order
      rw [Measure.map_apply _ _ _ (measurable_iio upper),
        Measure.map_apply _ _ _ (measurable_iio upper), preimage]
      exact tails (neg upper)
  exact (reflect_twice left).symm.trans
    ((congrArg (fun measure : Measure borel => measure.map neg neg_measurable) reflected).trans
      (reflect_twice right))

/-- The source and analytic Gaussian laws agree on all direction events
intersected with radial tails, at every threshold. Below zero the tail holds
the whole punctured plane, where both laws live. -/
@[trust_claim] theorem limitingLaw_gaussian_direction_tail (threshold : Carrier)
    {region : Set (Carrier × Carrier)} (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    limitingLaw (Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) =
      Cone.gaussianPlaneLaw (Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) := by
  by_cases nonnegative : le zero threshold
  · rw [TransformRadial.limitingLaw_radius_direction_tail threshold nonnegative measurable
        invariant,
      Cone.gaussianPlaneLaw_direction_tail threshold nonnegative measurable invariant,
      Cone.limitingLaw_gaussian_direction measurable invariant]
    rfl
  · have negative := not_le_iff_lt.mp nonnegative
    have intersection := (Space.product borel borel).inter
      (Proposal.radius_measurable (measurable_ioi threshold)) measurable
    have agree : ∀ point,
        Cone.puncturedPlane point →
          ((Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) point ↔
            region point) := by
      intro point positive
      exact ⟨fun member => member.2, fun member => ⟨lt_of_lt_of_le negative positive.1, member⟩⟩
    exact (congr_on_punctured limitingLaw limitingLaw_restrict_punctured intersection measurable
        agree).trans
      ((Cone.limitingLaw_gaussian_direction measurable invariant).trans (congr_on_punctured
        Cone.gaussianPlaneLaw gaussianPlaneLaw_restrict_punctured intersection measurable
        agree).symm)

private theorem direction_radius_law {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region) :
    (limitingLaw.restrict (Set.preimage Coordinates.direction region)).map Proposal.radius
        Proposal.radius_measurable =
      (Cone.gaussianPlaneLaw.restrict (Set.preimage Coordinates.direction region)).map
        Proposal.radius Proposal.radius_measurable := by
  have directionMeasurable := Coordinates.direction_measurable measurable
  have invariant := Coordinates.direction_preimage_invariant region
  apply finite_ext_ioi
    ((limitingLaw_probability.to_finite.restrict _).map Proposal.radius Proposal.radius_measurable)
    ((Cone.gaussianPlaneLaw_probability.to_finite.restrict _).map Proposal.radius
      Proposal.radius_measurable)
  · rw [Measure.map_apply _ _ _ borel.univ, Measure.map_apply _ _ _ borel.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact Cone.limitingLaw_gaussian_direction directionMeasurable invariant
  · intro threshold
    rw [Measure.map_apply _ _ _ (measurable_ioi threshold),
      Measure.map_apply _ _ _ (measurable_ioi threshold),
      Measure.restrict_apply _ _ (Proposal.radius_measurable (measurable_ioi threshold)),
      Measure.restrict_apply _ _ (Proposal.radius_measurable (measurable_ioi threshold))]
    exact limitingLaw_gaussian_direction_tail threshold directionMeasurable invariant

/-- The source and analytic Gaussian have equal joint laws in radius/direction coordinates. -/
@[trust_claim] theorem radialCoordinates_law :
    limitingLaw.map Coordinates.radialCoordinates Coordinates.radialCoordinates_measurable =
      Cone.gaussianPlaneLaw.map Coordinates.radialCoordinates
        Coordinates.radialCoordinates_measurable := by
  apply Measure.ext_of_generate (Space.Rectangle borel (Space.product borel borel))
    (Space.product_eq_generated_rectangles _ _) (Space.rectangle_piSystem _ _)
    (Space.rectangle_contains_univ _ _)
    (limitingLaw_probability.map Coordinates.radialCoordinates
      Coordinates.radialCoordinates_measurable).to_finite
    (Cone.gaussianPlaneLaw_probability.map Coordinates.radialCoordinates
      Coordinates.radialCoordinates_measurable).to_finite
  intro rectangle member
  rcases member with ⟨radial, angular, radialMeasurable, angularMeasurable, rfl⟩
  have rectangleMeasurable := Space.product_set_measurable borel (Space.product borel borel)
    radialMeasurable angularMeasurable
  rw [Measure.map_apply _ _ _ rectangleMeasurable, Measure.map_apply _ _ _ rectangleMeasurable]
  have mass := congrArg (fun measure : Measure borel => measure radial)
    (direction_radius_law angularMeasurable)
  rw [Measure.map_apply _ _ _ radialMeasurable, Measure.map_apply _ _ _ radialMeasurable,
    Measure.restrict_apply _ _ (Proposal.radius_measurable radialMeasurable),
    Measure.restrict_apply _ _ (Proposal.radius_measurable radialMeasurable)] at mass
  exact mass

theorem reconstruct_measure (measure : Measure (Space.product borel borel))
    (supported : measure.restrict Cone.puncturedPlane = measure) :
    (measure.map Coordinates.radialCoordinates Coordinates.radialCoordinates_measurable).map
        Coordinates.radialReconstruction Coordinates.radialReconstruction_measurable = measure := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable,
    Measure.map_apply _ _ _ (Coordinates.radialReconstruction_measurable measurable)]
  apply congr_on_punctured measure supported
    (Coordinates.radialCoordinates_measurable
      (Coordinates.radialReconstruction_measurable measurable))
    measurable
  intro point positive
  change region (Coordinates.radialReconstruction (Coordinates.radialCoordinates point)) ↔ region point
  rw [Coordinates.radialReconstruction_coordinates positive]

/-- The actual ideal polar output equals the normalized analytic Gaussian density on all measurable sets. -/
@[trust_claim] theorem limitingLaw_eq_gaussianPlaneLaw : limitingLaw = Cone.gaussianPlaneLaw :=
  (reconstruct_measure limitingLaw limitingLaw_restrict_punctured).symm.trans
    ((congrArg
        (fun measure : Measure (Space.product borel (Space.product borel borel)) =>
          measure.map Coordinates.radialReconstruction Coordinates.radialReconstruction_measurable)
        radialCoordinates_law).trans
      (reconstruct_measure Cone.gaussianPlaneLaw gaussianPlaneLaw_restrict_punctured))

/-- At a positive budget every reading of the source, conditioned on success, has the analytic Gaussian pair density. -/
@[trust_claim] theorem sample_lawGaussianPlane {count : Nat}
    (s : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) (sample (count + 1))) :
    Measure.normalize (Kernel.accepted s.kernel ()) (sample_lawNormalizable s) =
      Cone.gaussianPlaneLaw.map Proposal.pointLift Proposal.pointLift_measurable :=
  (sample_normalize_limit s).trans (congrArg
    (fun measure : Measure (Space.product borel borel) =>
      measure.map Proposal.pointLift Proposal.pointLift_measurable)
    limitingLaw_eq_gaussianPlaneLaw)

end RePPL.Distributions.Normal.Polar.Joint
