module

public import RePPL.Distributions.Normal.Polar.Joint
public import RePPL.Distributions.Normal
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Standard

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Measurable.Substitution Ch.Meaning.Measurable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis

/-- The standard-normal parameter uses variance one. -/
noncomputable def standardParameters : Normal.Parameters := ⟨(zero, one), NNReal.one_positive⟩

/-- The standard Normal law. -/
noncomputable abbrev standardNormal : Measure borel := Normal.kernel standardParameters

/-- Independent standard-normal factors from the existing parameterized distribution library. -/
noncomputable def standardPair : Measure (Space.product borel borel) :=
  Measure.prod (Normal.kernel standardParameters) (Normal.kernel standardParameters)
    (Measure.SFinite.ofFinite (Normal.probability standardParameters).to_finite)

@[trust_claim] theorem standardPair_probability : Measure.IsProbability standardPair := by
  constructor
  have productUniv : Set.product (Set.univ : Set Carrier) (Set.univ : Set Carrier) = Set.univ :=
    Set.ext (fun _ => ⟨fun _ => True.intro, fun _ => ⟨True.intro, True.intro⟩⟩)
  rw [standardPair, ← productUniv, Measure.prod_apply_product _ _ _ borel.univ borel.univ,
    (Normal.probability standardParameters).univ_eq_one, ENNReal.mul_one]

private theorem density_rectangle {density : Carrier → ENNReal}
    (densityMeasurable : ENNRealMeasurable borel density) {left right : Set Carrier}
    (leftMeasurable : borel.Measurable left) (rightMeasurable : borel.Measurable right) :
    (Geometry.planeVolume.withDensity
          (fun point => ENNReal.mul (density point.1) (density point.2)))
        (Set.product left right) =
      ENNReal.mul ((volume.withDensity density) left) ((volume.withDensity density) right) := by
  let first := ennrealIndicator left density
  let second := ennrealIndicator right density
  have firstMeasurable : ENNRealMeasurable borel first :=
    ENNRealMeasurable.indicator leftMeasurable densityMeasurable
  have secondMeasurable : ENNRealMeasurable borel second :=
    ENNRealMeasurable.indicator rightMeasurable densityMeasurable
  have rectangle := Space.product_set_measurable borel borel leftMeasurable rightMeasurable
  have same : ennrealIndicator (Set.product left right)
        (fun point : Carrier × Carrier => ENNReal.mul (density point.1) (density point.2)) =
      (fun point => ENNReal.mul (first point.1) (second point.2)) := by
    funext point
    classical
    by_cases memberLeft : left point.1 <;> by_cases memberRight : right point.2 <;>
      simp [ennrealIndicator, ennrealPiecewise, Set.product, first, second, memberLeft, memberRight,
        ENNReal.zero_mul, ENNReal.mul_zero]
  rw [Measure.withDensity_apply _ _ rectangle,
    ← lintegral_indicator Geometry.planeVolume _ rectangle, same, Geometry.planeVolume,
    lintegral_prod _ _ _
      (ENNRealMeasurable.mul (firstMeasurable.comp (Space.first_measurable borel borel))
        (secondMeasurable.comp (Space.second_measurable borel borel)))]
  have inner : (fun firstValue =>
        lintegral volume (fun secondValue => ENNReal.mul (first firstValue) (second secondValue))) =
      (fun firstValue => ENNReal.mul (lintegral volume second) (first firstValue)) := by
    funext firstValue
    exact (lintegral_smul volume _ secondMeasurable).trans (ENNReal.mul_comm _ _)
  rw [inner, lintegral_smul _ _ firstMeasurable, ENNReal.mul_comm,
    lintegral_indicator volume _ leftMeasurable, lintegral_indicator volume _ rightMeasurable,
    Measure.withDensity_apply _ _ leftMeasurable, Measure.withDensity_apply _ _ rightMeasurable]

private noncomputable def standardDensity (value : Carrier) : ENNReal :=
  ENNReal.finite (Gaussian.density zero one value)

private theorem standardDensity_measurable : ENNRealMeasurable borel standardDensity :=
  Gaussian.density_measurable_slice zero one

private theorem standardPair_density :
    standardPair =
      Geometry.planeVolume.withDensity
        (fun point => ENNReal.mul (standardDensity point.1) (standardDensity point.2)) := by
  have finite := (Normal.probability standardParameters).to_finite
  have law : Normal.kernel standardParameters = volume.withDensity standardDensity :=
    Gaussian.law_eq_withDensity zero one standardParameters.property
  have candidate :=
    Measure.prod_unique (Measure.SigmaFinite.ofFinite finite) (Measure.SigmaFinite.ofFinite finite)
      (candidate := Geometry.planeVolume.withDensity
        (fun point => ENNReal.mul (standardDensity point.1) (standardDensity point.2)))
      (fun _ _ leftMeasurable rightMeasurable => by
        rw [law]
        exact density_rectangle standardDensity_measurable leftMeasurable rightMeasurable)
  exact ((Measure.prod_certificate_irrelevant (Normal.kernel standardParameters)
      (Normal.kernel standardParameters) (Measure.SFinite.ofFinite finite)
      (Measure.SigmaFinite.ofFinite finite).toSFinite).trans
    candidate.symm)

private noncomputable def densityScale : ENNReal :=
  ENNReal.ofReal (inverse (Gaussian.normalizer one).toReal)

private theorem standardDensity_factor (value : Carrier) :
    standardDensity value =
      ENNReal.mul densityScale (Cone.gaussianRadialWeight (mul value value)) := by
  have formula := Gaussian.density_product zero one value
  simp only [sub_eq_add_neg, neg_zero, add_zero, mul_one] at formula
  exact formula

private theorem standardPair_scaled :
    standardPair = Measure.smul (ENNReal.mul densityScale densityScale) Cone.gaussianPlane := by
  rw [standardPair_density]
  apply Measure.ext
  intro region measurable
  rw [Measure.withDensity_apply _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Cone.gaussianPlane, Measure.withDensity_apply _ _ measurable]
  have density : (fun point : Carrier × Carrier =>
        ENNReal.mul (standardDensity point.1) (standardDensity point.2)) =
      (fun point =>
        ENNReal.mul (ENNReal.mul densityScale densityScale)
          (Cone.gaussianRadialWeight (Proposal.radius point))) := by
    funext point
    rw [standardDensity_factor, standardDensity_factor, ENNReal.mul_mul_mul_comm,
      ← Cone.gaussianRadialWeight_add]
    rfl
  rw [density,
    lintegral_smul _ _ (Cone.gaussianRadialWeight_measurable.comp Proposal.radius_measurable)]

/-- The normalized analytic planar density is exactly the independent standard Normal product. -/
@[trust_claim] theorem gaussianPlaneLaw_eq_standardPair : Cone.gaussianPlaneLaw = standardPair := by
  have mass := standardPair_probability.univ_eq_one
  rw [standardPair_scaled,
    Measure.smul_apply_measurable _ _ (Space.product borel borel).univ] at mass
  apply Measure.normalize_eq_of_smul_eq Cone.gaussianPlane Cone.gaussianPlane_normalizable
  rw [standardPair_scaled, Measure.smul_smul, ENNReal.mul_comm (Cone.gaussianPlane Set.univ), mass,
    Measure.one_smul]

/-- The actual ideal polar sampler produces two independent standard Normals. -/
@[trust_claim] theorem limitingLaw_eq_standardPair : limitingLaw = standardPair :=
  Joint.limitingLaw_eq_gaussianPlaneLaw.trans gaussianPlaneLaw_eq_standardPair

/-- At a positive budget every reading of the source, conditioned on success, has the independent standard Normal pair law. -/
@[trust_claim] theorem sample_lawStandardPair {count : Nat}
    (s : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) (sample (count + 1))) :
    Measure.normalize (Kernel.accepted s.kernel ()) (sample_lawNormalizable s) =
      standardPair.map Proposal.pointLift Proposal.pointLift_measurable :=
  (Joint.sample_lawGaussianPlane s).trans (congrArg
    (fun measure : Measure (Space.product borel borel) =>
      measure.map Proposal.pointLift Proposal.pointLift_measurable)
    gaussianPlaneLaw_eq_standardPair)

/-- The first output marginal is the existing standard Normal kernel. -/
@[trust_claim] theorem standardPair_first :
    standardPair.map Prod.fst (Space.first_measurable borel borel) =
      Normal.kernel standardParameters := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable]
  have preimage : Set.preimage (Prod.fst : Carrier × Carrier → Carrier) region =
      Set.product region Set.univ :=
    Set.ext (fun _ => ⟨fun member => ⟨member, True.intro⟩, fun member => member.1⟩)
  rw [preimage, standardPair, Measure.prod_apply_product _ _ _ measurable borel.univ,
    (Normal.probability standardParameters).univ_eq_one, ENNReal.mul_one]

end RePPL.Distributions.Normal.Polar.Standard
