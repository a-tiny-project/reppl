module

public import Probability.Analysis.Gaussian.LineFamily
public import RePPL.Distributions.Normal.Sensitivity
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! The prior site discharged, and the evidence's sensitivity to the prior mean.

A bounded measurable test weighted by the prior density is a family of
certified integrals in the prior mean, its secants are dominated by one
integrable bound, and the Leibniz rule exchanges the derivative with the
integral. That inhabits `PriorSiteObligations` for every such test at every
parameter in the domain, with the test times the prior density's mean slope as
the pointwise derivative.

The evidence is the Gaussian density of the observation at the prior mean and
the summed variance, so its slope in the prior mean is the evidence times the
observation's displacement from the prior mean over the summed variance. Taking
the likelihood as the test ties the two together: the site's expectation is the
evidence at every prior mean, by conjugacy, so the derivative the interchange
delivers is the evidence's closed-form slope. Taking a constant test gives a
site whose expectation never moves, so its score integrates to zero.

Along any direction in the four parameters the evidence moves with the
rate-weighted sum of its coordinate slopes, and the prior site's obligations
hold along the direction's prior-mean and prior-variance rates, from the
Gaussian line family. The latent times the likelihood is bounded, so its site
is discharged too, and the quotient of its expectation by the likelihood
site's is the posterior mean. The quotient rule on the two interchange
derivatives recovers the posterior mean's exact slope.
-/

namespace RePPL.Distributions.Normal.Evidence

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open Probability.Analysis
open RePPL.Distributions.Normal.Conjugate

noncomputable section

/-! ### The prior site -/

/-- The prior site's obligations for a bounded measurable test, discharged by
the Gaussian mean family and the Leibniz rule. -/
@[trust_claim] def priorSiteObligations (parameters : Conjugate.Parameters) {bound : Carrier}
    {test : Carrier → Carrier} (measurable : MeasurableMap borel borel test)
    (bounded : ∀ latent, le (Real.abs (test latent)) bound) :
    Sensitivity.PriorSiteObligations parameters test where
  family := Gaussian.meanFamily (priorVariance parameters) bound parameters.property.1 test
    measurable bounded
  integrand_eq := rfl
  pointwise := Gaussian.meanScore (priorMean parameters) (priorVariance parameters) test
  derivative := Classical.choose (Gaussian.meanFamily_differentiatesUnderIntegral
    parameters.property.1 measurable bounded (priorMean parameters))
  dominated := Gaussian.meanFamily_dominated parameters.property.1 measurable bounded
    (priorMean parameters)
  interchange := Classical.choose_spec (Gaussian.meanFamily_differentiatesUnderIntegral
    parameters.property.1 measurable bounded (priorMean parameters))

/-- The discharged pointwise derivative is the test times the prior density's
mean slope, the prior density times the latent's displacement over the prior
variance. -/
@[trust_claim] theorem priorSiteObligations_pointwise (parameters : Conjugate.Parameters)
    {bound : Carrier} {test : Carrier → Carrier} (measurable : MeasurableMap borel borel test)
    (bounded : ∀ latent, le (Real.abs (test latent)) bound) (latent : Carrier) :
    (priorSiteObligations parameters measurable bounded).pointwise latent =
      mul (test latent)
        (mul (Gaussian.density (priorMean parameters) (priorVariance parameters) latent).toReal
          (div (sub latent (priorMean parameters)) (priorVariance parameters))) :=
  rfl

/-- The Gaussian density has certified integral one against volume. -/
@[trust_claim] theorem density_hasRealIntegral (mean variance : Carrier)
    (positive : lt zero variance) :
    HasRealIntegral volume (fun latent => (Gaussian.density mean variance latent).toReal) one := by
  have constant : HasRealIntegral (Gaussian.law mean variance) (fun _ => one) one :=
    ⟨IntegralParts.const (Gaussian.law_isProbability mean variance) one,
      IntegralParts.const_value _ _⟩
  rw [Gaussian.law_eq_withDensity mean variance positive] at constant
  have moved := HasRealIntegral.of_withDensity (measure := volume)
    (density := fun latent => Gaussian.density mean variance latent)
    (Gaussian.density_measurable_slice mean variance) constant
  exact moved.congr (fun latent => by rw [mul_comm, mul_one])

/-! ### The evidence's sensitivity -/

/-- The evidence's slope in the prior mean. -/
@[trust_claim] def evidenceSlope (parameters : Conjugate.Parameters) : Carrier :=
  mul (evidence parameters).toReal
    (div (sub (observation parameters) (priorMean parameters))
      (add (priorVariance parameters) (likelihoodVariance parameters)))

/-- Moving the prior mean moves the evidence with the closed-form slope. -/
@[trust_claim] theorem evidence_sensitivity (parameters : Conjugate.Parameters) :
    Real.HasDerivative (fun mean => (evidence (Sensitivity.atPriorMean parameters mean)).toReal)
      (priorMean parameters) (evidenceSlope parameters) :=
  Gaussian.hasDerivative_density_mean (priorMean parameters)
    (add (priorVariance parameters) (likelihoodVariance parameters)) (observation parameters)
    (add_positive parameters.property.1 parameters.property.2)

/-- The same fact read as a directional derivative of the evidence over the
four-parameter space. -/
@[trust_claim] theorem evidence_directional (parameters : Conjugate.Parameters) :
    Real.HasDirectionalDerivative (fun point => (evidence point).toReal)
      (Sensitivity.priorMeanLine parameters) (evidenceSlope parameters) := by
  have inner : Real.HasDirectionalDerivative
      (fun mean => (evidence (Sensitivity.atPriorMean parameters mean)).toReal)
      (Real.line (priorMean parameters) one) (evidenceSlope parameters) :=
    Real.hasDirectionalDerivative_line.mpr (evidence_sensitivity parameters)
  rw [Sensitivity.priorMeanLine_eq]
  exact inner

/-- The evidence's slope is the only one. -/
@[trust_claim] theorem evidence_sensitivity_unique (parameters : Conjugate.Parameters)
    (claimed : Carrier)
    (differentiable : Real.HasDerivative
      (fun mean => (evidence (Sensitivity.atPriorMean parameters mean)).toReal)
      (priorMean parameters) claimed) : claimed = evidenceSlope parameters :=
  Real.HasDerivative.unique differentiable (evidence_sensitivity parameters)

/-! ### The likelihood as the test -/

/-- The likelihood of the observation, read as a test on the latent. -/
@[trust_claim] def likelihoodTest (parameters : Conjugate.Parameters) (latent : Carrier) :
    Carrier :=
  (likelihoodDensity parameters latent).toReal

@[trust_claim] theorem likelihoodTest_measurable (parameters : Conjugate.Parameters) :
    MeasurableMap borel borel (likelihoodTest parameters) := by
  have centered : MeasurableMap borel borel (fun latent => sub (observation parameters) latent) :=
    measurable_sub (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel)
  have formula : MeasurableMap borel borel (fun latent =>
    div
      (exp (neg (div
        (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
        (mul (selection.ofRat 2) (likelihoodVariance parameters)))))
      (Gaussian.normalizer (likelihoodVariance parameters)).toReal) :=
    measurable_div
      (MeasurableMap.comp exp_measurable
        (MeasurableMap.comp neg_measurable
          (measurable_div (measurable_mul centered centered) (MeasurableMap.constant _ borel _))))
      (MeasurableMap.constant _ borel _)
  have equal : likelihoodTest parameters =
      (fun latent =>
        div
          (exp (neg (div
            (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
            (mul (selection.ofRat 2) (likelihoodVariance parameters)))))
          (Gaussian.normalizer (likelihoodVariance parameters)).toReal) := funext fun latent =>
    Gaussian.density_toReal latent (likelihoodVariance parameters) (observation parameters)
  rw [equal]
  intro set measurableSet
  exact formula measurableSet

@[trust_claim] theorem likelihoodTest_bounded (parameters : Conjugate.Parameters)
    (latent : Carrier) :
    le (Real.abs (likelihoodTest parameters latent))
      (inverse (Gaussian.normalizer (likelihoodVariance parameters)).toReal) := by
  have bound := Gaussian.density_bound (likelihoodVariance parameters) parameters.property.2 latent
    (observation parameters)
  change le (likelihoodTest parameters latent) (NNReal.toReal (NNReal.ofReal _)) at bound
  have normalizerNonnegative : le zero
      (Gaussian.normalizer (likelihoodVariance parameters)).toReal :=
    (Gaussian.normalizer (likelihoodVariance parameters)).property
  have testNonnegative : le zero (likelihoodTest parameters latent) :=
    (likelihoodDensity parameters latent).property
  rw [NNReal.toReal_ofReal (inverse_nonnegative normalizerNonnegative)] at bound
  rw [Real.abs_of_nonnegative testNonnegative]
  exact bound

/-- The prior site with the likelihood as its test. -/
@[trust_claim] def likelihoodSite (parameters : Conjugate.Parameters) :
    Sensitivity.PriorSiteObligations parameters (likelihoodTest parameters) :=
  priorSiteObligations parameters (likelihoodTest_measurable parameters)
    (likelihoodTest_bounded parameters)

/-- The likelihood site's expectation is the evidence at every prior mean: the
prior times the likelihood is the evidence times the posterior density, whose
integral is one. -/
@[trust_claim] theorem likelihoodSite_value (parameters : Conjugate.Parameters) (mean : Carrier) :
    (likelihoodSite parameters).family.value mean =
      (evidence (Sensitivity.atPriorMean parameters mean)).toReal := by
  have posterior := density_hasRealIntegral
    (Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
      (likelihoodVariance parameters))
    (Gaussian.posteriorVariance (priorVariance parameters) (likelihoodVariance parameters))
    (Gaussian.posteriorVariance_positive parameters.property.1 parameters.property.2)
  have scaled := posterior.smul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
  rw [mul_one] at scaled
  have evidenceIntegral : HasRealIntegral volume
      (fun latent =>
        mul (likelihoodTest parameters latent)
          (Gaussian.density mean (priorVariance parameters) latent).toReal)
      (evidence (Sensitivity.atPriorMean parameters mean)).toReal := scaled.congr (fun latent => by
    have conjugate := congrArg NNReal.toReal
      (Gaussian.density_conjugate parameters.property.1 parameters.property.2
        (observation parameters) mean latent)
    rw [NNReal.toReal_mul, NNReal.toReal_mul] at conjugate
    rw [mul_comm (likelihoodTest parameters latent)]
    exact conjugate.symm)
  exact HasRealIntegral.unique ((likelihoodSite parameters).family.certified mean) evidenceIntegral

/-- The derivative the interchange delivers at the likelihood site is the
evidence's closed-form slope. -/
@[trust_claim] theorem likelihoodSite_derivative (parameters : Conjugate.Parameters) :
    (likelihoodSite parameters).derivative = evidenceSlope parameters := by
  have site := (likelihoodSite parameters).site_derivative
  have valueEqual : (likelihoodSite parameters).family.value =
      fun mean => (evidence (Sensitivity.atPriorMean parameters mean)).toReal :=
    funext (likelihoodSite_value parameters)
  rw [valueEqual] at site
  exact evidence_sensitivity_unique parameters _ site

/-! ### A constant test -/

theorem one_bounded (latent : Carrier) : le (Real.abs ((fun _ : Carrier => one) latent)) one := by
  rw [Real.abs_of_nonnegative (le_of_lt one_positive)]
  exact le_refl one

/-- The prior site with the constant test one. -/
@[trust_claim] def constantSite (parameters : Conjugate.Parameters) :
    Sensitivity.PriorSiteObligations parameters (fun _ => one) :=
  priorSiteObligations parameters (MeasurableMap.constant borel borel one) one_bounded

/-- A constant test's site does not move with the prior mean, so the prior
density's score integrates to zero against it. -/
@[trust_claim] theorem constantSite_score_integral (parameters : Conjugate.Parameters) :
    HasRealIntegral volume (constantSite parameters).pointwise zero := by
  have valueEqual : (constantSite parameters).family.value = fun _ => one := by
    funext mean
    have total :=
      (density_hasRealIntegral mean (priorVariance parameters) parameters.property.1).congr
        (fun latent => by
          show _ = mul one (Gaussian.density mean (priorVariance parameters) latent).toReal
          rw [mul_comm, mul_one])
    exact HasRealIntegral.unique ((constantSite parameters).family.certified mean) total
  have site := (constantSite parameters).site_derivative
  rw [valueEqual] at site
  have vanishes :=
    Real.HasDerivative.unique site (Real.hasDerivative_const one (priorMean parameters))
  have integral := (constantSite parameters).derivative_is_integral
  rwa [vanishes] at integral

/-! ### The evidence along every direction -/

/-- The evidence formula on raw tuples: the Gaussian density of the observation
at the prior mean and the summed variance. It is totalized, so it reads every
point of a parameter line, and it agrees with the evidence on the domain. -/
@[trust_claim] def evidenceFormula (tuple : Sensitivity.Tuple) : Carrier :=
  (Gaussian.density tuple.1.2 (add tuple.2.1 tuple.2.2) tuple.1.1).toReal

/-- On the domain the evidence is the formula at the parameter tuple. -/
@[trust_claim] theorem evidence_eq_evidenceFormula (parameters : Conjugate.Parameters) :
    (evidence parameters).toReal = evidenceFormula parameters.val :=
  rfl

/-- The evidence's slope in the observation, the negation of its slope in the
prior mean. -/
@[trust_claim] def observationSlope (parameters : Conjugate.Parameters) : Carrier :=
  neg (evidenceSlope parameters)

/-- The evidence's slope in either variance: the evidence times the squared
displacement less the summed variance, over twice the summed variance squared. -/
@[trust_claim] def varianceSlope (parameters : Conjugate.Parameters) : Carrier :=
  mul (evidence parameters).toReal
    (div
      (sub
        (mul (sub (observation parameters) (priorMean parameters))
          (sub (observation parameters) (priorMean parameters)))
        (add (priorVariance parameters) (likelihoodVariance parameters)))
      (mul (selection.ofRat 2)
        (mul (add (priorVariance parameters) (likelihoodVariance parameters))
          (add (priorVariance parameters) (likelihoodVariance parameters)))))

/-- Moving the observation moves the evidence with the observation slope. -/
@[trust_claim] theorem evidence_observation (parameters : Conjugate.Parameters) :
    Real.HasDerivative
      (fun value =>
        evidenceFormula ((value, priorMean parameters),
          (priorVariance parameters, likelihoodVariance parameters)))
      (observation parameters) (observationSlope parameters) :=
  Gaussian.hasDerivative_density_value (priorMean parameters)
    (add (priorVariance parameters) (likelihoodVariance parameters)) (observation parameters)
    (add_positive parameters.property.1 parameters.property.2)

/-- Moving the prior mean moves the evidence with the prior-mean slope. -/
@[trust_claim] theorem evidence_priorMean (parameters : Conjugate.Parameters) :
    Real.HasDerivative
      (fun mean =>
        evidenceFormula ((observation parameters, mean),
          (priorVariance parameters, likelihoodVariance parameters)))
      (priorMean parameters) (evidenceSlope parameters) :=
  evidence_sensitivity parameters

/-- Moving the prior variance moves the evidence with the variance slope. -/
@[trust_claim] theorem evidence_priorVariance (parameters : Conjugate.Parameters) :
    Real.HasDerivative
      (fun spread =>
        evidenceFormula
          ((observation parameters, priorMean parameters), (spread, likelihoodVariance parameters)))
      (priorVariance parameters) (varianceSlope parameters) := by
  have inner : Real.HasDerivative (fun spread => add spread (likelihoodVariance parameters))
      (priorVariance parameters) one := by
    have sum := Real.hasDerivative_add (Real.hasDerivative_identity (priorVariance parameters))
      (Real.hasDerivative_const (likelihoodVariance parameters) (priorVariance parameters))
    rwa [add_zero] at sum
  have composed := Real.hasDerivative_comp
    (outer := fun spread =>
      (Gaussian.density (priorMean parameters) spread (observation parameters)).toReal)
    (inner := fun spread => add spread (likelihoodVariance parameters))
    (Gaussian.hasDerivative_density_variance (priorMean parameters)
      (add (priorVariance parameters) (likelihoodVariance parameters)) (observation parameters)
      (add_positive parameters.property.1 parameters.property.2))
    inner
  rw [mul_one] at composed
  exact composed

/-- Moving the likelihood variance moves the evidence with the same variance
slope, because the evidence sees only the summed variance. -/
@[trust_claim] theorem evidence_likelihoodVariance (parameters : Conjugate.Parameters) :
    Real.HasDerivative
      (fun spread =>
        evidenceFormula
          ((observation parameters, priorMean parameters), (priorVariance parameters, spread)))
      (likelihoodVariance parameters) (varianceSlope parameters) := by
  have inner : Real.HasDerivative (fun spread => add (priorVariance parameters) spread)
      (likelihoodVariance parameters) one := by
    have sum := Real.hasDerivative_add
      (Real.hasDerivative_const (priorVariance parameters) (likelihoodVariance parameters))
      (Real.hasDerivative_identity (likelihoodVariance parameters))
    rwa [add_comm zero one, add_zero] at sum
  have composed := Real.hasDerivative_comp
    (outer := fun spread =>
      (Gaussian.density (priorMean parameters) spread (observation parameters)).toReal)
    (inner := fun spread => add (priorVariance parameters) spread)
    (Gaussian.hasDerivative_density_variance (priorMean parameters)
      (add (priorVariance parameters) (likelihoodVariance parameters)) (observation parameters)
      (add_positive parameters.property.1 parameters.property.2))
    inner
  rw [mul_one] at composed
  exact composed

/-- The evidence's slope along a direction: each rate times the evidence's
slope in its coordinate, the two variances sharing one slope. -/
@[trust_claim] def evidenceDirectionalSlope (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) : Carrier :=
  add
    (add (mul direction.1.1 (observationSlope parameters))
      (mul direction.1.2 (evidenceSlope parameters)))
    (mul (add direction.2.1 direction.2.2) (varianceSlope parameters))

/-- The density's slope along a curve, split into its coordinate slopes. -/
private theorem slope_split (density centered spread valueRate meanRate spreadRate : Carrier)
    (nonzero : spread ≠ zero) :
    mul density (Gaussian.logDensitySlope centered spread (sub valueRate meanRate) spreadRate) =
      add
        (add (mul valueRate (neg (mul density (div centered spread))))
          (mul meanRate (mul density (div centered spread))))
        (mul spreadRate
          (mul density
            (div (sub (mul centered centered) spread)
              (mul (selection.ofRat 2) (mul spread spread))))) := by
  have lifted : div spreadRate (mul (selection.ofRat 2) spread) =
      div (mul spreadRate spread) (mul (selection.ofRat 2) (mul spread spread)) := by
    simp only [div_eq_mul_inverse]
    simp only [inverse_mul_total]
    calc
      _ = mul (mul spreadRate (mul (inverse (selection.ofRat 2)) (inverse spread)))
          (mul spread (inverse spread)) := by rw [mul_inverse_cancel nonzero, mul_one]
      _ = _ := by ac_rfl
  unfold Gaussian.logDensitySlope
  rw [lifted]
  simp only [div_eq_mul_inverse, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, neg_add,
    neg_neg]
  ac_rfl

/-- Moving every parameter along a direction moves the evidence formula with
the directional slope. -/
@[trust_claim] theorem evidenceFormula_directional (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) :
    Real.HasDirectionalDerivative evidenceFormula (Sensitivity.parameterLine parameters direction)
      (evidenceDirectionalSlope parameters direction) := by
  have positive := add_positive parameters.property.1 parameters.property.2
  have curve :=
    Gaussian.hasDerivative_density_curve
      (Gaussian.hasDerivative_line (priorMean parameters) direction.1.2 zero)
      (Real.hasDerivative_add
        (Gaussian.hasDerivative_line (priorVariance parameters) direction.2.1 zero)
        (Gaussian.hasDerivative_line (likelihoodVariance parameters) direction.2.2 zero))
      (Gaussian.hasDerivative_line (observation parameters) direction.1.1 zero) (by
        show lt zero
          (add (Real.line (priorVariance parameters) direction.2.1 zero)
            (Real.line (likelihoodVariance parameters) direction.2.2 zero))
        rw [Real.line_at_zero, Real.line_at_zero]
        exact positive)
  rw [Real.line_at_zero, Real.line_at_zero, Real.line_at_zero, Real.line_at_zero,
    slope_split _ _ _ _ _ _ (nonzero_of_positive positive)] at curve
  exact curve

/-- The directional slope is the only one. -/
@[trust_claim] theorem evidenceFormula_directional_unique (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) (claimed : Carrier)
    (differentiable : Real.HasDirectionalDerivative evidenceFormula
      (Sensitivity.parameterLine parameters direction) claimed) :
    claimed = evidenceDirectionalSlope parameters direction :=
  Real.HasDerivative.unique differentiable (evidenceFormula_directional parameters direction)

/-! ### The prior site along every direction -/

/-- The prior site's obligations along a direction for a bounded measurable
test, discharged by the Gaussian line family and the Leibniz rule. -/
@[trust_claim] def priorSiteDirectionObligations (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) {bound : Carrier} {test : Carrier → Carrier}
    (measurable : MeasurableMap borel borel test)
    (bounded : ∀ latent, le (Real.abs (test latent)) bound) :
    Sensitivity.PriorSiteDirectionObligations parameters direction test where
  family := Gaussian.lineFamily (priorMean parameters) (priorVariance parameters) direction.1.2
    direction.2.1 bound test measurable bounded
  integrand_eq := rfl
  pointwise := Gaussian.lineScore (priorMean parameters) (priorVariance parameters) direction.1.2
    direction.2.1 test
  derivative := Classical.choose (Gaussian.lineFamily_differentiatesUnderIntegral
    (mean := priorMean parameters) (meanRate := direction.1.2) (varianceRate := direction.2.1)
    parameters.property.1 measurable bounded)
  dominated := Gaussian.lineFamily_dominated parameters.property.1 measurable bounded
  interchange := Classical.choose_spec (Gaussian.lineFamily_differentiatesUnderIntegral
    (mean := priorMean parameters) (meanRate := direction.1.2) (varianceRate := direction.2.1)
    parameters.property.1 measurable bounded)

/-- The discharged pointwise derivative is the test times the prior density
times its log slope along the direction: the prior mean moves at the
direction's prior-mean rate and the prior variance at its prior-variance
rate. -/
@[trust_claim] theorem priorSiteDirectionObligations_pointwise (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) {bound : Carrier} {test : Carrier → Carrier}
    (measurable : MeasurableMap borel borel test)
    (bounded : ∀ latent, le (Real.abs (test latent)) bound) (latent : Carrier) :
    (priorSiteDirectionObligations parameters direction measurable bounded).pointwise latent =
      mul (test latent)
        (mul (Gaussian.density (priorMean parameters) (priorVariance parameters) latent).toReal
          (Gaussian.logDensitySlope (sub latent (priorMean parameters)) (priorVariance parameters)
            (neg direction.1.2) direction.2.1)) :=
  rfl

/-- The prior site along a direction with the likelihood as its test. -/
@[trust_claim] def likelihoodSiteDirection (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) :
    Sensitivity.PriorSiteDirectionObligations parameters direction (likelihoodTest parameters) :=
  priorSiteDirectionObligations parameters direction (likelihoodTest_measurable parameters)
    (likelihoodTest_bounded parameters)

/-- Wherever the moved prior variance is positive, the likelihood site's
expectation is the evidence formula at the moved prior mean and prior variance,
by conjugacy there. -/
@[trust_claim] theorem likelihoodSiteDirection_value (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) (step : Carrier)
    (positive : lt zero (Real.line (priorVariance parameters) direction.2.1 step)) :
    (likelihoodSiteDirection parameters direction).family.value step =
      evidenceFormula
        ((observation parameters, Real.line (priorMean parameters) direction.1.2 step),
          (Real.line (priorVariance parameters) direction.2.1 step,
            likelihoodVariance parameters)) := by
  have posterior := density_hasRealIntegral
    (Gaussian.posteriorMean (observation parameters)
      (Real.line (priorMean parameters) direction.1.2 step)
      (Real.line (priorVariance parameters) direction.2.1 step) (likelihoodVariance parameters))
    (Gaussian.posteriorVariance (Real.line (priorVariance parameters) direction.2.1 step)
      (likelihoodVariance parameters))
    (Gaussian.posteriorVariance_positive positive parameters.property.2)
  have scaled := posterior.smul (evidenceFormula
    ((observation parameters, Real.line (priorMean parameters) direction.1.2 step),
      (Real.line (priorVariance parameters) direction.2.1 step, likelihoodVariance parameters)))
  rw [mul_one] at scaled
  have evidenceIntegral : HasRealIntegral volume
      (fun latent =>
        mul (likelihoodTest parameters latent)
          (Gaussian.density (Real.line (priorMean parameters) direction.1.2 step)
            (Real.line (priorVariance parameters) direction.2.1 step) latent).toReal)
      (evidenceFormula
        ((observation parameters, Real.line (priorMean parameters) direction.1.2 step),
          (Real.line (priorVariance parameters) direction.2.1 step,
            likelihoodVariance parameters))) := scaled.congr (fun latent => by
    have conjugate := congrArg NNReal.toReal
      (Gaussian.density_conjugate positive parameters.property.2 (observation parameters)
        (Real.line (priorMean parameters) direction.1.2 step) latent)
    rw [NNReal.toReal_mul, NNReal.toReal_mul] at conjugate
    rw [mul_comm (likelihoodTest parameters latent)]
    exact conjugate.symm)
  exact HasRealIntegral.unique
    ((likelihoodSiteDirection parameters direction).family.certified step) evidenceIntegral

/-- The derivative the interchange delivers at the likelihood site along a
direction is the evidence's directional slope along the direction's prior-mean
and prior-variance rates, the observation and the likelihood variance held. -/
@[trust_claim] theorem likelihoodSiteDirection_derivative (parameters : Conjugate.Parameters)
    (direction : Sensitivity.Direction) :
    (likelihoodSiteDirection parameters direction).derivative =
      evidenceDirectionalSlope parameters ((zero, direction.1.2), (direction.2.1, zero)) := by
  obtain ⟨radiusPositive, window⟩ :=
    Gaussian.lineRadius_window parameters.property.1 direction.1.2 direction.2.1
  have lowerPositive : lt zero (div (priorVariance parameters) (selection.ofRat 2)) :=
    mul_positive parameters.property.1 (inverse_of_positive_positive ofRat_two_positive)
  have positive := add_positive parameters.property.1 parameters.property.2
  have curve :=
    Gaussian.hasDerivative_density_curve
      (Gaussian.hasDerivative_line (priorMean parameters) direction.1.2 zero)
      (Real.hasDerivative_add
        (Gaussian.hasDerivative_line (priorVariance parameters) direction.2.1 zero)
        (Real.hasDerivative_const (likelihoodVariance parameters) zero))
      (Real.hasDerivative_const (observation parameters) zero) (by
        show lt zero
          (add (Real.line (priorVariance parameters) direction.2.1 zero)
            (likelihoodVariance parameters))
        rw [Real.line_at_zero]
        exact positive)
  rw [Real.line_at_zero, Real.line_at_zero,
    slope_split _ _ _ _ _ _ (nonzero_of_positive positive)] at curve
  have agree : Real.HasDerivative (likelihoodSiteDirection parameters direction).family.value zero
      (evidenceDirectionalSlope parameters ((zero, direction.1.2), (direction.2.1, zero))) :=
    Real.HasDerivative.congr_near_zero
      ⟨_, radiusPositive,
        fun step near =>
          (likelihoodSiteDirection_value parameters direction step
            (lt_of_lt_of_le lowerPositive (window step near).1)).symm⟩
      curve
  exact Real.HasDerivative.unique (likelihoodSiteDirection parameters direction).site_derivative
    agree

/-! ### The posterior mean as a quotient of two sites -/

/-- A value is below one plus its square. -/
private theorem abs_le_one_add_square (value : Carrier) :
    le (Real.abs value) (add one (mul value value)) := by
  have square : mul (Real.abs value) (Real.abs value) = mul value value := by
    rw [← Real.abs_mul, Real.abs_of_nonnegative (mul_self_nonnegative value)]
  rcases le_total (Real.abs value) one with small | large
  · have grown := add_le_add small (mul_self_nonnegative value)
    rwa [add_zero] at grown
  · have grown := mul_le_mul_nonnegative_left large (Real.abs_nonnegative value)
    rw [mul_one, square] at grown
    have shifted := add_le_add (le_of_lt one_positive) grown
    rw [add_comm zero] at shifted
    rw [add_zero] at shifted
    exact le_trans shifted (le_refl _)

/-- A displacement times the Gaussian kernel of scale `scale` is at most one
plus the scale: the kernel's reciprocal grows at least like one plus the
squared displacement over the scale. -/
private theorem abs_kernel_le {scale : Carrier} (positive : lt zero scale) (value : Carrier) :
    le (mul (Real.abs value) (exp (neg (div (mul value value) scale)))) (add one scale) := by
  have scaled : le zero (div (mul value value) scale) := by
    rw [div_eq_mul_inverse]
    exact mul_nonnegative (mul_self_nonnegative value)
      (le_of_lt (inverse_of_positive_positive positive))
  have product : mul (add one scale) (add one (div (mul value value) scale)) =
      add (add one (mul value value)) (add scale (div (mul value value) scale)) := by
    have cancel : mul scale (div (mul value value) scale) = mul value value := by
      rw [div_eq_mul_inverse, mul_comm (mul value value), ← mul_assoc,
        mul_inverse_cancel (nonzero_of_positive positive), one_mul]
    rw [add_mul, one_mul, mul_add, mul_one, cancel]
    ac_rfl
  have linear : le (Real.abs value)
      (mul (add one scale) (add one (div (mul value value) scale))) := by
    rw [product]
    have grown :=
      add_le_add (abs_le_one_add_square value) (add_nonnegative (le_of_lt positive) scaled)
    rwa [add_zero] at grown
  have tangent := Gaussian.exp_tangent (div (mul value value) scale)
  have scalePlusOne : le zero (add one scale) :=
    add_nonnegative (le_of_lt one_positive) (le_of_lt positive)
  have kernelNonnegative : le zero (exp (neg (div (mul value value) scale))) :=
    le_of_lt (exp_positive _)
  refine le_trans
    (mul_le_mul_nonnegative_right
      (le_trans linear (mul_le_mul_nonnegative_left tangent scalePlusOne)) kernelNonnegative)
    (le_of_equal ?_)
  rw [mul_assoc, ← exp_add, add_neg, exp_zero, mul_one]

/-- The latent times the likelihood, the test whose prior-site expectation is
the evidence times the posterior mean. -/
@[trust_claim] def meanLikelihoodTest (parameters : Conjugate.Parameters) (latent : Carrier) :
    Carrier :=
  mul latent (likelihoodTest parameters latent)

@[trust_claim] theorem meanLikelihoodTest_measurable (parameters : Conjugate.Parameters) :
    MeasurableMap borel borel (meanLikelihoodTest parameters) :=
  measurable_mul (MeasurableMap.identity borel) (likelihoodTest_measurable parameters)

/-- The bound on the latent times the likelihood: the likelihood kernel keeps
the latent's growth finite. -/
@[trust_claim] def meanLikelihoodBound (parameters : Conjugate.Parameters) : Carrier :=
  div
    (add (add one (mul (selection.ofRat 2) (likelihoodVariance parameters)))
      (Real.abs (observation parameters)))
    (Gaussian.normalizer (likelihoodVariance parameters)).toReal

@[trust_claim] theorem meanLikelihoodTest_bounded (parameters : Conjugate.Parameters)
    (latent : Carrier) :
    le (Real.abs (meanLikelihoodTest parameters latent)) (meanLikelihoodBound parameters) := by
  have scalePositive : lt zero (mul (selection.ofRat 2) (likelihoodVariance parameters)) :=
    mul_positive ofRat_two_positive parameters.property.2
  have normalizerNonnegative : le zero
      (Gaussian.normalizer (likelihoodVariance parameters)).toReal :=
    (Gaussian.normalizer (likelihoodVariance parameters)).property
  have kernelNonnegative : le zero
      (exp (neg (div
        (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
        (mul (selection.ofRat 2) (likelihoodVariance parameters))))) := le_of_lt (exp_positive _)
  have kernelBelowOne : le
      (exp (neg (div
        (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
        (mul (selection.ofRat 2) (likelihoodVariance parameters)))))
      one := by
    have exponent : le
        (neg (div (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
          (mul (selection.ofRat 2) (likelihoodVariance parameters))))
        zero := by
      have quotient : le zero
          (div (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
            (mul (selection.ofRat 2) (likelihoodVariance parameters))) := by
        rw [div_eq_mul_inverse]
        exact mul_nonnegative (mul_self_nonnegative _)
          (le_of_lt (inverse_of_positive_positive scalePositive))
      have flipped := neg_le_neg_iff.mpr quotient
      rwa [neg_zero] at flipped
    have monotone := exp_monotone exponent
    rwa [exp_zero] at monotone
  have split : le (Real.abs latent)
      (add (Real.abs (sub (observation parameters) latent))
        (Real.abs (observation parameters))) := by
    have rebuilt : latent =
        add (neg (sub (observation parameters) latent)) (observation parameters) := by
      rw [neg_sub, sub_add_cancel]
    conv => lhs; rw [rebuilt]
    refine le_trans (Real.abs_add_le _ _) ?_
    rw [Real.abs_neg]
    exact le_refl _
  have numerator : le
      (mul (Real.abs latent)
        (exp (neg (div
          (mul (sub (observation parameters) latent) (sub (observation parameters) latent))
          (mul (selection.ofRat 2) (likelihoodVariance parameters))))))
      (add (add one (mul (selection.ofRat 2) (likelihoodVariance parameters)))
        (Real.abs (observation parameters))) := by
    refine le_trans (mul_le_mul_nonnegative_right split kernelNonnegative) ?_
    rw [add_mul]
    refine add_le_add (abs_kernel_le scalePositive _) ?_
    have scaled :=
      mul_le_mul_nonnegative_left kernelBelowOne (Real.abs_nonnegative (observation parameters))
    rwa [mul_one] at scaled
  unfold meanLikelihoodTest likelihoodTest likelihoodDensity meanLikelihoodBound
  rw [Gaussian.density_toReal, div_eq_mul_inverse (exp _), div_eq_mul_inverse (add _ _),
    ← mul_assoc latent, Real.abs_mul (mul latent _), Real.abs_mul latent,
    Real.abs_of_nonnegative kernelNonnegative,
    Real.abs_of_nonnegative (inverse_nonnegative normalizerNonnegative)]
  exact mul_le_mul_nonnegative_right numerator (inverse_nonnegative normalizerNonnegative)

/-- The prior site with the latent times the likelihood as its test. -/
@[trust_claim] def meanSite (parameters : Conjugate.Parameters) :
    Sensitivity.PriorSiteObligations parameters (meanLikelihoodTest parameters) :=
  priorSiteObligations parameters (meanLikelihoodTest_measurable parameters)
    (meanLikelihoodTest_bounded parameters)

/-- The Gaussian density's first moment against volume is its mean. -/
@[trust_claim] theorem density_mean_hasRealIntegral (mean variance : Carrier)
    (positive : lt zero variance) :
    HasRealIntegral volume (fun latent => mul latent (Gaussian.density mean variance latent).toReal)
      mean := by
  have expectation := Gaussian.mean_expectation mean variance positive
  rw [Gaussian.law_eq_withDensity mean variance positive] at expectation
  exact HasRealIntegral.of_withDensity (measure := volume)
    (density := fun latent => Gaussian.density mean variance latent)
    (Gaussian.density_measurable_slice mean variance) expectation

/-- The posterior mean at a moved prior mean is the conjugate formula there. -/
@[trust_claim] theorem posteriorMeanValue_atPriorMean (parameters : Conjugate.Parameters)
    (mean : Carrier) :
    posteriorMeanValue (Sensitivity.atPriorMean parameters mean) =
      Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
        (likelihoodVariance parameters) := by
  rw [posteriorMeanValue_eq, Sensitivity.atPriorMean_observation, Sensitivity.atPriorMean_priorMean,
    Sensitivity.atPriorMean_priorVariance, Sensitivity.atPriorMean_likelihoodVariance]
  simp only [Gaussian.posteriorMean]

/-- The mean site's expectation is the evidence times the posterior mean at
every prior mean: the prior times the likelihood is the evidence times the
posterior density, whose first moment is the posterior mean. -/
@[trust_claim] theorem meanSite_value (parameters : Conjugate.Parameters) (mean : Carrier) :
    (meanSite parameters).family.value mean =
      mul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
        (posteriorMeanValue (Sensitivity.atPriorMean parameters mean)) := by
  rw [posteriorMeanValue_atPriorMean]
  have posterior := density_mean_hasRealIntegral
    (Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
      (likelihoodVariance parameters))
    (Gaussian.posteriorVariance (priorVariance parameters) (likelihoodVariance parameters))
    (Gaussian.posteriorVariance_positive parameters.property.1 parameters.property.2)
  have scaled := posterior.smul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
  have momentIntegral : HasRealIntegral volume
      (fun latent =>
        mul (meanLikelihoodTest parameters latent)
          (Gaussian.density mean (priorVariance parameters) latent).toReal)
      (mul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
        (Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
          (likelihoodVariance parameters))) := scaled.congr (fun latent => by
    have conjugate := congrArg NNReal.toReal
      (Gaussian.density_conjugate parameters.property.1 parameters.property.2
        (observation parameters) mean latent)
    rw [NNReal.toReal_mul, NNReal.toReal_mul] at conjugate
    have product : mul (Gaussian.density mean (priorVariance parameters) latent).toReal
          (likelihoodTest parameters latent) =
        mul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
          (Gaussian.density
            (Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
              (likelihoodVariance parameters))
            (Gaussian.posteriorVariance (priorVariance parameters) (likelihoodVariance parameters))
            latent).toReal := conjugate
    show _ = mul (mul latent (likelihoodTest parameters latent))
        (Gaussian.density mean (priorVariance parameters) latent).toReal
    rw [mul_assoc, mul_comm (likelihoodTest parameters latent), product]
    ac_rfl)
  exact HasRealIntegral.unique ((meanSite parameters).family.certified mean) momentIntegral

/-- The derivative the interchange delivers at the mean site, in closed form:
the product rule on the evidence times the posterior mean. -/
@[trust_claim] theorem meanSite_derivative (parameters : Conjugate.Parameters) :
    (meanSite parameters).derivative =
      add (mul (evidenceSlope parameters) (posteriorMeanValue parameters))
        (mul (evidence parameters).toReal
          (div (likelihoodVariance parameters)
            (add (priorVariance parameters) (likelihoodVariance parameters)))) := by
  have site := (meanSite parameters).site_derivative
  have valueEqual : (meanSite parameters).family.value =
      fun mean =>
        mul (evidence (Sensitivity.atPriorMean parameters mean)).toReal
          (posteriorMeanValue (Sensitivity.atPriorMean parameters mean)) :=
    funext (meanSite_value parameters)
  rw [valueEqual] at site
  exact Real.HasDerivative.unique site
    (Real.hasDerivative_mul (evidence_sensitivity parameters)
      (Sensitivity.sensitivity_exact parameters))

/-- The quotient of the mean site's expectation by the likelihood site's is the
posterior mean at every prior mean. -/
@[trust_claim] theorem site_quotient_eq (parameters : Conjugate.Parameters) :
    (fun mean =>
        div ((meanSite parameters).family.value mean)
          ((likelihoodSite parameters).family.value mean)) =
      fun mean => posteriorMeanValue (Sensitivity.atPriorMean parameters mean) := by
  funext mean
  rw [meanSite_value, likelihoodSite_value, div_eq_mul_inverse, mul_comm, ← mul_assoc,
    mul_comm (inverse _),
    mul_inverse_cancel
      (nonzero_of_positive (evidence_positive (Sensitivity.atPriorMean parameters mean))),
    one_mul]

/-- The quotient rule on the two prior sites' interchange derivatives recovers
the posterior mean's exact slope in the prior mean, the likelihood variance
over the summed variance. -/
@[trust_claim] theorem posterior_mean_slope_of_sites (parameters : Conjugate.Parameters) :
    div
        (sub
          (mul (meanSite parameters).derivative
            ((likelihoodSite parameters).family.value (priorMean parameters)))
          (mul ((meanSite parameters).family.value (priorMean parameters))
            (likelihoodSite parameters).derivative))
        (mul ((likelihoodSite parameters).family.value (priorMean parameters))
          ((likelihoodSite parameters).family.value (priorMean parameters))) =
      div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters)) := by
  have evidenceNonzero : (likelihoodSite parameters).family.value (priorMean parameters) ≠
      zero := by
    rw [likelihoodSite_value]
    exact nonzero_of_positive
      (evidence_positive (Sensitivity.atPriorMean parameters (priorMean parameters)))
  have quotient := Real.hasDerivative_div (meanSite parameters).site_derivative
    (likelihoodSite parameters).site_derivative evidenceNonzero
  rw [site_quotient_eq] at quotient
  exact Sensitivity.sensitivity_unique parameters _ quotient

end

end RePPL.Distributions.Normal.Evidence
