module

public import Probability.Analysis.Real.Interchange
public import Probability.Analysis.Real.Example
public import RePPL.Distributions.Normal.Conjugate
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! The conjugate model's exact sensitivity to its prior mean.

Moving one of the four runtime parameters and holding the other three fixed is
a line in the parameter space, so the sensitivity is a directional derivative
there and an ordinary derivative in the moved coordinate. The posterior mean is
affine in the prior mean, so its slope is exact and closed form and needs no
estimator to check it against.

The prior site's interchange obligations are named here. They are what an
ADEV score rule at a Gaussian `sample` node consumes, and
`RePPL.Distributions.Normal.Evidence` discharges them for every bounded
measurable test.

A direction gives one rate to each of the four parameters. Its line runs through
raw tuples, since a moving variance leaves the positive-variance domain at large
steps, and the prior site's obligations along a direction have the same shape
as those in the prior mean, with the step as the parameter.
-/

namespace RePPL.Distributions.Normal.Sensitivity

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open RePPL.Distributions.Normal.Conjugate

/-! ### Moving the prior mean -/

/-- The parameter point with the prior mean replaced, the other three held. -/
@[trust_claim] noncomputable def atPriorMean (parameters : Conjugate.Parameters) (mean : Carrier) :
    Conjugate.Parameters :=
  ⟨((observation parameters, mean), (priorVariance parameters, likelihoodVariance parameters)),
    parameters.property⟩

/-- Replacing the prior mean changes only the prior mean. -/
@[trust_claim] theorem atPriorMean_priorMean (parameters : Conjugate.Parameters) (mean : Carrier) :
    priorMean (atPriorMean parameters mean) = mean :=
  rfl

theorem atPriorMean_observation (parameters : Conjugate.Parameters) (mean : Carrier) :
    observation (atPriorMean parameters mean) = observation parameters :=
  rfl

theorem atPriorMean_priorVariance (parameters : Conjugate.Parameters) (mean : Carrier) :
    priorVariance (atPriorMean parameters mean) = priorVariance parameters :=
  rfl

theorem atPriorMean_likelihoodVariance (parameters : Conjugate.Parameters) (mean : Carrier) :
    likelihoodVariance (atPriorMean parameters mean) = likelihoodVariance parameters :=
  rfl

/-- The line through the parameter point that moves only the prior mean. It is
built from the three real-carrier line constructors, so it is the four-parameter
product-of-products-under-a-subtype space that is being differentiated, not a
single real coordinate standing in for it. -/
@[trust_claim] noncomputable def priorMeanLine (parameters : Conjugate.Parameters) :
    Carrier → Conjugate.Parameters :=
  Real.lineSubtype
    (Real.lineProduct
      (Real.lineProduct (Real.lineConst (observation parameters))
        (Real.line (priorMean parameters) one))
      (Real.lineConst (priorVariance parameters, likelihoodVariance parameters)))
    (fun _ => parameters.property)

/-- The line is the prior-mean replacement composed with the real line, which
is what lets the four-parameter statement reduce to the scalar one. -/
@[trust_claim] theorem priorMeanLine_eq (parameters : Conjugate.Parameters) :
    priorMeanLine parameters =
      fun step => atPriorMean parameters (Real.line (priorMean parameters) one step) :=
  rfl

/-- The line passes through the parameter point at step zero. -/
@[trust_claim] theorem priorMeanLine_at_zero (parameters : Conjugate.Parameters) :
    priorMeanLine parameters zero = parameters := by
  rw [priorMeanLine_eq]
  apply Subtype.ext
  show ((observation parameters, Real.line (priorMean parameters) one zero),
      priorVariance parameters, likelihoodVariance parameters) = parameters.val
  rw [Real.line_at_zero]

/-! ### The exact sensitivity -/

/-- Moving the prior mean moves the posterior mean with slope the likelihood
variance over the total variance. The slope is exact, not estimated. -/
@[trust_claim] theorem sensitivity_exact (parameters : Conjugate.Parameters) :
    Real.HasDerivative (fun mean => posteriorMeanValue (atPriorMean parameters mean))
      (priorMean parameters)
      (div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters))) := by
  have restrict : (fun mean => posteriorMeanValue (atPriorMean parameters mean)) =
      fun mean =>
        Gaussian.posteriorMean (observation parameters) mean (priorVariance parameters)
          (likelihoodVariance parameters) := by
    funext mean
    rw [posteriorMeanValue_eq, atPriorMean_observation, atPriorMean_priorMean,
      atPriorMean_priorVariance, atPriorMean_likelihoodVariance]
    simp only [Gaussian.posteriorMean]
  rw [restrict]
  exact Real.posteriorMean_derivative (observation parameters) (priorMean parameters)
    (priorVariance parameters) (likelihoodVariance parameters) parameters.property.1
    parameters.property.2

/-- The same fact read as a directional derivative of the posterior mean over
the four-parameter space. -/
@[trust_claim] theorem sensitivity_directional (parameters : Conjugate.Parameters) :
    Real.HasDirectionalDerivative posteriorMeanValue (priorMeanLine parameters)
      (div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters))) := by
  have inner : Real.HasDirectionalDerivative
      (fun mean => posteriorMeanValue (atPriorMean parameters mean))
      (Real.line (priorMean parameters) one)
      (div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters))) :=
    Real.hasDirectionalDerivative_line.mpr (sensitivity_exact parameters)
  rw [priorMeanLine_eq]
  exact inner

/-- The slope is strictly positive, so the posterior mean strictly follows the
prior mean at every parameter in the domain. -/
@[trust_claim] theorem sensitivity_positive (parameters : Conjugate.Parameters) :
    lt zero
      (div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters))) :=
  div_positive parameters.property.2 (add_positive parameters.property.1 parameters.property.2)

/-- The slope is the only one: a claimed sensitivity that differs from the
closed form is refuted, with no numerical comparison. -/
@[trust_claim] theorem sensitivity_unique (parameters : Conjugate.Parameters) (claimed : Carrier)
    (differentiable : Real.HasDerivative
      (fun mean => posteriorMeanValue (atPriorMean parameters mean)) (priorMean parameters)
      claimed) :
    claimed =
      div (likelihoodVariance parameters)
        (add (priorVariance parameters) (likelihoodVariance parameters)) :=
  Real.HasDerivative.unique differentiable (sensitivity_exact parameters)

/-! ### The prior site's interchange obligations -/

/-- The prior site's integrand at a moving prior mean: a test function on the
latent weighted by the prior Gaussian density, to be integrated against the
reference volume. The parameter is the prior mean and nothing else moves. -/
@[trust_claim] noncomputable def priorSiteIntegrand (parameters : Conjugate.Parameters)
    (test : Carrier → Carrier) (mean latent : Carrier) : Carrier :=
  mul (test latent) (Gaussian.density mean (priorVariance parameters) latent).toReal

/-- Everything an ADEV score rule at this Gaussian prior site needs and this
lane does not prove. The family's own field certifies a finite signed integral
at every prior mean, `dominated` is the dominated-difference-quotient premise,
and `interchange` is the exchange of the derivative with the integral.
`priorSiteObligations` in `RePPL.Distributions.Normal.Evidence` builds an
inhabitant for every bounded measurable test. -/
@[trust_claim] structure PriorSiteObligations (parameters : Conjugate.Parameters)
    (test : Carrier → Carrier) where
  /-- The parameter-indexed integrand with its integral certified everywhere. -/
  family : Real.IntegralFamily volume
  /-- The family integrates the prior site and nothing else. -/
  integrand_eq : family.integrand = priorSiteIntegrand parameters test
  /-- The pointwise derivative in the prior mean, latent by latent. -/
  pointwise : Carrier → Carrier
  /-- The claimed derivative of the site's expectation. -/
  derivative : Carrier
  /-- The dominating bound on every secant near the prior mean. -/
  dominated : Real.HasDominatedDifferenceQuotients family (priorMean parameters)
  /-- The exchange itself. -/
  interchange : Real.DifferentiatesUnderIntegral family (priorMean parameters)
    pointwise derivative

/-- Granting the obligations, the site's expectation is differentiable in the
prior mean with the claimed derivative. -/
@[trust_claim] theorem PriorSiteObligations.site_derivative {parameters : Conjugate.Parameters}
    {test : Carrier → Carrier} (obligations : PriorSiteObligations parameters test) :
    Real.HasDerivative obligations.family.value (priorMean parameters) obligations.derivative :=
  obligations.interchange.2.2

/-- Granting the obligations, each latent's weighted test value is
differentiable in the prior mean with the stated pointwise derivative. -/
@[trust_claim] theorem PriorSiteObligations.pointwise_derivative {parameters : Conjugate.Parameters}
    {test : Carrier → Carrier} (obligations : PriorSiteObligations parameters test)
    (latent : Carrier) :
    Real.HasDerivative (fun mean => priorSiteIntegrand parameters test mean latent)
      (priorMean parameters) (obligations.pointwise latent) := by
  have pointwise := obligations.interchange.1 latent
  rwa [obligations.integrand_eq] at pointwise

/-- Granting the obligations, the derivative of the site's expectation is the
integral of the pointwise derivative. This is the statement an estimator is
unbiased for, and it is a hypothesis here. -/
@[trust_claim] theorem PriorSiteObligations.derivative_is_integral
    {parameters : Conjugate.Parameters} {test : Carrier → Carrier}
    (obligations : PriorSiteObligations parameters test) :
    HasRealIntegral volume obligations.pointwise obligations.derivative :=
  obligations.interchange.2.1

/-! ### Moving every parameter -/

/-- A raw four-parameter tuple, in the order of `Conjugate.Parameters`: the
observation and the prior mean, then the prior variance and the likelihood
variance. It carries no positivity. -/
@[trust_claim] abbrev Tuple := (Carrier × Carrier) × (Carrier × Carrier)

/-- A direction in the four-parameter space: one rate per parameter, in the
parameter order. -/
@[trust_claim] abbrev Direction := (Carrier × Carrier) × (Carrier × Carrier)

/-- The line through the parameter point along a direction, built from the
real-carrier line constructors. A direction that moves a variance leaves the
positive-variance domain at large steps, so the line lives in the raw tuple
space. A derivative at step zero sees only steps near zero, where the variances
stay positive. -/
@[trust_claim] noncomputable def parameterLine (parameters : Conjugate.Parameters)
    (direction : Direction) : Carrier → Tuple :=
  Real.lineProduct
    (Real.lineProduct (Real.line (observation parameters) direction.1.1)
      (Real.line (priorMean parameters) direction.1.2))
    (Real.lineProduct (Real.line (priorVariance parameters) direction.2.1)
      (Real.line (likelihoodVariance parameters) direction.2.2))

/-- The line passes through the parameter point at step zero. -/
@[trust_claim] theorem parameterLine_at_zero (parameters : Conjugate.Parameters)
    (direction : Direction) : parameterLine parameters direction zero = parameters.val := by
  show ((Real.line (observation parameters) direction.1.1 zero,
        Real.line (priorMean parameters) direction.1.2 zero),
      (Real.line (priorVariance parameters) direction.2.1 zero,
        Real.line (likelihoodVariance parameters) direction.2.2 zero)) = parameters.val
  rw [Real.line_at_zero, Real.line_at_zero, Real.line_at_zero, Real.line_at_zero]

/-- The prior site's integrand along a direction: a test on the latent weighted
by the prior density at the moved prior mean and prior variance. The
observation's and the likelihood variance's rates never reach the prior site. -/
@[trust_claim] noncomputable def priorSiteLineIntegrand (parameters : Conjugate.Parameters)
    (direction : Direction) (test : Carrier → Carrier) (step latent : Carrier) : Carrier :=
  mul (test latent)
    (Gaussian.density (Real.line (priorMean parameters) direction.1.2 step)
      (Real.line (priorVariance parameters) direction.2.1 step) latent).toReal

/-- The prior site's interchange obligations along a direction, at step zero.
They are the fields of `PriorSiteObligations` with the step along the direction
as the parameter, so a move in the prior variance, or in the prior mean and the
prior variance together, has the same shape as a move in the prior mean alone.
`priorSiteDirectionObligations` in `RePPL.Distributions.Normal.Evidence` builds
an inhabitant for every bounded measurable test and every direction. -/
@[trust_claim] structure PriorSiteDirectionObligations (parameters : Conjugate.Parameters)
    (direction : Direction) (test : Carrier → Carrier) where
  /-- The step-indexed integrand with its integral certified at every step. -/
  family : Real.IntegralFamily volume
  /-- The family integrates the prior site along the direction and nothing
  else. -/
  integrand_eq : family.integrand = priorSiteLineIntegrand parameters direction test
  /-- The pointwise derivative at step zero, latent by latent. -/
  pointwise : Carrier → Carrier
  /-- The claimed derivative of the site's expectation at step zero. -/
  derivative : Carrier
  /-- The dominating bound on every secant near step zero. -/
  dominated : Real.HasDominatedDifferenceQuotients family zero
  /-- The exchange itself. -/
  interchange : Real.DifferentiatesUnderIntegral family zero pointwise derivative

/-- Granting the obligations, the site's expectation is differentiable along
the direction at step zero with the claimed derivative. -/
@[trust_claim] theorem PriorSiteDirectionObligations.site_derivative
    {parameters : Conjugate.Parameters} {direction : Direction} {test : Carrier → Carrier}
    (obligations : PriorSiteDirectionObligations parameters direction test) :
    Real.HasDerivative obligations.family.value zero obligations.derivative :=
  obligations.interchange.2.2

/-- Granting the obligations, the derivative of the site's expectation along
the direction is the integral of the pointwise derivative. -/
@[trust_claim] theorem PriorSiteDirectionObligations.derivative_is_integral
    {parameters : Conjugate.Parameters} {direction : Direction} {test : Carrier → Carrier}
    (obligations : PriorSiteDirectionObligations parameters direction test) :
    HasRealIntegral volume obligations.pointwise obligations.derivative :=
  obligations.interchange.2.1

end RePPL.Distributions.Normal.Sensitivity
