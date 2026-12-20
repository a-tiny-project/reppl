module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Normal.VarianceLikelihood
public import RePPL.Inference.Density.Distributions.NormalPolarFamily

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.ConjugateGaussian.Model

open RePPL.Ch RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision
open RePPL.Distributions.Normal RePPL.Distributions.Normal.VarianceLikelihood
open Polar.Family.Kernel (gaussian)

/-- The conjugate model before normalization. The weight is the likelihood
density of the observation at the latent, a positive real read as a weight. -/
ch def model (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    ⊢ Measure ℝ := do
  let latent ← gaussian (priorMean, priorVariance)
  score (toNNReal (likelihood observation latent likelihoodVariance))
  return latent

/-- The model's prior draw, over the same four parameters. -/
ch def prior (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    ⊢ Prob ℝ := gaussian (priorMean, priorVariance)

/-- The posterior as a draw from `gaussian` at the posterior parameters, the
precision-weighted mean and the harmonic variance. Both are rational in the
parameters, and the variance is positive. -/
ch def posteriorGaussian (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0)
    (likelihoodVariance : ℝ>0) ⊢ Prob ℝ :=
  gaussian ((toReal priorVariance * observation + toReal likelihoodVariance * priorMean) /
      (priorVariance + likelihoodVariance),
    priorVariance * likelihoodVariance / (priorVariance + likelihoodVariance))

/-- The posterior: the model, normalized. -/
ch def posterior (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0)
    (likelihoodVariance : ℝ>0) ⊢ Prob ℝ :=
  promote (normalizeOk (model observation priorMean priorVariance likelihoodVariance))

/-- The posterior over one parameter, the tuple `((observation, priorMean),
(priorVariance, likelihoodVariance))`. It exists because a directional request
takes one parameter, and every request below goes through it. -/
ch def family (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  posterior parameters.1.1 parameters.1.2 parameters.2.1 parameters.2.2

/-- The posterior sampler over the same tuple: one draw from `gaussian` at the
posterior parameters. -/
ch def posteriorDraw (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  posteriorGaussian parameters.1.1 parameters.1.2 parameters.2.1 parameters.2.2

/-- The prior draw over the tuple: `gaussian` at the prior mean and variance.
The posterior's density against the prior is stated against this program's
kernel, so the density's code can read the prior's parameters. -/
ch def priorDraw (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  gaussian (parameters.1.2, parameters.2.1)

/-- The prior predictive: a latent from the prior, then an observation from the
likelihood at that latent. -/
ch def predictive (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ := do
  let latent ← gaussian (parameters.1.2, parameters.2.1)
  gaussian (latent, parameters.2.2)

end Examples.Studies.ConjugateGaussian.Model
