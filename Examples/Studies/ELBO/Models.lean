module

public import RePPL.Ch.Surface.Notation
public import RePPL.Inference.Density.Distributions.NormalPolarFamily
public import RePPL.Distributions.DiagonalNormal.Code
public import RePPL.Distributions.Prelude.Categorical

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.ELBO.Models

open scoped RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open RePPL.Distributions RePPL.Distributions.DiagonalNormal.Code

namespace Gaussian

/-- The conjugate model's constants: the observation `y`, the prior's mean `μ₀`
and variance `v₀`, and the noise variance `v`. -/
structure Model where
  observation : Rat
  priorMean : Rat
  priorVariance : RatIn .positive
  noiseVariance : RatIn .positive

variable (model : Model)

/-- The model's log density at the latent `z`, in every outer context:
`log p(z) + log p(y | z)`, each term the logarithm of the Gaussian density's
formula. It reads no parameter, so every guide's ELBO shares it. -/
ch def logModel over context (latent : ℝ) ⊢ ℝ :=
  log (exp (-((latent - model.priorMean) * (latent - model.priorMean) /
      (2 * model.priorVariance))) / sqrt (2 * π * model.priorVariance)) +
    log (exp (-((model.observation - latent) * (model.observation - latent) /
      (2 * model.noiseVariance))) / sqrt (2 * π * model.noiseVariance))

variable (guideVariance : RatIn .positive)

/-- The guide's argument: its mean is the parameter, at the fixed variance. -/
ch def guideArgument (mean : ℝ) ⊢ ℝ × ℝ>0 := (mean, guideVariance)

/-- The guide's log density at the latent `z` and its mean `m`: `log q_m(z)`. -/
ch def logGuide (mean : ℝ) (latent : ℝ) ⊢ ℝ :=
  log (exp (-((latent - mean) * (latent - mean) / (2 * guideVariance))) /
    sqrt (2 * π * guideVariance))

/-- The ELBO's integrand at the guide's mean `m` and the latent `z`:
`log p(z) + log p(y | z) - log q_m(z)`. -/
ch def objective (mean : ℝ) (latent : ℝ) ⊢ ℝ := logModel model - logGuide guideVariance

/-- The ELBO as a program: draw the latent from the guide and return the
integrand. -/
ch def elbo (mean : ℝ) ⊢ Prob ℝ := do
  let latent ← gaussian (guideArgument guideVariance)
  return objective model guideVariance

end Gaussian

namespace GaussianScale

open Gaussian (Model logModel)

variable (model : Model)

/-- The guide's argument at the parameter `(m, ρ)`: the mean `m` and the
variance `exp ρ`. -/
ch def guideArgument (parameter : ℝ × ℝ) ⊢ ℝ × ℝ>0 := (parameter.1, exp parameter.2)

/-- The guide's log density at the parameter `(m, ρ)` and the latent `z`:
`log q_{m,ρ}(z)`. -/
ch def logGuide (parameter : ℝ × ℝ) (latent : ℝ) ⊢ ℝ :=
  log (exp (-((latent - parameter.1) * (latent - parameter.1) /
      (2 * (exp parameter.2 : ℝ>0)))) / sqrt (2 * π * (exp parameter.2 : ℝ>0)))

/-- The ELBO's integrand at the parameter and the latent `z`:
`log p(z) + log p(y | z) - log q_{m,ρ}(z)`. -/
ch def objective (parameter : ℝ × ℝ) (latent : ℝ) ⊢ ℝ := logModel model - logGuide

/-- The ELBO as a program: draw the latent from the guide and return the
integrand. -/
ch def elbo (parameter : ℝ × ℝ) ⊢ Prob ℝ := do
  let latent ← gaussian guideArgument
  return objective model

end GaussianScale

namespace Mixture

/-- The mixture's constants: the observation `y`, each lane's prior weight `π_k`
and mean `μ_k`, and the noise variance `σ²` the lanes share. -/
structure Constants where
  observation : Rat
  weight : Fin 2 → RatIn .positive
  mean : Fin 2 → Rat
  variance : RatIn .positive

variable (c : Constants)

/-- Lane zero. -/
def firstData (lane : Fin 2) : Bool := lane.val == 0

/-- The guide's lane weights `(1, exp θ)`. -/
ch def guideWeights (odds : ℝ) ⊢ ℝ≥0^[2] :=
  tabulate fun (lane : Fin [2]) => if firstData[lane] then 1 else toNNReal (exp odds : ℝ>0)

/-- The ELBO's integrand at the guide's log odds `θ` and the lane `k`:
`log p(y, k) - log q_θ(k)`. The joint `log p(y, k)` is the prior's log weight
plus the likelihood's log density, and `log q_θ(k)` is `-log(1 + exp θ)` at lane
zero and `θ - log(1 + exp θ)` at lane one. -/
ch def objective (odds : ℝ) (lane : Fin [2]) ⊢ ℝ :=
  log (c.weight[lane]) +
      log (exp (-((c.observation - c.mean[lane]) * (c.observation - c.mean[lane]) /
        (2 * c.variance))) / sqrt (2 * π * c.variance)) -
    ((if firstData[lane] then (0 : ℝ) else odds) - log (1 + (exp odds : ℝ>0)))

/-- The ELBO as a program: draw the lane from the guide and return the
integrand. -/
ch def elbo (odds : ℝ) ⊢ Prob ℝ := do
  let lane ← categorical guideWeights
  return objective c

end Mixture

namespace Logistic

variable {D N : Nat}

/-- `log (1 + exp a)`. -/
ch def softplus (a : ℝ) ⊢ ℝ := log ((1 + exp a : ℝ>0))

/-- The returned value at the parameter `θ = (μ, ρ)` and the draw `w`: each
lane's `ρ_d + 1/2 − w_d²/2`, less the softplus of each point's negated margin
`−y_i x_i · w`. -/
ch def objective {D N : Nat} (host X : Fin N → Fin D → Rat) (host y : Fin N → Rat)
    (θ : ℝ^[D] × ℝ^[D]) (w : ℝ^[D]) ⊢ ℝ :=
  (∑ d : Fin [D], (θ.2[d] + (1/2 : Rat) - w[d] * w[d] * (1/2 : Rat)))
    - ∑ i : Fin [N], softplus (-(y[i] * ∑ d : Fin [D], (X : (ℝ^[D])^[N])[i][d] * w[d]))

/-- Draw the weights from the guide at `θ`, and return the objective there. -/
ch def elbo {D N : Nat} (host X : Fin N → Fin D → Rat) (host y : Fin N → Rat)
    (θ : ℝ^[D] × ℝ^[D]) ⊢ Prob ℝ := do
  let w ← diagonalNormal θ
  return ((∑ d : Fin [D], (θ.2[d] + (1/2 : Rat) - w[d] * w[d] * (1/2 : Rat)))
    - ∑ i : Fin [N], softplus (-(y[i] * ∑ d : Fin [D], (X : (ℝ^[D])^[N])[i][d] * w[d])))

end Logistic

end Examples.Studies.ELBO.Models
