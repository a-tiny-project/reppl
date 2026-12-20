module

public import RePPL.Inference.Marginal.Auxiliary
public import RePPL.Inference.Marginal.Distributions.BetaBernoulli.Emission
public import RePPL.Inference.Marginal.Distributions.Categorical.Chain
public import RePPL.Inference.Marginal.Distributions.GammaPoisson
public import RePPL.Inference.Marginal.Frame.Emission.Script
public import RePPL.Inference.Marginal.Frame.Join.Script
public import RePPL.Inference.Marginal.Frame.Realize
public import RePPL.Inference.Marginal.Frame.RecFetch
public import RePPL.Inference.Marginal.Frame.RecPrefix
public import RePPL.Inference.Marginal.Frame.Store.Script
public import RePPL.Inference.Marginal.Frame.Table.Script
public import RePPL.Inference.Marginal.Frame.Through.Script
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Marginal.Marginalize.Choice
public meta import RePPL.Inference.Marginal.Marginalize.Choice
public import RePPL.Inference.Marginal.Marginalize.Coin
public meta import RePPL.Inference.Marginal.Marginalize.Coin
public import RePPL.Inference.Marginal.Marginalize.Dirichlet
public meta import RePPL.Inference.Marginal.Marginalize.Dirichlet
public import RePPL.Inference.Marginal.Marginalize.GaussianVector
public meta import RePPL.Inference.Marginal.Marginalize.GaussianVector
public import RePPL.Inference.Marginal.Marginalize.Normal
public meta import RePPL.Inference.Marginal.Marginalize.Normal
public import RePPL.Inference.Marginal.Marginalize.PlanCommand
public meta import RePPL.Inference.Marginal.Marginalize.PlanCommand
public import RePPL.Inference.Marginal.Marginalize.Program
public meta import RePPL.Inference.Marginal.Marginalize.Program
public import RePPL.Inference.Marginal.Prediction.Moments
public import RePPL.Inference.Marginal.Mass
public import RePPL.Inference.Marginal.Moment
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Fit
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Grow
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Newest
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Prune
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Vector
public import RePPL.Inference.Marginal.Network.Direct
public import RePPL.Inference.Marginal.Network.Joint
public import RePPL.Inference.Marginal.Normalized
public import RePPL.Inference.Marginal.Population
public meta import RePPL.Inference.Marginal.Replay
public import RePPL.Inference.Marginal.Posterior
public import RePPL.Inference.Marginal.TableVMap

/-! # Integrating out latent variables

Suppose we draw a coin's bias from a beta distribution and observe several
flips. We can compute the likelihood of those observations by integrating over
the bias instead of sampling it.

`marginalize` constructs a program for the variables that remain and a proof
relating it to the original model (`Collapsed`). We can run inference on that
smaller program. The library includes rules for conjugate families and linear
Gaussian models. -/

@[expose] public section

namespace RePPL

export Inference.Marginal.Frame (Collapsed)
export Inference.Marginal.Distributions.GaussianVector
  (growRows newestRows dropRows nodesDraw rowsWeight rowsMove rowsUpdate fitTo
   vecGaussian vecNormal vecGaussianStep vecGaussianObs vecPriorRows vecTransRows
   vecToList listToVec)
export Inference.Marginal.Network.Direct (popReal)

end RePPL
