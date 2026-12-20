module

public import RePPL.Inference.Weighted.Approximation
public import RePPL.Inference.Weighted.Cells.Bind
public import RePPL.Inference.Weighted.Cells.Cases
public import RePPL.Inference.Weighted.Cells.Fix
public import RePPL.Inference.Weighted.Cells.Force
public import RePPL.Inference.Weighted.Cells.Lanewise
public import RePPL.Inference.Weighted.Cells.Lift
public import RePPL.Inference.Weighted.Cells.Normalize
public import RePPL.Inference.Weighted.Cells.Score
public import RePPL.Inference.Weighted.Combinators
public import RePPL.Inference.Weighted.Enumerated
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Weighted.Estimation.Rules
public import RePPL.Inference.Weighted.Estimators.Agreement.Importance
public import RePPL.Inference.Weighted.Estimators.BranchSupport
public import RePPL.Inference.Weighted.Estimators.EstimateBind
public import RePPL.Inference.Weighted.Estimators.FiniteCoverage
public import RePPL.Inference.Weighted.Lanewise.Fusion
public import RePPL.Inference.Weighted.LawEstimate
public import RePPL.Inference.Weighted.Moment.Approximation
public import RePPL.Inference.Weighted.Moment.MonteCarlo
public import RePPL.Inference.Weighted.Integration
public import RePPL.Inference.Weighted.Request

/-! # Weighted sampling

A `WeightedSampler` returns a sample and a weight. We can use these pairs to
estimate integrals under the model. The proof of *proper weighting* relates
the expectation of the weighted integrand to the integral we asked for.

For example, in importance sampling we draw from a proposal and correct for
the choice of proposal with a weight. This library includes rules for
composing weighted samplers, integrating out variables, estimating densities
and reciprocals, and assessing posterior approximations by simulation. -/

@[expose] public section

namespace RePPL

export Inference.Exact.Blocks.ExactBlock (NormalizedSampler exactBlock)
export Inference.Weighted.Cells.BindRule (weightedBind)
export Inference.Exact.Enumerated (enumeratedBlock enumeratedBooleanBlock)
export Inference.Weighted.Request (WeightedSampler)
export Inference.Weighted.Estimate (ReciprocalSampler DensityEstimate)

namespace Inference.Requests.Weighted
export Weighted.Request (WeightedSampler)
end Inference.Requests.Weighted

end RePPL
