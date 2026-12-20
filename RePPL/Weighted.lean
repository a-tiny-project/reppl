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

/-! # RePPL.Weighted

Importance sampling and weighted inference library: build properly weighted
samplers (`WeightedSampler`), importance and collapsed estimators, reciprocal
and density estimators (`ReciprocalSampler`, `DensityEstimate`), and
simulation-based diagnostic rules for evaluating weighted posterior
approximations. -/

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
