module

import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Decompose.Precheck
public meta import RePPL.Inference.Core.Decompose.Precheck
public import RePPL.Inference.Weighted.Factor
public import RePPL.Inference.Weighted.Estimators.Lanewise
public import RePPL.Inference.Weighted.Lanewise.Mass
public import RePPL.Inference.Weighted.Lanewise.Normalize
public import RePPL.Inference.Weighted.Lanewise.Sample
public import RePPL.Inference.Weighted.Lanewise

@[expose] public section

/-! # Lanewise decomposition cells

The four lane rules state their contracts through canonical law readings. The
lane rule for an unbiased density, `vmapEstimate`, is a template, so an exact
`vmap` density through `estimateOfDensity` wins wherever one exists.
Each registration checks the rule's actual construct and request key.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Lanewise

open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Weighted.Factor Probability.Inference

attribute [decompose vmap weighted] Weighted.Lanewise.vmapWeighted
attribute [decompose vmap qualify RePPL.Inference.Exact.Sampler.Law.unitLane] Weighted.Lanewise.Sample.vmapSample
attribute [decompose vmap qualify RePPL.Inference.Exact.Sampler.Law.unitLane (rank := 900)
  (precheck := RePPL.Inference.Core.Decompose.Precheck.beyondFirstOrder)]
  Weighted.Lanewise.Sample.vmapSampleAt
attribute [decompose vmap integral] Weighted.Lanewise.Mass.vmapMass
attribute [decompose vmap integral (rank := 900)
  (precheck := RePPL.Inference.Core.Decompose.Precheck.beyondFirstOrder)]
  Weighted.Lanewise.Mass.vmapMassAt
attribute [decompose normalize qualify RePPL.Inference.Exact.Sampler.Law.unitLane] Weighted.Lanewise.Normalize.vmapNormalize
