module

import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Decompose.Precheck
public meta import RePPL.Inference.Core.Decompose.Precheck
public import RePPL.Inference.Weighted.Cells.BindRule
public import RePPL.Inference.Weighted.Factor.Bind
public import RePPL.Inference.Exact.MassOne

@[expose] public section

/-! Additional specialized bind decomposition rules exposed alongside the core
consolidated bind rules in `RePPL.Inference.Weighted.Cells.BindRule`:

- `probabilityBindMass` (`rank := 1100`): a bind whose continuation has grade
  `prob` preserves its source's mass.
- `normalizedBind`: the normalized-sampler rule reads the continuation's mass
  and reweights the prefix by that mass. -/

namespace RePPL.Inference.Weighted.Cells.Bind

attribute [decompose bind integral (rank := 1100)]
  RePPL.Inference.Exact.MassOne.probabilityBindMass
attribute [decompose bind sections RePPL.Inference.Exact.Normalized.Law.normalizerGuard]
  RePPL.Inference.Weighted.Factor.Bind.Templates.normalizedBind
attribute [decompose bind sections RePPL.Inference.Exact.Normalized.Law.normalizerGuard
  (rank := 900) (precheck := RePPL.Inference.Core.Decompose.Precheck.beyondFirstOrder)]
  RePPL.Inference.Weighted.Factor.Bind.Templates.normalizedBindAt

end RePPL.Inference.Weighted.Cells.Bind
