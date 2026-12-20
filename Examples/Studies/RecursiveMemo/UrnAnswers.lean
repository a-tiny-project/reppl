module

public import Examples.Studies.RecursiveMemo.UrnCollapse
public import RePPL.Inference.Marginal
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Weighted.Cells.Bind
public import RePPL.Inference.Weighted.Combinators
meta import RePPL.Inference.Derive.Command

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL RePPL.Ch RePPL.Inference.Marginal.Frame
open RePPL.Inference.Exact.Requests RePPL.Inference.Weighted.Request

request sampler : WeightedSampler model := derive using collapsed.weighted

end Examples.Studies.RecursiveMemo.UrnCollapse
