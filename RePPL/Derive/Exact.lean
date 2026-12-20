module

public import RePPL.Derive
public import RePPL.Inference.Derive.Providers.Exact
public meta import RePPL.Inference.Derive.Providers.Exact

/-! # RePPL.Derive.Exact

Exact-block candidate provider layered on `RePPL.Derive`, supplying finite
enumeration and exact-block strategies to `derive` when sub-models have
tractable discrete support. -/

@[expose] public section
