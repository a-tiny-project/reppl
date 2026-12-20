module

public import RePPL.Derive
public import RePPL.Derive.Exact
public import RePPL.Inference.Derive.Providers.Balance
public meta import RePPL.Inference.Derive.Providers.Balance
public import RePPL.Inference.Derive.Providers.Normalized
public meta import RePPL.Inference.Derive.Providers.Normalized
public import RePPL.Inference.Derive.Providers.Moment
public meta import RePPL.Inference.Derive.Providers.Moment

/-! # RePPL.Derive.Weighted

Weighted inference candidate providers (`Balance`, `Exact`, `Normalized`, and
`Moment`) layered on `RePPL.Derive`, guiding `derive` when assembling properly
weighted samplers and importance estimators. -/

@[expose] public section
