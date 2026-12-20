module

public import RePPL.Derive
public import RePPL.Inference.Derive.ADEV
public meta import RePPL.Inference.Derive.ADEV

/-! # RePPL.Derive.ADEV

Automatic differentiation derivation rules and human-readable explanations
layered on `RePPL.Derive`, enabling `derive` to synthesize verified stochastic
gradient estimators. -/

@[expose] public section
