module

public import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Derive.Command
public import RePPL.Inference.Derive.Replay
public meta import RePPL.Inference.Derive.Replay

/-! # RePPL.Derive

Interactive inference derivation commands and proof search: declare an
inference target with `request`, search automatically with `derive`, apply
specific inference combinators with `apply_rule`, or refute an unsound
request. Specialized candidate providers and budget theorems live in
`RePPL.Derive.{ADEV,Exact,Weighted,Export,Budget}`. -/

@[expose] public section
