module

public import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Derive.Command
public import RePPL.Inference.Derive.Replay
public meta import RePPL.Inference.Derive.Replay

/-! # Writing an inference script

Use `request` to specify what we want to compute for a model. The tactic
`derive` searches for a composition of inference rules that satisfies the
request. To choose a particular rule, use `apply_rule` and solve the resulting
subproblems in the script.

A failed search leaves a proof obligation. In some cases we can go further and
prove that the request has no solution. -/

@[expose] public section
