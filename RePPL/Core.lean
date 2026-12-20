module

public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Core.Decompose.Precheck
public import RePPL.Inference.Core.Decompose.Select
public import RePPL.Inference.Core.Explain
public import RePPL.Inference.Core.Function
public import RePPL.Inference.Core.Identification
public import RePPL.Inference.Core.Interpreted
public import RePPL.Inference.Core.ProgramRewrite.Focus
public import RePPL.Inference.Core.ProgramRewrite.Lanes
public import RePPL.Inference.Core.Query
public import RePPL.Inference.Core.Reading
public import RePPL.Inference.Core.Reduction
public import RePPL.Inference.Core.Refinement
public import RePPL.Inference.Core.Register
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Inference.Core.Tactic.Account
public import RePPL.Inference.Core.Tactic.Attempt
public import RePPL.Inference.Core.Tactic.Options
public import RePPL.Inference.Core.Tactic.Reading
public import RePPL.Inference.Core.Tactic.SiteFold
public import RePPL.Inference.Core.Via

/-! # RePPL.Core

Minimal trusted inference core: `Request`, `Answer`, `Law`, `Agreement`, `Guarantee`, `Algebra`, `Refinement`, `Interpreted`, and core tactic/metadata infrastructure. Imports zero sibling `Inference/*` peer libraries. -/

@[expose] public section
