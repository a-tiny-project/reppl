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

/-! # Specifying an inference problem

Suppose we want to sample from the posterior distribution of a model. We need
a mathematical specification of the distribution, a program we can run and a
proof that the program samples from that distribution.

A `Request` specifies what a solution must satisfy and how to represent it as
a program or other result. An `Answer` supplies the result and the proofs. The
same definitions apply when we ask for a density, a normalizing constant or an
estimator.

This module defines the interfaces for describing laws, comparing answers
(`Agreement`) and refining requests (`Refinement`). Individual inference
algorithms build on these interfaces. -/

@[expose] public section
