module

public import RePPL.Inference.ADEV.Defun
public import RePPL.Inference.ADEV.Distributions.Categorical.Split
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Split
public import RePPL.Inference.ADEV.Distributions.Normal.Quadratic
public import RePPL.Inference.ADEV.Distributions.Normal.Split
public import RePPL.Inference.ADEV.ELBO.Composition
public import RePPL.Inference.ADEV.Explain
public import RePPL.Inference.ADEV.Expose
public import RePPL.Inference.ADEV.PAP
public import RePPL.Inference.ADEV.Presentation
public import RePPL.Inference.ADEV.Requests.Exact
public import RePPL.Inference.ADEV.Reverse.Envelope
public import RePPL.Inference.ADEV.Reverse.Plan
public import RePPL.Inference.ADEV.Reverse.Regular
public import RePPL.Inference.ADEV.Reverse.ReverseExact
public import RePPL.Inference.ADEV.Reverse.ReverseUnbiased
public import RePPL.Inference.ADEV.Reverse.Staged
public import RePPL.Inference.ADEV.Reverse.StagedAnswer
public import RePPL.Inference.ADEV.Reverse.Unzip
public import RePPL.Inference.ADEV.Reverse.Unzip.DiagonalNormal
public import RePPL.Inference.ADEV.Rules.Analytic
public import RePPL.Inference.ADEV.Rules.MassAnswer
public import RePPL.Inference.ADEV.Summary
public import RePPL.Inference.ADEV.Summary.At

/-! # RePPL.ADEV

Automatic differentiation of expectations (ADEV) library: derive unbiased
gradient estimators for stochastic objectives such as the ELBO using
reparameterization, score-function (REINFORCE), and reverse-mode
differentiation rules verified against the exact directional derivative of
model expectations. -/

@[expose] public section
