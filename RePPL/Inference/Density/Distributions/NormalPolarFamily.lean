module

public import RePPL.Distributions.Normal.Polar.Family.Kernel
import RePPL.Inference.Density.Registry
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! The Gaussian family's law is independent of the derivation registry.
Importing the public family registers the facts that discharge its promoted
retry, so every call reaches the same summaries beside its source. -/

attribute [church]
  RePPL.Distributions.Normal.Polar.Family.Kernel.attempt_safe
  RePPL.Distributions.Normal.Polar.Family.Kernel.attempt_lawAccepts
  RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe
