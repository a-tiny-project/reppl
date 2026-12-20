module

public import RePPL.Distributions.Gamma.Law
public import RePPL.Inference.Density.Registry
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # `@[church]` registrations for Gamma readiness and call laws

Registers `gamma_safe`, `attempt_lawAccepts`, and `gamma_call_law` inside
`Inference.Density` without importing Gamma's density or realizer. -/

attribute [church] RePPL.Distributions.Gamma.Boost.gamma_safe
attribute [church] RePPL.Distributions.Gamma.Kernel.attempt_lawAccepts
attribute [church] RePPL.Distributions.Gamma.Law.gamma_call_law
