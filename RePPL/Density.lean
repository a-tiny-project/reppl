module

public import RePPL.Inference.Density.Bind
public import RePPL.Inference.Density.Combinators
public import RePPL.Inference.Density.Densities.Categorical.Runtime
public import RePPL.Inference.Density.Densities.Condition
public import RePPL.Inference.Density.Densities.Pushforward
public import RePPL.Inference.Density.Densities.Retained
public import RePPL.Inference.Density.Distributions.BetaRealizer
public import RePPL.Inference.Density.Distributions.ChurchFacts
public import RePPL.Inference.Density.Distributions.GammaLaws
public meta import RePPL.Inference.Density.Distributions.GammaLaws
public meta import RePPL.Inference.Density.Distributions.ChurchFacts
public import RePPL.Inference.Density.Distributions.DirichletRealizer
public import RePPL.Inference.Density.Distributions.Exponential
public import RePPL.Inference.Density.Distributions.GaussianVector
public import RePPL.Inference.Density.Distributions.Geometric
public import RePPL.Inference.Density.Distributions.Law
public import RePPL.Inference.Density.Distributions.NormalDirect
public import RePPL.Inference.Density.Distributions.NormalPolarFamily
public import RePPL.Inference.Density.Distributions.Observation
public import RePPL.Inference.Density.Distributions.Poisson
public import RePPL.Inference.Density.Enumerated
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Density.LawAttr
public import RePPL.Inference.Density.Laws
public import RePPL.Inference.Density.Likelihood.Threshold
public import RePPL.Inference.Density.Table
public import RePPL.Inference.Density.Template

/-! # Computing densities

A density is always relative to a reference measure. For example, we can ask
for a probability mass function by taking counting measure as the reference.

A density request asks for code and a proof that integrating its output
against the reference recovers the model's measure. The library provides rules
for s-finite references, certificates for primitive distributions, and facts
about the support and upper bounds of likelihoods. -/

@[expose] public section
