module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Normal.Density
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Distributions.Prelude.Uniform
public import RePPL.Distributions.Prelude.Categorical

/-! The only primitive random draw here is uniform on the unit interval. We
define Bernoulli, normal, uniform and categorical distributions as ordinary
`ch def` programs in terms of that draw.

For a single family we can import its module, e.g.
`RePPL.Distributions.Prelude.Bernoulli`. This module imports all four families
together with the Gaussian density and derivative rules and the derivative
rules for categorical draws. -/
