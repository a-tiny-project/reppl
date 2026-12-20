module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Normal.Density
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Distributions.Prelude.Uniform
public import RePPL.Distributions.Prelude.Categorical

/-! Named distributions as Church programs, with every fact `derive` reads for
them.

Each is an ordinary `ch def` over the one random primitive, Uniform on the unit
interval, so a program that draws from one is a Church program like any other.
`Tests/Ch/Surface/Notation/Main.lean` checks each against the library term it replaces.

Each family's source lives in its own module: `Prelude.Bernoulli`,
`Prelude.Normal`, `Prelude.Uniform` and `Prelude.Categorical`. A program that
only draws imports the one it uses. This module imports them all, with the
Gaussian density and derivative rules and the categorical call's derivative
rules.
-/
