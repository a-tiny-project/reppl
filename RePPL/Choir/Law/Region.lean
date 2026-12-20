module

public import RePPL.Ch.Surface
public import RePPL.Choir.Law.Region.Trace
public import Probability.Measure.Integral.Density.Zero

@[expose] public section

/-! Finite-region construction answers on every safe caller region. The mass
and sampler are certified by the checked syntax, including zero-mass fallback
lanes. A successful spine rewrite preserves safety and meaning on that same
region, at arbitrary context and judgment. The declarations live under
`RePPL.Choir.Dialect.Region` in the modules exported here.

The lowering consumers are ported beside these laws. They claim no native
outcome or floating-point contract.
-/
