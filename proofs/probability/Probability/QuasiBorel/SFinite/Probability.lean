module

public import Probability.QuasiBorel.SFinite.Probability.Normalize
public import Probability.QuasiBorel.SFinite.Probability.Normalized
public import Probability.QuasiBorel.SFinite.Probability.Product
public import Probability.QuasiBorel.SFinite.Probability.Sequence

@[expose] public section

/-!
# Probability-to-s-finite comparison and normalization

This umbrella module exports the comparison between continuous probability laws
and s-finite laws, including the canonical inclusion morphism, the exact quasi-Borel
isomorphism with the subtype of mass-one s-finite laws, and preservation of monad
and product structures. It also normalizes families of finite nonzero s-finite
laws into probability laws as a quasi-Borel morphism.
-/
