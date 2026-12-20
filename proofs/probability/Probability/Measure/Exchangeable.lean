module

public import Probability.Measure.Exchangeable.PitmanYor.Site
public import Probability.Measure.Exchangeable.PitmanYor.Predictive
public import Probability.Measure.Exchangeable.PitmanYor.Urn
public import Probability.Measure.Exchangeable.Perm
public import Probability.Measure.Exchangeable.History
public import Probability.Measure.Exchangeable.Urn
public import Probability.Measure.Exchangeable.Sampled
public import Probability.Measure.Exchangeable.Trace
public import Probability.Measure.Exchangeable.View
public import Probability.Measure.Exchangeable.Family
public import Probability.Measure.Exchangeable.Power
public import Probability.Measure.Exchangeable.Density
public import Probability.Measure.Exchangeable.Latent
public import Probability.Measure.Exchangeable.Witness
public import Probability.Measure.Exchangeable.Delete
public import Probability.Measure.Exchangeable.Finite
public import Probability.Measure.Exchangeable.Sufficient
public import Probability.Measure.Exchangeable.Normal
public import Probability.Measure.Exchangeable.Site
public import Probability.Measure.Exchangeable.Keyed
public import Probability.Measure.Exchangeable.Gibbs
public import Probability.Measure.Exchangeable.Summary
public import Probability.Measure.Exchangeable.NormalTable
public import Probability.Measure.Exchangeable.DirichletCategorical
public import Probability.Measure.Exchangeable.Seated
public import Probability.Measure.Exchangeable.Conjugate
public import Probability.Measure.Exchangeable.KeyedSite
public import Probability.Measure.Exchangeable.CopyUrn
public import Probability.Measure.Exchangeable.CopyUrn.Labels
public import Probability.Measure.Exchangeable.CopyUrn.Floor
public import Probability.Measure.Exchangeable.CopyUrn.Marked
public import Probability.Measure.Exchangeable.CopyUrn.Nested
public import Probability.Measure.Exchangeable.CopyUrn.Seeded
public import Probability.Measure.Exchangeable.Franchise
public import Probability.Measure.Exchangeable.Franchise.Dirichlet

/-!
# Exchangeable urns

Permutations of finite slots, finite histories, sequential predictives (urns),
their sampling kernels and the laws of their histories, equivariant views of
histories, and Markov law families. Product powers are permutation invariant,
history laws have the chain as their density, latent presentations witness
exchangeability, keyed urns lift local latent tables, and exchangeable views
survive deletion. Urns run on summaries of their statistics, the Normal and
Dirichlet–categorical urns carry local latent tables, and an allocation urn
seats a keyed likelihood urn. Conjugate pairs carry their latent parameters as
local latent values whose steps are the pairs' conjugacy identities. A
recursive table whose cells read their parents absorbs a scored observation
into a store of counts, one key at a time towards the root (`Franchise`), and
a hierarchy of Dirichlet cells is such a table (`Franchise.Dirichlet`).
-/
