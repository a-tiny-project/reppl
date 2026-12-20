module

public import Examples.Domains.Cognition.Relational.Data
public import Examples.Domains.Cognition.Relational.Source

meta import RePPL.Inference.Core.Tactic.Options

/-! # Infinite relational model (Kemp et al., 2006)

The model assigns each entity a cluster and learns relationships between clusters. Every entity
type has a CRP partition. A type appearing twice in a relation or in several relations keeps the
same partition. Each relation has independent Beta-distributed block rates. Observed false
tuples contribute failure likelihoods; missing tuples contribute nothing.

This file provides the conditional generative model with runtime positive concentration and Beta
shapes, explicit entity types and observation masks. Shared allocations and relations of
different arities compose through the modelling language. The source uses memoized infinite
sticks and persistent entity assignments. It does not replace the CRP with a fixed number of
classes. `logHyperprior` records the paper’s exponential concentration penalty and improper
shape penalty for optimization; the improper penalty is not used as a probability sampler.

The reusable pieces live in `Examples/Domains/Cognition/Relational/`: `Data.lean` gives typed
signatures and tuples, and `Source.lean` gives allocations, forward relation generation, and
scored observations. Inference must use existing general routes unchanged. Missing
representation and inference support remain unimplemented. This directory adds no
paper-specific sampler or collapse library.

No paper figure or table has yet been regenerated. The original source and data are external,
with URLs and digests in `SOURCES.json`. Their redistribution licenses are unknown.

Kemp, C., Tenenbaum, J. B., Griffiths, T. L., Yamada, T., and Ueda, N. (2006). Learning systems
of concepts with an infinite relational model. AAAI, 381–388.
<https://charleskemp.com/papers/KempTGYU06.pdf>. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.IRM2006.Model

open RePPL.Ch
open Examples.Domains.Cognition.Relational.Source

ch def model {sorts items arity count : Nat}
    (concentration : ℝ>0^[sorts]) (sortOf : (Fin [sorts])^[items])
    (shape : ℝ>0) (tuples : ((Fin [items])^[arity])^[count])
    (values : 𝔹^[count]) (mask : 𝔹^[count]) ⊢ Measure (ℕ^[items]) := do
  let partition ← labels concentration sortOf
  relation shape partition tuples values mask
  return partition

ch def logHyperprior (concentration : ℝ>0) (shape : ℝ>0) ⊢ ℝ :=
  -toReal concentration - (5 / 2) * log shape

end Examples.Papers.IRM2006.Model
