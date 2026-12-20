module

public import Examples.Domains.Cognition.Relational.Data
public import Examples.Domains.Cognition.Relational.Source

meta import RePPL.Inference.Core.Tactic.Options

/-! # An infinite relational model

How can two relations share information about the same entities? In the model
of Kemp, Tenenbaum, Griffiths, Yamada and Ueda, [Learning systems of concepts
with an infinite relational
model](https://charleskemp.com/papers/KempTGYU06.pdf), AAAI (2006), 381–388,
each entity type has a single partition. We use that partition everywhere the
type occurs, including twice in the same relation.

A Chinese restaurant process gives the distribution over partitions. We
represent it with memoized stick breaking and keep each entity's assignment
across observations. Each relation has independent beta-distributed rates for
its blocks. An observed false tuple contributes a failure likelihood. A
missing tuple contributes a factor of one.

We supply the positive concentration and beta shapes, the entity types and the
observation masks at runtime. `logHyperprior` gives the exponential penalty on
the concentration and the improper penalty on the shapes for optimization. The
latter cannot serve as a probability distribution for sampling.

`Examples.Domains.Cognition.Relational.Data` describes the relation signatures
and tuples. `Source` implements assignments, forward simulation and scoring.
The example specifies the conditional model. The original data and posterior
results are outside its scope. -/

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
