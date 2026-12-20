module

public import Examples.Papers.IRM2006.Model

meta import RePPL.Inference.Core.Tactic.Options

/-! # Theory formation (Kemp et al., 2010)

This paper uses the infinite relational model, rather than a compositional language of logical
rules. The shared source is `Examples/Domains/Cognition/Relational/Source.lean`, with the
general conditional model in `Examples/Papers/IRM2006/Model.lean`.

`experiment` implements the experimental prior in Appendix A: CRP concentration one and
symmetric Beta(1,1) block rates. Its tuple values and observation masks remain inputs. New probe
objects belong to the same latent entity population, so their relations use the same partition
and memoized rate table. `forward` generates relation values from that prior. `nullModel` fixes
every object to its own category; `modelChoice` gives that null model and the relational model
equal prior probability, as specified for Figure 16.

The real-domain analyses use learned hyperparameters and the same model family. The reported
values in Table A1 are results to compare, not constants to tune the implementation toward. The
experimental paper used MCMC; this directory supplies no new MCMC kernel or posterior proof.
Posterior results are not reproduced. Inference must use an existing general route unchanged.

The author page releases the same IRM source/data archive used by the 2006 paper. It does not
include participant-level experimental ratings or exact training/probe sequences. Those
originals are still needed. All reconstructions must be labelled, with the model prior and
hypothesis space preserved.

Kemp, C., Tenenbaum, J. B., Niyogi, S., and Griffiths, T. L. (2010). A probabilistic model of
theory formation. Cognition 114(2), 165–196. <https://charleskemp.com/papers/kemptng09.pdf>. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.TheoryFormation2010.Model

open RePPL.Ch
open Examples.Domains.Cognition.Relational.Source

ch def experiment {items count : Nat} (tuples : ((Fin [items])^[2])^[count])
    (values : 𝔹^[count]) (mask : 𝔹^[count]) ⊢ Measure (ℕ^[items]) := do
  let partition ← labels ([1] : ℝ>0^[1]) ⟨(entity : Fin [items]) ↦ (0 : Fin [1])⟩
  relation 1 partition tuples values mask
  return partition

ch def forward {items count : Nat} (tuples : ((Fin [items])^[2])^[count]) ⊢
    Prob (ℕ^[items] × 𝔹^[count]) := do
  let partition ← labels ([1] : ℝ>0^[1]) ⟨(entity : Fin [items]) ↦ (0 : Fin [1])⟩
  let values ← generateRelation 1 partition tuples
  return (partition, values)

ch def singletonLabels over context {items : Nat} ⊢ ℕ^[items] :=
  fun entity : Fin items => entity.val

ch def nullModel {items count : Nat} (tuples : ((Fin [items])^[2])^[count])
    (values : 𝔹^[count]) (mask : 𝔹^[count]) ⊢ Measure Unit :=
  relation 1 (singletonLabels (items := items)) tuples values mask

ch def modelChoice {items count : Nat} (tuples : ((Fin [items])^[2])^[count])
    (values : 𝔹^[count]) (mask : 𝔹^[count]) ⊢ Measure 𝔹 := do
  let draw ← uniform
  let structured := draw < (1 / 2)
  if structured then
    let partition ← experiment tuples values mask
    return true
  else
    nullModel tuples values mask
    return false

end Examples.Papers.TheoryFormation2010.Model
