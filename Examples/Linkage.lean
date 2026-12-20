module

public import RePPL.Inference.Weighted.Enumerated
public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.Derive
import RePPL.Inference.Density.Template
import RePPL.Choir.Deliver
public meta import RePPL.Inference.Weighted.Enumerated
meta import RePPL.Inference.Derive
meta import Trust.Claim

set_option reppl.derive.production true

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage

open scoped RePPL
open RePPL.Inference.Weighted.Request (WeightedSampler)
open RePPL.Inference.Exact.Blocks.ExactBlock (weightedBind)
open RePPL.Inference.Exact.Enumerated (enumeratedBlock)

/-- The exact value one half in the unit interval `𝕀`, used as a probability. -/
ch def half : 𝕀 := 1/2
/-- The exact nonnegative weight 3/4, used by `typo` when the observed and
latent spellings agree. -/
ch def keep : ℝ≥0 := 3/4
/-- The exact nonnegative weight 1/4, used by `typo` when the observed and
latent spellings differ. -/
ch def slip : ℝ≥0 := 1/4

/-- A coin that lands `true` with probability `p`.
The parameter type `𝕀` restricts `p` to the unit interval. The probability
program draws `u` uniformly from that interval and returns the Boolean
comparison `u < p`, so its mathematical law is Bernoulli with parameter `p`. -/
ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- A patient's name, "Smith" or "Smyth" with probability 1/2 each.
The uniform draw is compared with `half`, the exact unit-interval value one
half. The result is a probability program (`Prob String`). -/
ch def name : Prob String := do
  let u ← uniform
  return (if u < half then "Smith" else "Smyth")

/-- A record copies its patient's name with probability 3/4.
Returns the likelihood weight of observed spelling `seen` given latent
spelling `meant`: `keep` is 3/4 when they agree and `slip` is 1/4 otherwise.
This is the two-spelling observation model used by `linkage`. The definition
returns a nonnegative value (`ℝ≥0`), not a distribution over arbitrary
strings. -/
ch def typo (seen : String) (meant : String) ⊢ ℝ≥0 :=
  if seen == meant then keep else slip

/-- `K`, the rest of the model once `same` is drawn.
For a fixed shared-patient choice, draw the patient names and score the two
observed spellings exactly as in `linkage`. This unnormalized conditional
measure includes the fixed choice in its returned triple. Its mass is the
conditional evidence retained by the enumerated weighted sampler. -/
ch def block same := do
  let n₁ ← name
  let fresh ← name
  let n₂ := if same then n₁ else fresh
  score (typo "Smith" n₁)
  score (typo "Smyth" n₂)
  return (same, n₁, n₂)

/-- One patient or two, and both names, given the two records.
The returned triple is `(same, n₁, n₂)`: whether the records share a patient,
and the latent names associated with their records. `same` has a fair prior.
Each patient's name comes from `name`, with the second record sharing the
first name when `same` is true. The scores multiply the likelihoods of the
observed spellings "Smith" and "Smyth", using `typo`.

The result type `Measure` denotes an unnormalized measure on these triples.
Its total mass is the evidence for the two observations, and dividing by that
mass gives the posterior. -/
ch def linkage := do
  let same ← flip half
  block same

/-- The compiler program. Its answer names the measurable spaces its request is
stated over, which have no code, so it is `noncomputable`. The program it
delivers, `delivered` below, is ordinary λCh code.

Constructs a `WeightedSampler linkage`: code returning an outcome and a
nonnegative weight, together with a proof that its weighted expectation of
each nonnegative measurable observable equals the observable's integral
against the first-order measure interpreting `linkage`. `weightedBind` draws
the first Boolean choice and delegates
the remaining conditional model to `enumeratedBlock`, which enumerates its
finite outcomes and retains their total mass as the weight. The answer's
contract concerns mathematical semantics, with no native-execution premise or
native correctness conclusion. -/
@[trust_claim] noncomputable def inference : WeightedSampler linkage := by
  apply_rule weightedBind (next := enumeratedBlock)

/-! ### The delivered program -/

#deliver delivered := inference

/-- The probability program extracted from `inference.exhibit`.
Each draw returns `((same, n₁, n₂), weight)`, an explanation of the records
paired with its nonnegative importance weight. The source contains no free
variables (`⊢`). Its weighted-sampling guarantee is carried by `inference`.
The `#deliver` command exposes and compiles this source program. -/
add_decl_doc delivered

end Examples.Linkage
