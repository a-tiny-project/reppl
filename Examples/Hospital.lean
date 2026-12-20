module
public import RePPL.Inference.Weighted.Enumerated
public meta import RePPL.Inference.Weighted.Enumerated
import RePPL.Inference.Density.Template

public import RePPL.Ch.Surface.Notation
public import RePPL.Inference.Derive
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.SMC.Prefixes
meta import Trust.Claim
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Inference.Derive
meta import RePPL.Inference.Exact.Enumerated
meta import RePPL.Inference.SMC.Prefixes

/-! Do two hospital records refer to the same patient? Suppose the prior odds
are even. Each patient has one of two equally likely names, encoded as `false`
and `true`. A record gives the correct name with probability `3/4`. The first
record says `false` and the second says `true`.

If the records refer to one patient, we draw a name once and score both
records against it. The probability of this ordered pair of observations is
`3/16`. For two patients we draw the names independently and the probability
is `1/4`. Thus the posterior probability of a shared patient is `3/7`.
`inference` returns a weighted draw of the sharing decision and the underlying
names.

What if we draw a fresh name for each record even when the patient is the
same? In `redrawnNames` the observations give us no information about sharing.
Its posterior probability stays at `1/2`. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Hospital

open scoped RePPL

open RePPL.Ch RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.SMC RePPL.Inference.Weighted.Request

/-- A fair draw: a uniform draw below one half. -/
ch def prior : Prob 𝔹 := do
  let draw ← uniform
  return draw < 1/2

/-- A shared name is drawn once, then scored against both records. -/
ch def sharedNames : Measure (𝔹 × 𝔹) := do
  let name ← prior
  score (if name then 1/4 else 3/4)
  score (if name then 3/4 else 1/4)
  return (name, name)

/-- Two patients have two priors and score one record each. -/
ch def separateNames : Measure (𝔹 × 𝔹) := do
  let first ← prior
  let second ← prior
  score (if first then 1/4 else 3/4)
  score (if second then 3/4 else 1/4)
  return (first, second)

/-- The names behind the records, given whether they share a patient. -/
ch def names (shared : 𝔹) ⊢ Measure (𝔹 × 𝔹) :=
  if shared then sharedNames else separateNames

/-- The rest of the model once `shared` is drawn. -/
ch def block (shared : 𝔹) ⊢ Measure (𝔹 × (𝔹 × 𝔹)) := do
  let latent ← names shared
  return (shared, latent)

/-- Whether the records share a patient, and the names behind them. -/
ch def model : Measure (𝔹 × (𝔹 × 𝔹)) := do
  let shared ← prior
  block shared

/-- The same prior on sharing, with two names drawn however it fell. -/
ch def redrawnNames : Measure (𝔹 × (𝔹 × 𝔹)) := do
  let shared ← prior
  let latent ← separateNames
  return (shared, latent)

@[trust_claim] noncomputable def inference : WeightedSampler model := by
  apply_rule RePPL.Inference.Exact.Blocks.ExactBlock.weightedBind (next := RePPL.Inference.Exact.Enumerated.enumeratedBlock)

end Examples.Hospital
