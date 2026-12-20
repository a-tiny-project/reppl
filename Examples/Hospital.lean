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

/-! Two hospital records, ordered, each carrying one of two names: `false` for
the first and `true` for the second. The records either share one patient, who
has one name drawn from a fair prior, or belong to two patients, who have one
each. A record shows its patient's name with probability 3/4 and the other name
with probability 1/4. The first record shows `false` and the second `true`, so
each program scores the first against `false` and the second against `true`.

`model` keeps whether the records share a patient and the names behind them, so
`inference` delivers the whole joint state. `redrawnNames` keeps the same prior
on sharing and draws two names however the sharing fell. It is the program that
loses the distinction: its posterior on sharing stays at 1/2, where the model's
falls to 3/7. `Tests/Examples/Hospital.lean` checks these numbers, and `reppl-figures`
draws them. -/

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
