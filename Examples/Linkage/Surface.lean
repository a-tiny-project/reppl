module
meta import Trust.Claim
import RePPL.Choir.Deliver

public import Examples.Linkage
import RePPL.Inference.Derive.Command
meta import RePPL.Inference.Derive.Command

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Surface

open scoped RePPL
open RePPL.Inference.Weighted.Request (WeightedSampler)
open RePPL.Inference.Exact.Blocks.ExactBlock (weightedBind)
open RePPL.Inference.Exact.Enumerated (enumeratedBlock)

open Examples.Linkage (half flip name)

ch def typo (seen meant : String) ⊢ ℝ≥0 :=
  if seen == meant then 0.75 else 0.25

ch def linkage :
    Measure (𝔹 × String × String) := do
  let same ← flip half
  let n₁ ← name
  let fresh ← name
  let n₂ := if same then n₁ else fresh
  score (typo "Smith" n₁)
  score (typo "Smyth" n₂)
  return (same, n₁, n₂)

request inference : WeightedSampler linkage :=
  derive using (weightedBind (next := enumeratedBlock))

attribute [trust_claim] inference

#deliver delivered : ⊢ Prob ((𝔹 × String × String) × ℝ≥0) := inference.exhibit

theorem delivered_eq_exhibit : delivered = inference.exhibit := rfl

end Examples.Linkage.Surface
