module

public import RePPL
meta import RePPL
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.InverseGraphics

open RePPL
open RePPL.Inference.Exact.Enumerated (enumeratedBlock)

ch def prior : Prob 𝔹 := do
  let draw ← uniform
  return draw < 1/2

ch def ownership (geometry : 𝔹) ⊢ Measure 𝔹 := do
  let owner ← prior
  score (if owner && geometry then 6 else 2)
  return owner

ch def block (geometry : 𝔹) ⊢ Measure (𝔹 × 𝔹) := do
  let owner ← ownership geometry
  return (geometry, owner)

ch def model : Measure (𝔹 × 𝔹) := do
  let geometry ← prior
  block geometry

@[trust_claim] request inference : WeightedSampler model :=
  derive using (weightedBind (next := enumeratedBlock))

end Examples.InverseGraphics
