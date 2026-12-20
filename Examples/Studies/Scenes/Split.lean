module

public import Examples.Studies.Scenes.Matter
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Split

open RePPL RePPL.Ch
open Matter Matter.Owner

ch def blob : Blob := {x := 0, y := 0, z := 1, width := 1}
ch def sensor : Sensor := {limit := 2, outlier := 1/4, dropout := 1/2}

ch def whole : Exposure :=
  {patch := {blob := blob, shape := 2, rate := 2}, rate := 4, survival := 1/4, hazard := 1}

ch def half : Exposure :=
  {patch := {blob := blob, shape := 1, rate := 2}, rate := 4, survival := 1/2, hazard := 1/2}

ch def credit (rows : List Exposure) ⊢ Measure (𝔹 × 𝔹) := do
  let owner ← assign sensor {x := 0, y := 0, depth := some 1} rows
  let first := match owner with
    | clutter => false
    | escape => false
    | hit i => i == 0
  let before := ∑ row ∈ rows, toReal row.patch.shape
  let after := ∑ p ∈ advance rows owner, toReal p.shape
  return (before < after, first)

request sampler : WeightedSampler credit := by likelihood_weighting

#deliver sample := sampler

ch def one := sample [whole]
ch def two := sample [half, half]

end Examples.Studies.Scenes.Split
