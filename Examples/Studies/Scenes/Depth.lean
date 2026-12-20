module

public import RePPL
public import Examples.Studies.Scenes.Grid
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Depth

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)

abbrev Patch : Ty := ty% {lo : Point, hi : Point, bin : ℕ, opacity : 𝕀}
abbrev Reading : Ty := ty% Option ℕ
abbrev Sensor : Ty := ty% {last : ℕ, outlier : 𝕀, dropout : 𝕀}

ch def survival (scene : List Patch) (pixel : Point) (untilBin : ℕ) : ℝ :=
  ∏ p ∈ scene, if p.bin < untilBin && inside p.lo p.hi pixel then 1 - toReal p.opacity else 1

ch def firstReturn (scene : List Patch) (pixel : Point) (last : ℕ) (observed : Reading) : ℝ≥0 :=
  match observed with
  | none => toNNReal (survival scene pixel (last + 1))
  | some d => if d ≤ last then
      toNNReal (survival scene pixel d - survival scene pixel (d + 1))
    else 0

ch def clutter (sensor : Sensor) (observed : Reading) : ℝ≥0 :=
  match observed with
  | none => toNNReal sensor.dropout
  | some d =>
    match toNonzero? (toReal (sensor.last + 1)) with
    | none => 0
    | some bins => if d ≤ sensor.last then toNNReal ((1 - toReal sensor.dropout) / bins) else 0

ch def owner (ε : 𝕀) (signal noise : ℝ≥0) ⊢ Measure 𝔹 := do
  let outlier ← bernoulli ε
  score (if outlier then noise else signal)
  return outlier

ch def geometry (candidates : List (𝕀 × Patch)) ⊢ Prob (List Patch) := do
  let mut scene : List Patch := []
  for (p, patch) in candidates do
    let present ← bernoulli p
    scene := if present then patch :: scene else scene
  return reverseList scene

ch def model (sensor : Sensor) (candidates : List (𝕀 × Patch)) (rays : List (Point × Reading))
    ⊢ Measure (List Patch × List 𝔹) := do
  let scene ← geometry candidates
  let outliers ← collect (pixel, observed) in rays do
    owner sensor.outlier (firstReturn scene pixel sensor.last observed) (clutter sensor observed)
  return (scene, outliers)

request sampler : WeightedSampler model := by
  likelihood_weighting

request informed : WeightedSampler model := derive

end Examples.Studies.Scenes.Depth
