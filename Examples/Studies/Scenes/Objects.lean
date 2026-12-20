module

public import RePPL
public import Examples.Studies.Scenes.Grid
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Objects

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)
open RePPL.Distributions.Normal.VarianceLikelihood (itemWeight)

abbrev Stroke : Ty := ty% {origin : Point, horizontal : 𝔹}

ch def covers (stroke : Stroke) (pixel : Point) : 𝔹 :=
  let x := stroke.origin.1
  let y := stroke.origin.2
  if stroke.horizontal then pixel.2 == y && (pixel.1 == x || pixel.1 == x + 1)
  else pixel.1 == x && (pixel.2 == y || pixel.2 == y + 1)

ch def intensity (scene : List Stroke) (pixel : Point) : ℕ :=
  ∑ stroke ∈ scene, if covers stroke pixel then 1 else 0

ch def objects (presence : List 𝕀) (columns rows : List ℝ≥0) ⊢ Prob (List Stroke) := do
  let mut scene : List Stroke := []
  for p in presence do
    let present ← bernoulli p
    let x ← categorical columns
    let y ← categorical rows
    let horizontal ← bernoulli (1/2)
    let stroke := ({origin := (x, y), horizontal := horizontal} : Stroke)
    scene := if present then stroke :: scene else scene
  return reverseList scene

ch def model (presence : List 𝕀) (columns rows : List ℝ≥0) (variance : ℝ>0)
    (pixels : List (Point × ℝ)) ⊢ Measure (List Stroke) := do
  let scene ← objects presence columns rows
  for (pixel, observed) in pixels do
    score (itemWeight observed (toReal (intensity scene pixel)) variance)
  return scene

request sampler : WeightedSampler model := by
  likelihood_weighting

ch def noiseless (presence : List 𝕀) (columns rows : List ℝ≥0)
    (pixels : List (Point × ℕ)) ⊢ Measure ℕ := do
  let scene ← objects presence columns rows
  for (pixel, observed) in pixels do
    score (if observed == intensity scene pixel then 1 else 0)
  return scene.length

request count : WeightedSampler noiseless := by
  likelihood_weighting

end Examples.Studies.Scenes.Objects
