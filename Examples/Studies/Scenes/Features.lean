module

public import Examples.Studies.Scenes.Features.Poisson
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Features

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population
open RePPL.Distributions.Normal.VarianceLikelihood (itemWeight)

abbrev Feature (d : Nat) : Ty := ty% {uses : ℕ, active : 𝔹, picture : ℝ^[d]}

ch def fresh {d : Nat} (scales : ℝ>0^[d]) ⊢ Prob (Feature d) := do
  let picture ← vmap scales (σ ↦ normal 0 σ)
  return {uses := 1, active := true, picture := picture}

ch def reuse {d : Nat} (row : ℝ>0) (feature : Feature d) ⊢ Prob (Feature d) := do
  let u ← uniform
  let active := toReal u * toReal row < toReal feature.uses
  let uses := if active then feature.uses + 1 else feature.uses
  return {uses := uses, active := active, picture := feature.picture}

ch def pixel {d : Nat} (features : List (Feature d)) (p : Fin [d]) : ℝ :=
  ∑ f ∈ features, if f.active then f.picture[p] else 0

ch def model {d : Nat} (α : ℝ>0) (scales : ℝ>0^[d]) (variance : ℝ>0)
    (images : List (ℝ^[d])) ⊢ Measure (List (List 𝔹)) := do
  let mut row : ℝ>0 := 1
  let mut features : List (Feature d) := []
  let mut masks : List (List 𝔹) := []
  for image in images do
    let old ← collect f in features do reuse row f
    let n ← Poisson.count (α / row)
    let new ← collect _ in n do fresh scales
    features := old ++ new
    score (∏ p ∈ range d, itemWeight image[p] (pixel features p) variance)
    masks := (features.map fun f => f.active) :: masks
    row := row + 1
  return reverseList masks

request sampler {d : Nat} : WeightedSampler (model (d)) := derive

request filter {d : Nat} (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler (model (d)) (count := count) := by
  apply_rule foldMPopulationAt (between := between) (extend := by likelihood_weighting)

ch def contribution (count : ℕ) (variance : ℝ>0) : ℝ≥0 :=
  toNNReal (toReal count * toReal variance)

ch def pair {d : Nat} (α featureVariance noiseVariance : ℝ>0)
    (x y : ℝ^[d]) ⊢ Measure 𝔹 := do
  let left ← Poisson.count (α / 2)
  let shared ← Poisson.count (α / 2)
  let right ← Poisson.count (α / 2)
  let a := noiseVariance + contribution left.length featureVariance
  let b := contribution shared.length featureVariance
  let c := noiseVariance + contribution right.length featureVariance
  let gain := b / (a + b)
  let residual := c + gain * toNNReal a
  score (∏ i ∈ range d,
    itemWeight x[i] 0 (a + b) * itemWeight y[i] (toReal gain * x[i]) residual)
  return 0 < shared.length

request sharing {d : Nat} : WeightedSampler (pair (d)) := by
  likelihood_weighting

end Examples.Studies.Scenes.Features
