module

public import RePPL
public import Examples.Studies.Scenes.Grid
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Segmentation

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)
open RePPL.Inference.Marginal.Frame (Collapsed)
open RePPL.Inference.Marginal.Distributions.BetaBernoulli
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population

abbrev Labeled : Ty := ty% Point × ℕ

ch def links (radius : ℕ) (here : Point) (past : List Labeled) (region : ℕ) : ℝ≥0 :=
  ∑ p ∈ past, if p.2 == region && manhattan here p.1 ≤ radius then 1 else 0

ch def model (α : ℝ>0) (radius : ℕ) (pixels : List (Point × 𝔹)) ⊢ Measure (List ℕ) := do
  mem brightness (region : ℕ) ← coinDraw (1, 1)
  let mut past : List Labeled := []
  let mut regions : List ℕ := []
  for (here, lit) in pixels do
    let support := regions.map fun k => links radius here past k
    let region ← categorical (support ++ [toNNReal α])
    score (coinLikelihood lit (brightness region))
    regions := if region == regions.length then regions ++ [region] else regions
    past := (here, region) :: past
  return (reverseList past).map fun p => p.2

noncomputable abbrev collapsed : Collapsed model := by
  marginalize! brightness

request sampler : WeightedSampler model := by
  apply collapsed.weighted
  likelihood_weighting

noncomputable abbrev adapted : Collapsed model := by
  marginalize! brightness, region

request informed : WeightedSampler model := by
  apply adapted.weighted
  likelihood_weighting

request filter (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler model (count := count) := by
  apply adapted.population
  apply_rule foldMPopulationAt (between := between) (extend := by likelihood_weighting)

end Examples.Studies.Scenes.Segmentation
