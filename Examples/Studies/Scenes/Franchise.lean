module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Franchise

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)
open RePPL.Distributions.PitmanYor.Runtime (seatWeights)
open RePPL.Inference.Marginal.Frame (Collapsed)
open RePPL.Inference.Marginal.Distributions.BetaBernoulli
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population

abbrev Customer : Ty := ty% {image : ℕ, dish : ℕ}

ch def customers (history : List Customer) (image dish : ℕ) : ℝ≥0 :=
  ∑ c ∈ history, if c.image == image && c.dish == dish then 1 else 0

ch def model (α γ : ℝ>0) (patches : List (ℕ × 𝔹)) ⊢ Measure (List ℕ × List ℕ) := do
  mem brightness (dish : ℕ) ← coinDraw (1, 1)
  let mut history : List Customer := []
  let mut menu : List ℕ := []
  let mut tables : List ℕ := []
  for (image, lit) in patches do
    let counts := menu.map fun dish => customers history image dish
    let choice ← categorical (counts ++ [toNNReal α])
    let newTable := choice == menu.length
    let dish ← (if newTable then categorical (seatWeights 0 (toReal γ) tables) else pure choice)
    score (coinLikelihood lit (brightness dish))
    menu := if dish == menu.length then menu ++ [dish] else menu
    tables := if newTable then tables ++ [dish] else tables
    history := {image := image, dish := dish} :: history
  return ((reverseList history).map (fun c => c.dish), tables)

noncomputable abbrev collapsed : Collapsed model := by
  marginalize! brightness

request sampler : WeightedSampler model := by
  apply collapsed.weighted
  likelihood_weighting

request filter (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler model (count := count) := by
  apply collapsed.population
  apply_rule foldMPopulationAt (between := between) (extend := by likelihood_weighting)

end Examples.Studies.Scenes.Franchise
