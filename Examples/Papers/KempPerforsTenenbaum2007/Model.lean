module

public import RePPL.Distributions.Dirichlet.Code
public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Code
meta import RePPL.Distributions.Dirichlet.Code

meta import RePPL.Inference.Core.Tactic.Options

/-! # Learning overhypotheses

What can observations from one category teach us about another? In [Kemp,
Perfors and Tenenbaum
(2007)](https://doi.org/10.1111/j.1467-7687.2007.00585.x), categories share a
distribution over feature proportions.

We draw a concentration from `Gamma(1, 1)`, an exponential distribution with
mean one, and population proportions uniformly on the simplex. Each category
draws its proportions from a Dirichlet distribution centered on the population
proportions. We score observed counts with their multinomial probability,
including the multinomial coefficient. Each feature dimension has an
independent copy of this hierarchy at its own size.

`forward` draws the same latent variables and generates observations. Pass one
list of unit values per category. Its length gives the number of observations
to draw. The returned categories and observations are in reverse order of
generation. We can tally the observed indices to recover counts.
`Forward.lean` illustrates the model with one marble and two colors.

This example covers the feature variability model. The ontological kind
extension and the posterior comparisons in Figures 2–7 require further work.
The training counts in the authors' Matlab archive describe inputs to the
model. They are distinct from the human responses in the experiments. Neither
the archive nor those responses are included. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.KempPerforsTenenbaum2007.Model

open scoped RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Distributions

ch def uniformConcentration over context {dimension : Nat} ⊢ ℝ>0^[dimension + 1] :=
  ⟨(_lane : Fin [dimension + 1]) ↦ 1⟩

ch def observationLogMass {dimension : Nat} (counts : ℕ^[dimension + 1])
    (weights : ℝ>0^[dimension + 1]) : ℝ :=
  let total := ∑ lane : Fin [dimension + 1], toNNReal (toReal counts[lane])
  lgamma ((1 : ℝ>0) + total) -
    (∑ lane : Fin [dimension + 1], lgamma ((1 : ℝ>0) + toNNReal (toReal counts[lane]))) +
    (∑ lane : Fin [dimension + 1], toReal counts[lane] * log weights[lane])

ch def concentrationWeights over context {dimension : Nat} {extra : Ty}
    (concentration : ℝ>0) (mean : ℝ>0^[dimension + 1]) (_extra : extra)
    ⊢ ℝ>0^[dimension + 1] :=
  ⟨(lane : Fin [dimension + 1]) ↦ concentration * mean[lane]⟩

ch def categoryLikelihood {dimension : Nat} (counts : ℕ^[dimension + 1])
    (weights : ℝ>0^[dimension + 1]) : ℝ>0 :=
  exp (observationLogMass counts weights)

ch def category {dimension : Nat} (concentration : ℝ>0) (mean : ℝ>0^[dimension + 1])
    (counts : ℕ^[dimension + 1]) ⊢ Measure (ℝ>0^[dimension + 1]) := do
  let weights ← Dirichlet.Code.code dimension concentrationWeights
  score (toNNReal (categoryLikelihood counts weights))
  return weights

ch def model {dimension : Nat} (categories : List (ℕ^[dimension + 1]))
    ⊢ Measure ((ℝ>0 × ℝ>0^[dimension + 1]) × List (ℝ>0^[dimension + 1])) := do
  let concentration ← Gamma.Code.gamma 1 1
  let mean ← Dirichlet.Code.code dimension uniformConcentration
  let mut parameters : List (ℝ>0^[dimension + 1]) := []
  for counts in categories do
    let weights ← category concentration mean counts
    parameters := weights :: parameters
  return ((concentration, mean), parameters)

ch def forwardCategory {dimension : Nat} (concentration : ℝ>0)
    (mean : ℝ>0^[dimension + 1]) (draws : List Unit)
    ⊢ Prob ((ℝ>0^[dimension + 1]) × List (Fin [dimension + 1])) := do
  let weights ← Dirichlet.Code.code dimension concentrationWeights
  let mut outcomes : List (Fin [dimension + 1]) := []
  for _step in draws do
    let outcome ← categorical ⟨lane ↦ toNNReal weights[lane]⟩
    outcomes := outcome :: outcomes
  return (weights, outcomes)

ch def forward {dimension : Nat} (categories : List (List Unit))
    ⊢ Prob ((ℝ>0 × ℝ>0^[dimension + 1]) ×
      List ((ℝ>0^[dimension + 1]) × List (Fin [dimension + 1]))) := do
  let concentration ← Gamma.Code.gamma 1 1
  let mean ← Dirichlet.Code.code dimension uniformConcentration
  let mut generated : List ((ℝ>0^[dimension + 1]) × List (Fin [dimension + 1])) := []
  for draws in categories do
    let generatedCategory ← forwardCategory concentration mean draws
    generated := generatedCategory :: generated
  return ((concentration, mean), generated)

end Examples.Papers.KempPerforsTenenbaum2007.Model
