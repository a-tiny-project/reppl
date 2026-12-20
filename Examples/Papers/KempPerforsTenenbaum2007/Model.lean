module

public import RePPL.Distributions.Dirichlet.Code
public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Code
meta import RePPL.Distributions.Dirichlet.Code

meta import RePPL.Inference.Core.Tactic.Options

/-! # Learning overhypotheses

Kemp, Perfors and Tenenbaum's [2007 journal
article](https://doi.org/10.1111/j.1467-7687.2007.00585.x) learns regularities across categories
while learning their individual feature distributions. This file writes the original
feature-variability model with its latent variables retained. The ontological-kind extension
awaits its own source check against the landed shared relational source; no posterior figures
are reproduced yet.

The model uses Gamma(1,1), the exponential distribution with mean one, for concentration.
Population proportions are uniform on the simplex, and each category's proportions have a
Dirichlet distribution centered there. The observed model scores the multinomial count
probability, including its coefficient. Feature dimensions are independent copies at their
respective sizes. The parameters have the article's full positive and simplex support.

`forward` draws the same hierarchy and generates each category's categorical observations. Its
argument contains one list of unit tokens per category; a list's length is that category's
sample size. Counts can be recovered by tallying its observed indices. The returned category and
observation lists are in reverse generation order. No count truncation, fixed concentration or
learned population proportion replaces the original source. `Forward.lean` runs it on a
one-marble, two-color sample.

Inference may use existing `derive`, `apply_rule` scripts and families unchanged. No
paper-specific conjugacy, collapsed likelihood, parameter integration or inference kernel is
supplied here. Posterior results are not reproduced where those routes do not apply.

The journal article has nine Dirichlet density panels (Fig. 2),
hierarchical and fixed-hyperparameter marginal curves (Fig. 3), six new-tribe predictions (Fig.
4), six feature-choice probabilities and standard errors (Fig. 5), the concentration-learning
curve and twelve marginal panels (Fig. 6), and four ontological-choice probabilities plus a 6×6
co-kind matrix (Fig. 7). These remain unverified. Fig. 1 and the training/test stimulus panels
define the models and inputs.

`provenance.json` records public source pins. The original unlicensed Matlab archive stays
outside the repository and was never executed. Its model training counts are distinct from the
human participant data in the studies the paper discusses. Those human records have not been
retrieved. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.KempPerforsTenenbaum2007.Model

open scoped RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Distributions

-- ANCHOR: overhypothesis-model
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

-- ANCHOR_END: overhypothesis-model

-- ANCHOR: overhypothesis-forward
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
-- ANCHOR_END: overhypothesis-forward

end Examples.Papers.KempPerforsTenenbaum2007.Model
