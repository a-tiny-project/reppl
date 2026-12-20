module
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Code
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Conjugate.DirichletCategorical

open RePPL.Ch RePPL.Ch.Syntax.Type

abbrev Concentration (dimension : Nat) : Ty := .tensor [dimension + 1] (.real .positive)
abbrev Counts (dimension : Nat) : Ty := .tensor [dimension + 1] .nat
abbrev Category (dimension : Nat) : Ty := .index [dimension + 1]
abbrev Statistic (dimension : Nat) : Ty := .product (Counts dimension) (.real .nonneg)
abbrev LogStatistic (dimension : Nat) : Ty := .product (Counts dimension) (.real .all)

ch def empty over context {dimension : Nat} ⊢ Counts dimension := ⟨lane ↦ 0⟩

/-- Posterior Dirichlet pseudo-counts after observing category `counts` under
prior `alpha`, formed by adding each category's observed count to its prior
concentration. -/
ch def weights {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension) :
    Concentration dimension :=
  ⟨lane ↦ alpha[lane] + toNNReal (toReal counts[lane])⟩

ch def total {dimension : Nat} (values : Concentration dimension) : ℝ>0 :=
  values[Fin.last dimension] +
    (∑ lane : Fin [dimension + 1],
      if lane == Fin.last dimension then (0 : ℝ≥0) else toNNReal values[lane])

/-- Posterior predictive probability that the next draw lands in `category`,
after analytically integrating out the unknown Dirichlet probability vector
given prior `alpha` and observed `counts`.

Computes `(alpha[category] + counts[category]) / Σ_j (alpha[j] + counts[j])`
as a strictly positive real (`ℝ>0`). -/
ch def predictive {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension)
    (category : Category dimension) : ℝ>0 :=
  let posterior := weights alpha counts
  posterior[category] / total posterior

/-- Full vector of Dirichlet-Categorical posterior predictive probabilities
across all `dimension + 1` categories given prior `alpha` and observed `counts`. -/
ch def predictives {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension) :
    Concentration dimension :=
  let posterior := weights alpha counts
  let denominator := total posterior
  ⟨lane ↦ posterior[lane] / denominator⟩

/-- Log posterior predictive probability of seeing `category` next under a
collapsed Dirichlet-Categorical model with prior `alpha` and observed `counts`. -/
ch def logPredictive {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension)
    (category : Category dimension) : ℝ := log (predictive alpha counts category)

/-- Incorporates one observed `category` into the sufficient-statistic count
vector by incrementing that category's tally by `1`. -/
ch def update {dimension : Nat} (counts : Counts dimension) (category : Category dimension) :
    Counts dimension :=
  ⟨lane ↦ if lane == category then counts[lane] + 1 else counts[lane]⟩

/-- Removes one observed `category` from the sufficient-statistic count vector
(used during collapsed Gibbs sweeps), returning `inl ()` if that category's
count is already zero. -/
ch def remove {dimension : Nat} (counts : Counts dimension) (category : Category dimension) :
    Unit ⊕ Counts dimension :=
  if counts[category] == 0 then inl ()
  else inr ⟨lane ↦ if lane == category then counts[lane] - 1 else counts[lane]⟩

ch def initial over context {dimension : Nat} ⊢ Statistic dimension := (empty, 1)

ch def advance {dimension : Nat} (alpha : Concentration dimension) (state : Statistic dimension)
    (category : Category dimension) : Statistic dimension :=
  (update state.1 category, state.2 * toNNReal (predictive alpha state.1 category))

ch def logAdvance {dimension : Nat} (alpha : Concentration dimension) (state : LogStatistic dimension)
    (category : Category dimension) : LogStatistic dimension :=
  (update state.1 category, state.2 + logPredictive alpha state.1 category)

/-- Exact log marginal likelihood (log evidence) of a sequence of categorical
`observations` under a Dirichlet prior `alpha`, accumulated sequentially by
multiplying one-step collapsed predictive probabilities (Polya urn rule). -/
ch def logMass {dimension : Nat} (alpha : Concentration dimension)
    (observations : List (Category dimension)) : ℝ :=
  (foldr (fun (category : Category dimension) => fun (state : LogStatistic dimension) =>
    logAdvance alpha state category) (empty, 0) observations).2

/-- Exact closed-form log marginal likelihood of a Dirichlet-Categorical summary
`counts` under prior `alpha`, evaluated via the multivariate Beta ratio
`log Γ(∑ α_i) - log Γ(∑ (α_i + n_i)) + ∑ (log Γ(α_i + n_i) - log Γ(α_i))`. -/
ch def logMassCounts {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension) : ℝ :=
  let posterior := weights alpha counts
  lgamma (total alpha) - lgamma (total posterior) +
    (∑ lane : Fin [dimension + 1], lgamma posterior[lane] - lgamma alpha[lane])

/-- Draws the next category directly from the collapsed Dirichlet-Categorical
posterior predictive distribution given prior `alpha` and observed `counts`,
without instantiating the latent simplex probabilities. -/
ch def sample {dimension : Nat} (alpha : Concentration dimension) (counts : Counts dimension) ⊢
    Prob (Category dimension) := do
  let posterior := weights alpha counts
  let checked ← Syntax.Core.Code.require (.positiveTotal [dimension + 1])
    ⟨(lane : Fin [dimension + 1]) ↦ toNNReal posterior[lane]⟩
  RePPL.Distributions.Categorical.Code.code (dimension + 1) checked

end RePPL.Distributions.Conjugate.DirichletCategorical
