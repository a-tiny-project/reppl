module

public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Categorical.Code
public import RePPL.Distributions.Dirichlet.Source
meta import RePPL.Distributions.Prelude.Bernoulli

meta import RePPL.Inference.Core.Tactic.Options

/-! # Rational Rules

How can a prior over grammars induce a preference for some classification
rules over others? In the model of Goodman, Tenenbaum, Feldman and Griffiths,
[A rational analysis of rule-based concept
learning](https://doi.org/10.1080/03640210701802071), *Cognitive Science* 32
(2008), 108–154, each nonterminal has its own distribution over productions.

We draw the production probabilities once and reuse them every time the
nonterminal occurs. Binary choices have independent uniform probabilities. We
draw the probabilities of choosing each feature from a Dirichlet distribution.
The grammar generates rules in disjunctive normal form without a depth bound.
It admits empty clauses and conjunctions, repeated or contradictory literals
and distinct rules that classify every example identically.

For `m` mismatched labels the likelihood is `exp(-b · m)`. Repeated
observations count separately. We follow the product of beta factors in the
published article. The first numerical prior on p. 118 differs from that
product by about a factor of two.

This example specifies the generative model and likelihood. The paper's
posterior results also require five runs of 30,000 Metropolis–Hastings steps
with subtree regeneration. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.GoodmanEtAl2008.Model

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Distributions

abbrev Literal (dimension : Nat) : Ty := ty% Fin [dimension + 1] × 𝔹

abbrev Rule (dimension : Nat) : Ty := .list (.list (Literal dimension))

ch def conjunction {dimension : Nat} (continuation : 𝕀)
    (features : ℝ≥0^[dimension + 1]) (values : 𝕀^[dimension + 1])
    ⊢ Measure (List (Literal dimension)) := do
  let more ← Prelude.Bernoulli.bernoulli continuation
  if more then
    let feature ← categorical features
    let value ← Prelude.Bernoulli.bernoulli values[feature]
    let rest ← conjunction continuation features values
    return (feature, value) :: rest
  else lift (pure ([] : List (Literal dimension)))

ch def disjunction {dimension : Nat} (continuation : 𝕀) (conjoin : 𝕀)
    (features : ℝ≥0^[dimension + 1]) (values : 𝕀^[dimension + 1])
    ⊢ Measure (Rule dimension) := do
  let more ← Prelude.Bernoulli.bernoulli continuation
  if more then
    let clause ← conjunction conjoin features values
    let rest ← disjunction continuation conjoin features values
    return clause :: rest
  else lift (pure ([] : Rule dimension))

ch def grammar {dimension : Nat} ⊢ Measure (Rule dimension) := do
  let disjoin ← uniform
  let conjoin ← uniform
  let features ← Dirichlet.Source.source dimension ⟨(lane : Fin [dimension + 1]) ↦ (1 : ℝ>0)⟩
  let values ← vmap ⟨(lane : Fin [dimension + 1]) ↦ ()⟩ fun (unit : Unit) => uniform
  disjunction disjoin conjoin
    ⟨(lane : Fin [dimension + 1]) ↦ toNNReal (toReal features[lane])⟩ values

ch def evaluate {dimension : Nat} (rule : Rule dimension)
    (object : 𝔹^[dimension + 1]) ⊢ 𝔹 :=
  foldr (fun (clause : List (Literal dimension)) => fun (rest : 𝔹) =>
    if foldr (fun (literal : Literal dimension) => fun (tail : 𝔹) =>
      if Prelude.Bernoulli.boolEq object[literal.1] literal.2 then tail else false) true clause
    then true else rest) false rule

ch def likelihood {dimension : Nat} (rule : Rule dimension)
    (examples : List ((𝔹^[dimension + 1]) × 𝔹)) (outlier : ℝ≥0) ⊢ ℝ≥0 :=
  foldr (fun (sample : (𝔹^[dimension + 1]) × 𝔹) => fun (rest : ℝ≥0) =>
    (if Prelude.Bernoulli.boolEq (evaluate rule sample.1) sample.2 then 1
      else toNNReal (toReal (exp (-toReal outlier) : ℝ>0))) * rest) 1 examples

ch def model {dimension : Nat} (examples : List ((𝔹^[dimension + 1]) × 𝔹))
    (outlier : ℝ≥0) (query : 𝔹^[dimension + 1]) ⊢ Measure 𝔹 := do
  let rule ← grammar
  score (likelihood rule examples outlier)
  return evaluate rule query

end Examples.Papers.GoodmanEtAl2008.Model
