module

public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Categorical.Code
public import RePPL.Distributions.Dirichlet.Source
meta import RePPL.Distributions.Prelude.Bernoulli

meta import RePPL.Inference.Core.Tactic.Options

/-! # Rational Rules

Noah D. Goodman, Joshua B. Tenenbaum, Jacob Feldman and Thomas L. Griffiths, “A rational
analysis of rule-based concept learning,” *Cognitive Science 32* (2008), 108–154, DOI
10.1080/03640210701802071. This file implements the unbounded DNF generative model. It samples
each nonterminal's production probabilities once: independent uniform two-way probabilities and
the existing Dirichlet sampler for feature choice. Repeated production uses share those draws.
Recursive clauses and conjunctions retain empty forms, repeated literals, contradictory literals
and syntactically distinct equivalent rules.

The likelihood is exp(-b times the number of mismatching labels), with repeated observations
retained. It is not a posterior sampler. The published 30,000-step, five-run
subtree-regeneration MH calculation requires an existing general inference route. No
paper-specific MH kernel, beta-integration library, depth cap, whole-model law or posterior
certificate is added here. Posterior results are not reproduced through the existing general
inference routes.

`SOURCES.json` separately pins the final published article and an author revision; the final
article is authoritative. PDFs and unavailable-license software/data remain outside the
repository. The printed first worked prior scalar on p. 118 differs by about a factor 2 from its
displayed beta-factor product; this is recorded as a source discrepancy, without adjusting the
prior. Model-computation checks live in `Tests/Examples/Papers/ConceptModels.lean`. -/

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

-- ANCHOR: rational-rules-prior
ch def grammar {dimension : Nat} ⊢ Measure (Rule dimension) := do
  let disjoin ← uniform
  let conjoin ← uniform
  let features ← Dirichlet.Source.source dimension ⟨(lane : Fin [dimension + 1]) ↦ (1 : ℝ>0)⟩
  let values ← vmap ⟨(lane : Fin [dimension + 1]) ↦ ()⟩ fun (unit : Unit) => uniform
  disjunction disjoin conjoin
    ⟨(lane : Fin [dimension + 1]) ↦ toNNReal (toReal features[lane])⟩ values
-- ANCHOR_END: rational-rules-prior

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

-- ANCHOR: rational-rules-model
ch def model {dimension : Nat} (examples : List ((𝔹^[dimension + 1]) × 𝔹))
    (outlier : ℝ≥0) (query : 𝔹^[dimension + 1]) ⊢ Measure 𝔹 := do
  let rule ← grammar
  score (likelihood rule examples outlier)
  return evaluate rule query
-- ANCHOR_END: rational-rules-model

end Examples.Papers.GoodmanEtAl2008.Model
