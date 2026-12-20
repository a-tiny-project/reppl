module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Runtime.Call
meta import RePPL.Ch.Surface.Notation

@[expose] public section

namespace Examples.Domains.Cognition.Concepts

open scoped RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type

abbrev Hypothesis : Ty := ty% ℝ≥0 × (ℝ>0 × List ℕ)

ch def contains (extension : List ℕ) (point : ℕ) ⊢ 𝔹 :=
  foldr (fun (member : ℕ) => fun (found : 𝔹) =>
    if member == point then true else found) false extension

ch def likelihood (extension : List ℕ) (volume : ℝ>0)
    (observations : List ℕ) (strong : 𝔹) ⊢ ℝ≥0 :=
  foldr (fun (point : ℕ) => fun (rest : ℝ≥0) =>
    if contains extension point then
      (if strong then toNNReal (1 / volume) else 1) * rest
    else 0) 1 observations

ch def priorWeights (hypotheses : List Hypothesis) ⊢ List ℝ≥0 :=
  hypotheses.map fun hypothesis => hypothesis.1

ch def lookup {element : Ty} (items : List element) (fallback : element) (index : ℕ) ⊢ element :=
  let count := items.length
  (foldr (fun (item : element) => fun (rest : ℕ × element) =>
    (rest.1 - 1, if rest.1 - 1 == index then item else rest.2))
      ((count, fallback) : ℕ × element) items).2

ch def selected (hypotheses : List Hypothesis) (index : ℕ) ⊢ Hypothesis :=
  lookup hypotheses (0, (1, ([] : List ℕ))) index

ch def draw (hypotheses : List Hypothesis) ⊢ Prob Hypothesis := do
  let index ← categorical (priorWeights hypotheses)
  return selected hypotheses index

ch def model (hypotheses : List Hypothesis) (observations : List ℕ)
    (strong : 𝔹) (query : ℕ) ⊢ Measure 𝔹 := do
  let total := ∑ hypothesis ∈ hypotheses, hypothesis.1
  score (if 0 < toReal total then 1 else 0)
  let hypothesis ← draw hypotheses
  score (likelihood hypothesis.2.2 hypothesis.2.1 observations strong)
  return contains hypothesis.2.2 query

end Examples.Domains.Cognition.Concepts
