module

public import Examples.Domains.Cognition.Concepts
public import RePPL.Distributions.Prelude.Bernoulli

meta import RePPL.Inference.Core.Tactic.Options

/-! # Rules and similarity in concept learning

Joshua B. Tenenbaum, “Rules and similarity in concept learning,” *Advances in Neural Information
Processing Systems 12* (2000), 59–65. This file implements the stated generative family on
integers 1..100: a Bernoulli mixture selects a mathematical rule or an interval, mathematical
hypotheses have uniform group weight, and all 5,050 inclusive intervals receive Erlang length
weights. Strong sampling scores each positive example by inverse extension size; the weak
variant uses consistency alone.

Mathematical candidates are an explicit runtime argument. The paper states 5,083 hypotheses but
does not enumerate the corresponding 33 mathematical extensions. The thesis and BBS 2001 specify
different versions, so neither is silently installed as this paper's original matrix. Published
lambda = .5 and scale = 10 can be supplied without fitting. The `strong` argument switches Bayes
versus SIM likelihoods; MIN and posterior averaging require supported existing inference routes.

Source URLs, hashes and rights are in `SOURCES.json`. Downloaded PDFs stay outside the
repository; no build fetches them. No human-rating matrix is redistributed. The results remain
unreproduced: they require original inputs and support from the general inference routes. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Tenenbaum2000.NumberGame

open RePPL

open RePPL.Ch Examples.Domains.Cognition.Concepts

ch def integers ⊢ List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
   21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
   41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
   61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100]

ch def intervals ⊢ List (ℕ × ℕ) :=
  foldr (fun (lower : ℕ) => fun (rest : List (ℕ × ℕ)) =>
    foldr (fun (upper : ℕ) => fun (tail : List (ℕ × ℕ)) =>
      if lower ≤ upper then (lower, upper) :: tail else tail) rest integers)
    [] integers

ch def intervalWeights (scale : ℝ>0) ⊢ List ℝ≥0 :=
  intervals.map fun bounds =>
    toNNReal (toReal (bounds.2 - bounds.1 + 1) / (scale * scale) *
      toReal (exp (-(toReal (bounds.2 - bounds.1 + 1) / scale)) : ℝ>0))

ch def mathematicalPrior (hypotheses : List Hypothesis) ⊢ List Hypothesis :=
  hypotheses.map fun hypothesis => (1, hypothesis.2)

-- ANCHOR: number-game-model
ch def model (mathematical : List Hypothesis) (examples : List ℕ)
    (mixture : 𝕀) (scale : ℝ>0) (strong : 𝔹) (query : ℕ) ⊢ Measure 𝔹 := do
  let mathematicalGroup ← Distributions.Prelude.Bernoulli.bernoulli mixture
  if mathematicalGroup then
    Examples.Domains.Cognition.Concepts.model (mathematicalPrior mathematical) examples strong query
  else
    let index ← categorical (intervalWeights scale)
    let bounds := lookup intervals (1, 1) index
    let size ← (match toPositive? (toReal (bounds.2 - bounds.1 + 1)) with
      | inl zero => fail
      | inr positive => lift (pure positive))
    score (foldr (fun (point : ℕ) => fun (rest : ℝ≥0) =>
      if bounds.1 ≤ point then
        if point ≤ bounds.2 then
          (if strong then toNNReal (1 / size) else 1) * rest
        else 0
      else 0) 1 examples)
    return if bounds.1 ≤ query then query ≤ bounds.2 else false
-- ANCHOR_END: number-game-model

end Examples.Papers.Tenenbaum2000.NumberGame
