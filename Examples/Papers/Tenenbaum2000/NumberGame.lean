module

public import Examples.Domains.Cognition.Concepts
public import RePPL.Distributions.Prelude.Bernoulli

meta import RePPL.Inference.Core.Tactic.Options

/-! # Rules and similarity in concept learning

In Joshua B. Tenenbaum's “Rules and similarity in concept learning,” *Advances
in Neural Information Processing Systems* 12 (2000), 59–65, a concept is a
subset of the integers from 1 to 100. A Bernoulli draw chooses between a
mathematical rule and an interval. Rules are equally likely within their
group. Each of the 5,050 inclusive intervals receives an Erlang weight based
on its length. The published settings are `lambda = 0.5` and `scale = 10`.

With strong sampling, each positive example in the extension contributes a
factor equal to the reciprocal of the extension's size. With weak sampling we
check membership alone. `strong` selects the Bayes or SIM likelihood.

Why pass the mathematical rules as an argument? The paper gives a total of
5,083 hypotheses, implying 33 mathematical rules, but leaves their extensions
unspecified. The thesis and the later BBS article give different versions. The
original matrix and human ratings needed for the posterior comparisons are
external to this example. -/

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

end Examples.Papers.Tenenbaum2000.NumberGame
