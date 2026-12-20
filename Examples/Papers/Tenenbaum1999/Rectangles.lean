module

public import Examples.Domains.Cognition.Intervals

meta import RePPL.Inference.Core.Tactic.Options

/-! # Learning rectangles from positive examples

Joshua B. Tenenbaum, “Bayesian modeling of human concept learning,” *Advances
in Neural Information Processing Systems* 11 (1999), 59–65, considers
generalization from points sampled inside an unknown rectangle.

Given a lower corner and positive side lengths we can evaluate the density and
likelihood on the continuous space of rectangles. The location prior is
improper. To sample from the posterior we would need to represent that source
measure and account for it in inference. The example stops at evaluating the
model at a supplied rectangle. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Tenenbaum1999.Rectangles

open RePPL.Ch Examples.Domains.Cognition

ch def likelihood (minimum : ℝ × ℝ) (size : ℝ>0 × ℝ>0)
    (observations : List (ℝ × ℝ)) (strong : 𝔹) ⊢ ℝ≥0 :=
  foldr (fun (point : ℝ × ℝ) => fun (rest : ℝ≥0) =>
    if Intervals.includes minimum.1 size.1 point.1 then
      if Intervals.includes minimum.2 size.2 point.2 then
        (if strong then toNNReal (1 / (size.1 * size.2)) else 1) * rest
      else 0
    else 0) 1 observations

ch def density (minimum : ℝ × ℝ) (size : ℝ>0 × ℝ>0)
    (observations : List (ℝ × ℝ)) (scale : ℝ>0 × ℝ>0)
    (prior : ℕ) (strong : 𝔹) ⊢ ℝ≥0 :=
  Intervals.sizePrior size.1 scale.1 prior * Intervals.sizePrior size.2 scale.2 prior *
    likelihood minimum size observations strong

end Examples.Papers.Tenenbaum1999.Rectangles
