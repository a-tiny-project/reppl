module

public import Examples.Domains.Cognition.Intervals

meta import RePPL.Inference.Core.Tactic.Options

/-! # Rectangles

Joshua B. Tenenbaum, “Bayesian modeling of human concept learning,” *Advances in Neural
Information Processing Systems 11* (1999), 59–65, studies generalization from positive examples
in a continuous rectangle space. This file implements its original density and likelihood at
supplied lower corners and positive side lengths. It provides no bounded-grid approximation or
data-conditioned proposal. The improper location prior requires a general source-measure route
before this is a complete generative model.

`SOURCES.json` pins legal public copies and their rights. PDFs remain outside the repository and
are fetched manually from the recorded URLs, outside every build. Posterior figure comparisons
await the original matrices and unchanged general inference rules; no whole-model proof or
paper-specific sampler is supplied. Model-computation checks live in
`Tests/Examples/Papers/ConceptModels.lean`. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Tenenbaum1999.Rectangles

open RePPL.Ch Examples.Domains.Cognition

-- ANCHOR: rectangle-density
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
-- ANCHOR_END: rectangle-density

end Examples.Papers.Tenenbaum1999.Rectangles
