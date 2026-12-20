module

public import Examples.Domains.Cognition.Concepts

meta import RePPL.Inference.Core.Tactic.Options

/-! # Word learning as Bayesian inference

Fei Xu and Joshua B. Tenenbaum, “Word learning as Bayesian inference,” *Psychological Review
114* (2007), 245–272, DOI 10.1037/0033-295X.114.2.245. This file accepts a full runtime
taxonomy: each node carries its height, parent height, basic-level flag and extension. Its prior
weight is the nonnegative branch length, multiplied by a supplied basic-level bias. Its
strong-sampling volume is height + .05. Published bias comparisons use 1 and 10.

Input nodes must have positive total prior weight and parent height at least their own height,
and encode the paper's root convention. The model does not replace heights with object counts or
impose a three-level toy taxonomy. `forward` is prior membership simulation. The scored `model`
conditions on the full supplied list of positive examples, retaining repetitions. No posterior
formula or new inference rule is implemented here.

The original similarity matrix, exact numeric tree and generalization judgments are still
needed. `SOURCES.json` pins a legal lab copy, which is fetched outside builds and not
redistributed. The posterior comparisons remain unreproduced: they require those
original inputs and support from the general inference routes. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.XuTenenbaum2007.WordLearning

open RePPL.Ch RePPL.Ch.Syntax.Type Examples.Domains.Cognition.Concepts

abbrev Node : Ty := ty% (ℝ≥0 × ℝ≥0) × (𝔹 × List ℕ)

ch def hypothesis (node : Node) (epsilon : ℝ>0) (bias : ℝ>0) ⊢ Hypothesis :=
  (toNNReal (toReal node.1.2 - toReal node.1.1) *
      (if node.2.1 then toNNReal (toReal bias) else 1),
    (node.1.1 + epsilon, node.2.2))

ch def hypotheses (nodes : List Node) (epsilon : ℝ>0) (bias : ℝ>0) ⊢ List Hypothesis :=
  nodes.map fun node => hypothesis node epsilon bias

-- ANCHOR: word-learning
ch def model (nodes : List Node) (bias : ℝ>0) (examples : List ℕ)
    (query : ℕ) ⊢ Measure 𝔹 :=
  Examples.Domains.Cognition.Concepts.model (hypotheses nodes (1/20) bias) examples true query

ch def forward (nodes : List Node) (bias : ℝ>0) (query : ℕ) ⊢ Prob 𝔹 := do
  let candidate ← draw (hypotheses nodes (1/20) bias)
  return contains candidate.2.2 query
-- ANCHOR_END: word-learning

end Examples.Papers.XuTenenbaum2007.WordLearning
