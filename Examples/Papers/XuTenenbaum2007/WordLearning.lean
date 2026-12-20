module

public import Examples.Domains.Cognition.Concepts

meta import RePPL.Inference.Core.Tactic.Options

/-! # Word learning as Bayesian inference

Fei Xu and Joshua B. Tenenbaum, [Word learning as Bayesian
inference](https://doi.org/10.1037/0033-295X.114.2.245), *Psychological
Review* 114 (2007), 245–272, model a word's meaning as a node in a taxonomy.

Each node specifies its height, its parent's height, whether it belongs to the
basic level and the objects it contains. Its prior weight is its branch length
multiplied, for a basic-level node, by a bias. The paper compares biases of 1
and 10. The volume for strong sampling is the height plus 0.05.

Supply the taxonomy using the paper's convention for the root. Each parent
must be at least as high as its child and the total prior weight must be
positive. `forward` simulates membership under the prior. `model` scores the
full list of positive examples, including repetitions. Comparing posterior
predictions with the experiments would require the original similarity matrix,
numerical tree and generalization judgments. -/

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

ch def model (nodes : List Node) (bias : ℝ>0) (examples : List ℕ)
    (query : ℕ) ⊢ Measure 𝔹 :=
  Examples.Domains.Cognition.Concepts.model (hypotheses nodes (1/20) bias) examples true query

ch def forward (nodes : List Node) (bias : ℝ>0) (query : ℕ) ⊢ Prob 𝔹 := do
  let candidate ← draw (hypotheses nodes (1/20) bias)
  return contains candidate.2.2 query

end Examples.Papers.XuTenenbaum2007.WordLearning
