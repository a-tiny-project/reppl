module

public import Examples.Domains.Causal.Binary
public import RePPL.Inference.Derive.Command
meta import Examples.Domains.Causal.Binary


/-! # Structure and strength in causal induction

Is a cause present? If so, how strong is it? Griffiths and Tenenbaum
distinguish these questions in [Structure and strength in causal
induction](https://doi.org/10.1016/j.cogpsych.2005.05.004), *Cognitive
Psychology* 51(4) (2005), 334–384.

We compare a graph with a background cause alone to a graph in which the
candidate cause also affects the outcome. The free causal powers have
independent uniform priors. A generative cause acts by noisy-OR and a
preventive cause by noisy-AND-NOT. The model scores the four cells of a
contingency table.

`forwardSampler` draws one pair of causal powers and simulates eight outcomes
with the cause present and eight with it absent. We return the powers and the
two counts of positive outcomes. These are draws from the prior predictive
distribution. Computing posterior strengths and evidence for the edge would
also require integration over the powers and the normalizing constant of the
background model.

`Examples.Domains.Causal.Binary` defines the shared models. `Baselines` gives
the ΔP, causal power, pCI and chi-square calculations, and `Rate` gives the
rate models. We leave undefined strength estimates undefined. At ceiling the
authors' code regularizes by epsilon and assigns zero, while the published
power fits omit those cases. The human judgments and standard errors in
`support.zip` are external to the example. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.StructureStrength2005.Forward

open RePPL.Ch RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Plan
open Examples.Domains.Causal.Binary RePPL.Distributions

ch def model (valence : ℝ) ⊢ Prob (𝕀 × (𝕀 × (ℕ × ℕ))) := do
  let experiment ← forward (present := 8) (absent := 8) (0 < valence)
  return (experiment.1.1, (experiment.1.2,
    (Prelude.Bernoulli.countTrue experiment.2.1, Prelude.Bernoulli.countTrue experiment.2.2)))

request forwardSampler : ExactSampler model := derive

end Examples.Papers.StructureStrength2005.Forward
