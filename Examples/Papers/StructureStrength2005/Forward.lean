module

public import Examples.Domains.Causal.Binary
public import RePPL.Inference.Derive.Command
meta import Examples.Domains.Causal.Binary


/-! # Structure and strength in causal induction

Griffiths and Tenenbaum (2005), *Cognitive Psychology* 51(4), 334–384,
[doi:10.1016/j.cogpsych.2005.05.004](https://doi.org/10.1016/j.cogpsych.2005.05.004). The source
pins and redistribution decisions are in `SOURCES.json`. Both the paper PDF and
publisher-deposited DOI metadata give 334–384; the author index and some later citations give
354–384.

The paper distinguishes evidence that a causal edge exists from the strength of that edge.
Binary models compare a background-only graph with a graph in which the candidate cause also
affects the outcome. Free causal powers have independent uniform priors. The generative
mechanism is noisy-OR; the preventive mechanism is noisy-AND-NOT. The source keeps those
continuous priors, four contingency cells, and both functional forms. Shared models and forward
simulation live in `Examples/Domains/Causal/Binary.lean`, the ordinary Delta-P, causal power,
pCI and chi-square calculations in `Examples/Domains/Causal/Baselines.lean`, and the rate models
in `Examples/Domains/Causal/Rate.lean`. Undefined strength estimates remain undefined. Clients
specialize `Examples.Domains.Causal.Binary.alternative` with the four `Counts` fields and their
generative value directly.

This file asks the existing `derive` route for an exact sampler of a forward simulation: one
pair of causal powers, then 8 cause-present and 8 cause-absent outcomes. These samples
illustrate the model; they are not posterior draws or reproduced support values.

The existing importance template succeeds for a direct source declaration of the scored
continuous model. The current alias/context-substitution spelling leaves density selection open,
and the existing exact Mass request for the null model remains unanswered. Support values,
marginal posteriors and fits therefore remain unreproduced. There is no new parameter
integrator, conjugacy implementation, inference kernel, whole-model law or posterior certificate
here. The paper's exact null normalizer is not replaced by a new Monte Carlo approximation.

Some result comparisons require human data that are still missing. Released support.zip has Buehner–Cheng
aggregate judgments and SEs but no redistribution license; those values stay outside the
repository. The released code also differs from the published power fits at undefined ceiling
cases: code eps-regularization assigns zero, whereas published fits omit them. Both conventions
must remain visible in any future comparison.

The host inputs are in `Tests/Examples/Papers/StructureStrength2005/Inputs.lean`, and the
focused regressions in `Tests/Examples/Papers/StructureStrength2005.lean`. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.StructureStrength2005.Forward

open RePPL.Ch RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Plan
open Examples.Domains.Causal.Binary RePPL.Distributions

-- ANCHOR: causal-forward
ch def model (valence : ℝ) ⊢ Prob (𝕀 × (𝕀 × (ℕ × ℕ))) := do
  let experiment ← forward (present := 8) (absent := 8) (0 < valence)
  return (experiment.1.1, (experiment.1.2,
    (Prelude.Bernoulli.countTrue experiment.2.1, Prelude.Bernoulli.countTrue experiment.2.2)))

request forwardSampler : ExactSampler model := derive
-- ANCHOR_END: causal-forward

end Examples.Papers.StructureStrength2005.Forward
