module

public import Examples.Domains.Cognition.Planning
meta import Examples.Domains.Cognition.Planning

meta import RePPL.Inference.Core.Tactic.Options

/-! # The naive utility calculus

Jara-Ettinger, J., Gweon, H., Schulz, L. E. and Tenenbaum, J. B. (2016). *The Naïve Utility
Calculus: Computational Principles Underlying Commonsense Psychology*. Trends in Cognitive
Sciences 20(8), 589–604. [DOI](https://doi.org/10.1016/j.tics.2016.05.011), [author
copy](https://cscl.yale.edu/docs/Jara-EttingerGweonShulzTenenbaum_TiCS.pdf).

This file expresses the finite-plan instance of Box 1: plan utility is reward minus cost, plan
choice is Boltzmann with positive noise, and an observation scores the plans compatible with the
observed actions. The prior, plan set, action/outcome counts, noise and compatibility are
explicit model inputs. No original experimental prior is invented.

This is a component port. An arbitrary finite set of plans is not asserted to be the paper's
plan support. The review's adult MDP and spatial/statistical experimental models require their
own faithful source specification and input audit; plan-level softmax does not replace
action-level softmax. Original inputs and result comparisons remain incomplete. Inference uses
existing generic routes unchanged. Results those routes cannot supply remain unreproduced.
There is no paper-specific integration library, sampler or posterior proof.

The author PDF SHA-256 is `32e7b974972026cd92dbdcecd41e1c0f767dbf340ae63727fe40a32be677f923`.
The source review also consulted the 2015/2016 experimental papers, the 2016 MIT thesis and
the MIT-licensed Bishop library without modifying them. A current Bishop map default is not established as the
historical experiment's prior. No paper figure, human data or author implementation is copied
into this directory. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.NaiveUtility2016.Model

open scoped RePPL
open RePPL.Ch Examples.Domains.Cognition

-- ANCHOR: utility-calculus
ch def utilities {p t r : Nat} (costs : ℝ≥0^[t]) (rewards : ℝ≥0^[r])
    (actionCounts : (ℝ≥0^[t])^[p]) (outcomeCounts : (ℝ≥0^[r])^[p])
    ⊢ ℝ^[p] :=
  ⟨plan ↦
    (∑ outcome, toReal rewards[outcome] * toReal outcomeCounts[plan, outcome]) -
    (∑ terrain, toReal costs[terrain] * toReal actionCounts[plan, terrain])⟩

ch def selectedPlan {p : Nat} [NeZero p] (noise : ℝ>0)
    (utility : ℝ^[p]) ⊢ Prob (Fin [p]) :=
  Planning.policy (toNNReal (1 / noise)) utility
    (tabulate fun (plan : Fin [p]) => true)

ch def model {p t r : Nat} [NeZero p]
    (prior : Thunk (Prob ((ℝ≥0^[t]) × (ℝ≥0^[r]))))
    (noise : ℝ>0) (actionCounts : (ℝ≥0^[t])^[p])
    (outcomeCounts : (ℝ≥0^[r])^[p]) (compatible : 𝔹^[p])
    ⊢ Measure ((ℝ≥0^[t]) × (ℝ≥0^[r])) := do
  let parameters ← force prior
  let plan ← selectedPlan noise
    (utilities parameters.1 parameters.2 actionCounts outcomeCounts)
  score (if compatible[plan] then 1 else 0)
  return parameters
-- ANCHOR_END: utility-calculus

end Examples.Papers.NaiveUtility2016.Model
