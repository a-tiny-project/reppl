module

public import Examples.Domains.Cognition.Planning
meta import Examples.Domains.Cognition.Planning

meta import RePPL.Inference.Core.Tactic.Options

/-! # Bayesian theory of mind

Baker, C. L., Jara-Ettinger, J., Saxe, R. and Tenenbaum, J. B. (2017). *Rational quantitative
attribution of beliefs, desires and percepts in human mentalizing*. Nature Human Behaviour 1,
0064. [DOI](https://doi.org/10.1038/s41562-017-0064), [author
copy](https://cscl.yale.edu/docs/2017/Bakeretal2017.pdf), [released code and
data](https://github.com/clbaker/BToM).

This file provides the published Experiment 1 sparse Bellman calculation, a latent
belief/desire/world observation model, and generative actor trajectories with sampled percepts
and Bayesian belief updates. The actor samples an initial percept, then one percept after each
movement. Its belief uses both the movement likelihood and the next percept likelihood.
Subjectively impossible evidence has zero model mass, as in the release's branch exclusion.
Trajectory recursion ends at the supplied terminal predicate. No new horizon or hypothesis
truncation is imposed.

`observedModel` samples each latent action and next position, scores the observed position, and
updates the actor's belief from its movement and percept. It does not take a supplied observer
likelihood table or collapse the hidden actions. `deterministicObservations` constructs
point-mass percept rows for deterministic cases.

The released solver starts V at zero, computes Q from the previous V, and updates V fifty times
at discount .99. Its returned Q therefore uses V after forty-nine updates. `experimentOneQ`
preserves that convention. Planning uses hard-max updates; action selection uses the separately
supplied beta.

`Grid.lean` builds the grid worlds and `Perception.lean` the percept probabilities. This is a
component port, not a completed experimental reproduction. The original scenario loading,
visibility geometry, Freudenthal grid/interpolation for Experiment 1, SARSOP for Experiment 2
and the MotionHeuristic alternative remain open. The `qAt` argument to `agentPath` is the
actor's belief-dependent action-value computation; it must be supplied by those model
components. Supplied author policies are not regenerated RePPL planning results. Posterior
results are not reproduced where the existing general inference routes do not apply.
No custom observer sampler or whole-model certificate is added.

The actor checks in `Tests/Examples/Papers/Baker2017/Model.lean` use the certified source
emissions for initial-percept generation, impossible-evidence mass and movement belief updates.
Runtime checks compare their exact results and retain the fifty-update planner check through
checked Choir execution. These checks do not establish full trajectory execution, observer
posteriors or any published result.

The author PDF SHA-256 is `8d1e5001df65893989a9d8c3fc557380a9eec6b1fc322fd35fe60a8250e7ed0d`.
The read-only source release is pinned at commit `e9ab9c14a23cf2a2e49209ca6b83053be7dc5595`. No
repository-wide redistribution license was found, so its code, human data, input matrices and
policy files are not included here. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Baker2017.Model

open RePPL.Ch Examples.Domains.Cognition

ch def previousUpdates : Count := 49

-- ANCHOR: belief-desire-planning
ch def experimentOneQ {s a k : Nat}
    (nextStates : (((Fin [s])^[k])^[a])^[s])
    (weights : ((ℝ≥0^[k])^[a])^[s]) (reward : (ℝ^[a])^[s])
    ⊢ (ℝ^[a])^[s] :=
  let initial := (⟨state ↦ 0⟩ : ℝ^[s])
  let previous := Planning.sparseIterate nextStates weights reward (99/100)
    initial previousUpdates
  Planning.sparseActionValues nextStates weights reward (99/100) previous

-- ANCHOR_END: belief-desire-planning

ch def deterministicObservations {s w o : Nat}
    (percepts : ((Fin [o])^[s])^[w]) ⊢ ((ℝ≥0^[o])^[s])^[w] :=
  ⟨world position observed ↦
    if percepts[world, position] == observed then 1 else 0⟩

ch def perceptLikelihood {s w o : Nat}
    (observations : ((ℝ≥0^[o])^[s])^[w]) (position : Fin [s])
    (observed : Fin [o]) ⊢ ℝ≥0^[w] :=
  ⟨world ↦ observations[world, position, observed]⟩

ch def movementPerceptLikelihood {s a w o : Nat}
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (position : Fin [s]) (action : Fin [a]) (next : Fin [s])
    (observed : Fin [o]) ⊢ ℝ≥0^[w] :=
  ⟨world ↦
    transition[world, position, action, next] * observations[world, next, observed]⟩

ch def agentUpdate {w : Nat} (belief : ℝ≥0^[w])
    (likelihood : ℝ≥0^[w]) ⊢ Measure (ℝ≥0^[w]) := do
  let weights := Planning.updateWeights belief likelihood
  score (if 0 < sum weights then 1 else 0)
  return Planning.normalizeWeights weights

ch def perceive {s w o : Nat} [NeZero o]
    (observations : ((ℝ≥0^[o])^[s])^[w]) (world : Fin [w])
    (position : Fin [s]) (belief : ℝ≥0^[w]) ⊢ Measure (ℝ≥0^[w]) := do
  let observed ← categorical (observations[world])[position]
  agentUpdate belief (perceptLikelihood observations position observed)

ch def agentPath {s a w o : Nat} [NeZero s] [NeZero a] [NeZero o]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (qAt : (ℝ≥0^[w]) → (Fin [s]) → (ℝ^[a]))
    (allowed : (𝔹^[a])^[s]) (terminal : (Fin [s]) → 𝔹)
    (beta : ℝ≥0) (world : Fin [w]) (initial : Fin [s])
    (belief : ℝ≥0^[w]) ⊢ Measure (List (Fin [s])) := do
  let firstBelief ← perceive observations world initial belief
  fix (initial, firstBelief) fun (state : (Fin [s]) × (ℝ≥0^[w]))
      (again : ((Fin [s]) × (ℝ≥0^[w])) → Thunk (Measure (List (Fin [s])))) => do
    if terminal state.1 then
      lift (pure [state.1])
    else
      let action ← Planning.policy beta (qAt state.2 state.1) allowed[state.1]
      let next ← categorical ((transition[world])[state.1])[action]
      let observed ← categorical (observations[world])[next]
      let updated ← agentUpdate state.2
        (movementPerceptLikelihood transition observations state.1 action next observed)
      let rest ← force (again (next, updated))
      return state.1 :: rest

ch def forwardModel {s a b d w o : Nat}
    [NeZero s] [NeZero a] [NeZero o] [NeZero b] [NeZero d] [NeZero w]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (qAt : ((ℝ≥0^[w]) → (Fin [s]) → (ℝ^[a]))^[d])
    (allowed : (𝔹^[a])^[s]) (terminal : (Fin [s]) → 𝔹)
    (beliefGrid : (ℝ≥0^[w])^[b])
    (beliefPrior : ℝ≥0^[b]) (desirePrior : ℝ≥0^[d]) (worldPrior : ℝ≥0^[w])
    (beta : ℝ≥0) (initial : Fin [s])
    ⊢ Measure (((Fin [b]) × (Fin [d]) × (Fin [w])) × (List (Fin [s]))) := do
  let belief ← categorical beliefPrior
  let desire ← categorical desirePrior
  let world ← categorical worldPrior
  let path ← agentPath transition observations qAt[desire] allowed terminal beta
    world initial beliefGrid[belief]
  return ((belief, desire, world), path)

ch def observedModel {s a b d w o : Nat}
    [NeZero s] [NeZero a] [NeZero o] [NeZero b] [NeZero d] [NeZero w]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (qAt : ((ℝ≥0^[w]) → (Fin [s]) → (ℝ^[a]))^[d])
    (allowed : (𝔹^[a])^[s]) (beliefGrid : (ℝ≥0^[w])^[b])
    (beliefPrior : ℝ≥0^[b]) (desirePrior : ℝ≥0^[d]) (worldPrior : ℝ≥0^[w])
    (beta : ℝ≥0) (initial : Fin [s]) (observedPositions : List (Fin [s]))
    ⊢ Measure (((Fin [b]) × (Fin [d]) × (Fin [w])) × (ℝ≥0^[w])) := do
  let belief ← categorical beliefPrior
  let desire ← categorical desirePrior
  let world ← categorical worldPrior
  let firstBelief ← perceive observations world initial beliefGrid[belief]
  let mut state := (initial, firstBelief)
  for observedPosition in observedPositions do
    let action ← Planning.policy beta (qAt[desire] state.2 state.1) allowed[state.1]
    let next ← categorical ((transition[world])[state.1])[action]
    score (if next == observedPosition then 1 else 0)
    let observed ← categorical (observations[world])[next]
    let updated ← agentUpdate state.2
      (movementPerceptLikelihood transition observations state.1 action next observed)
    state := (next, updated)
  return ((belief, desire, world), state.2)

end Examples.Papers.Baker2017.Model
