module

public import Examples.Domains.Cognition.Planning
meta import Examples.Domains.Cognition.Planning

@[expose] public section

set_option autoImplicit false

namespace Examples.Domains.Cognition.Planning.POMDP

open scoped RePPL
open RePPL.Ch Examples.Domains.Cognition

/-- Linear-in-belief QMDP action values at a single state from per-world Q-tables. -/
ch def qmdpValues {s a w : Nat} (qTables : ((ℝ^[a])^[s])^[w])
    (belief : ℝ≥0^[w]) (state : Fin [s]) ⊢ ℝ^[a] :=
  ⟨action ↦ ∑ world, toReal belief[world] * qTables[world, state, action]⟩

/-- Per-world hard-max value iteration yielding one action-value table per world. -/
ch def worldQTables {s a w : Nat}
    (transitions : (((ℝ≥0^[s])^[a])^[s])^[w])
    (rewards : ((ℝ^[a])^[s])^[w]) (discount : 𝕀) (steps : Count)
    ⊢ ((ℝ^[a])^[s])^[w] :=
  ⟨world ↦
    let initial : ℝ^[s] := ⟨state ↦ 0⟩
    let values := Planning.iterate transitions[world] rewards[world] discount initial steps
    Planning.actionValues transitions[world] rewards[world] discount values⟩

/-- Per-world Boltzmann-Bellman value iteration yielding one action-value table per world. -/
ch def worldBoltzmannQTables {s a w : Nat}
    (transitions : (((ℝ≥0^[s])^[a])^[s])^[w])
    (rewards : ((ℝ^[a])^[s])^[w]) (discount : 𝕀) (beta : ℝ≥0)
    (allowed : (𝔹^[a])^[s]) (steps : Count) ⊢ ((ℝ^[a])^[s])^[w] :=
  ⟨world ↦
    let initial : ℝ^[s] := ⟨state ↦ 0⟩
    let values := Planning.boltzmannIterate transitions[world] rewards[world] discount
      beta allowed initial steps
    Planning.actionValues transitions[world] rewards[world] discount values⟩

/-- Checked Bayesian belief update with impossible-evidence exclusion. -/
ch def beliefStep {w : Nat} (belief : ℝ≥0^[w]) (likelihood : ℝ≥0^[w])
    ⊢ Measure (ℝ≥0^[w]) := do
  let weights := Planning.updateWeights belief likelihood
  score (if 0 < sum weights then 1 else 0)
  return Planning.normalizeWeights weights

/-- General first-order POMDP observer scoring observed position transitions directly
by `transition[world, pos, action, observedPosition]` (exact measure equivalent to
sampling `next` and scoring `next == observedPosition`, without zero-weight state branching). -/
ch def observedTrajectoryQMDP {s a b d w o : Nat}
    [NeZero s] [NeZero a] [NeZero o] [NeZero b] [NeZero d] [NeZero w]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (qTables : (((ℝ^[a])^[s])^[w])^[d])
    (allowed : (𝔹^[a])^[s]) (beliefGrid : (ℝ≥0^[w])^[b])
    (beliefPrior : ℝ≥0^[b]) (desirePrior : ℝ≥0^[d]) (worldPrior : ℝ≥0^[w])
    (beta : ℝ≥0) (initial : Fin [s]) (observedPositions : List (Fin [s]))
    ⊢ Measure (((Fin [b]) × (Fin [d]) × (Fin [w])) × (ℝ≥0^[w])) := do
  let belief ← categorical beliefPrior
  let desire ← categorical desirePrior
  let world ← categorical worldPrior
  let obs0 ← categorical (observations[world])[initial]
  let firstBelief ← beliefStep beliefGrid[belief]
    ⟨wIdx ↦ observations[wIdx, initial, obs0]⟩
  let mut state := (initial, firstBelief)
  for observedPosition in observedPositions do
    let action ← Planning.policy beta
      (qmdpValues qTables[desire] state.2 state.1) allowed[state.1]
    score transition[world, state.1, action, observedPosition]
    let observed ← categorical (observations[world])[observedPosition]
    let updated ← beliefStep state.2
      ⟨wIdx ↦ transition[wIdx, state.1, action, observedPosition] *
        observations[wIdx, observedPosition, observed]⟩
    state := (observedPosition, updated)
  return ((belief, desire, world), state.2)

/-- Observer belief update over latent agent types from an observed move and per-type move policies. -/
ch def rationalTypeUpdate {t a : Nat} (prior : ℝ≥0^[t])
    (typeMoveProbs : (ℝ≥0^[a])^[t]) (move : Fin [a]) ⊢ ℝ≥0^[t] :=
  Planning.beliefUpdate prior ⟨agentType ↦ typeMoveProbs[agentType, move]⟩

/-- Expected action values over a discrete latent-state belief distribution. -/
ch def expectedActionValues {w a : Nat} (stateActionValues : (ℝ^[a])^[w])
    (belief : ℝ≥0^[w]) ⊢ ℝ^[a] :=
  ⟨action ↦ ∑ world, toReal belief[world] * stateActionValues[world, action]⟩

end Examples.Domains.Cognition.Planning.POMDP
