module

public import Examples.Papers.Baker2017.Model
public import Examples.Domains.Cognition.Planning.Grid
meta import Examples.Papers.Baker2017.Model
meta import Examples.Domains.Cognition.Planning.Grid

meta import RePPL.Inference.Core.Tactic.Options

/-! # Grid worlds for the Bayesian theory of mind

The model of Baker et al. (2017), and its citation, are in `Model.lean`. This file constructs
coordinate transitions and rewards from grid coordinates, a table of rectangular obstacles and a
table of present goal/reward pairs. Actions are stay, west, east, south, north and eat. A blocked move stays in
place; a legal move fails with the supplied probability. Eat finishes only at a goal. Goal
rewards at the same coordinate add. The published cost vector is [0,1,1,1,1,1]. The finished
state's non-stay actions retain their nominal costs in the released reward matrix; its free stay
action keeps its optimal value zero. `beliefReward` averages world rewards under the actor's
belief.

Coordinates must enumerate the complete rectangular integer lattice once, plus one distinct
finished index. Rectangle origins use one-based coordinates and their sizes give the number of
blocked cells along each axis. Invalid obstacle states cannot be starting or reachable states:
their transition rows are zero here, while the release uses NaN sentinels for their movement
rows. The shared grid operations in `Examples/Domains/Cognition/Planning/Grid.lean` own
rectangle membership and blocked/noisy movement.

`Tests/Examples/Papers/Baker2017/Grid.lean` checks every transition row's mass on a small
synthetic grid, specific blocked/noisy moves, eating, world-averaged rewards and visibility-area
products. These synthetic inputs check model components; they are not the original experiment
stimuli. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Baker2017.Grid

open scoped RePPL
open RePPL.Ch Examples.Domains.Cognition

ch def actions : (ℝ × ℝ)^[6] :=
  [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (0, 0)]

ch def actionCosts : ℝ^[6] := [0, 1, 1, 1, 1, 1]

ch def validCells {s o : Nat} (coordinates : (ℝ × ℝ)^[s])
    (finished : Fin [s]) (size : ℝ × ℝ)
    (obstacles : ((ℝ × ℝ) × (ℝ × ℝ))^[o]) ⊢ 𝔹^[s] :=
  ⟨position ↦
    if position == finished then true
    else Planning.Grid.validCell size obstacles coordinates[position]⟩

ch def goalAt {g : Nat} (goals : ((ℝ × ℝ) × ℝ)^[g]) (point : ℝ × ℝ) ⊢ 𝔹 :=
  ∃ goal, Planning.Grid.samePoint point goals[goal].1

ch def rewardAt {g : Nat} (goals : ((ℝ × ℝ) × ℝ)^[g]) (point : ℝ × ℝ) ⊢ ℝ :=
  ∑ goal, if Planning.Grid.samePoint point goals[goal].1 then goals[goal].2 else 0

-- ANCHOR: grid-dynamics
ch def coordinateTransition {s g : Nat} (coordinates : (ℝ × ℝ)^[s])
    (valid : 𝔹^[s]) (finished : Fin [s])
    (goals : ((ℝ × ℝ) × ℝ)^[g]) (failure : 𝕀)
    ⊢ ((ℝ≥0^[s])^[6])^[s] :=
  ⟨position action ↦
    if action == 5 then
      ⟨next ↦
        if position == finished then
          if next == finished then 1 else 0
        else if valid[position] then
          if goalAt goals coordinates[position] then
            if next == finished then 1 else 0
          else if next == position then 1 else 0
        else 0⟩
    else Planning.Grid.moveWeights coordinates valid finished position
      actions[action] failure⟩

ch def stateReward {s g : Nat} (coordinates : (ℝ × ℝ)^[s])
    (valid : 𝔹^[s]) (finished : Fin [s])
    (goals : ((ℝ × ℝ) × ℝ)^[g]) (costs : ℝ^[6]) ⊢ (ℝ^[6])^[s] :=
  ⟨position action ↦
    -costs[action] +
      (if position == finished then 0
       else if valid[position] && action == 5 then
         rewardAt goals coordinates[position] else 0)⟩

ch def beliefReward {s w : Nat} (rewards : ((ℝ^[6])^[s])^[w])
    (belief : ℝ≥0^[w]) ⊢ (ℝ^[6])^[s] :=
  ⟨position action ↦
    ∑ world, toReal belief[world] * rewards[world, position, action]⟩

-- ANCHOR_END: grid-dynamics

end Examples.Papers.Baker2017.Grid
