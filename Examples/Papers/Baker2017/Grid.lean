module

public import Examples.Papers.Baker2017.Model
public import Examples.Domains.Cognition.Planning.Grid
meta import Examples.Papers.Baker2017.Model
meta import Examples.Domains.Cognition.Planning.Grid

meta import RePPL.Inference.Core.Tactic.Options

/-! # Grid worlds for the Bayesian theory of mind

How does the actor in `Examples.Papers.Baker2017.Model` move through a world?
A state is a grid position or a separate final state. At each position the
actor can stay, move west, east, south or north, or eat. A blocked move leaves
the actor in place. An unobstructed move can fail with the supplied
probability. Eating ends the trajectory only at a goal.

Staying is free. Every other action costs one, including in the final state,
where staying keeps the optimal value at zero. Rewards at coincident goals
add. `beliefReward` averages rewards over the actor's beliefs about which
world it occupies.

Enumerate each point of the rectangular integer lattice once and give the
final state a distinct index. Obstacle origins use one-based coordinates and
their sizes count cells along each axis. Exclude obstacles from the initial
and reachable states. Our transition rows for these invalid states are zero.
The authors' code uses NaN for their movement rows.

`Examples.Domains.Cognition.Planning.Grid` supplies rectangle membership and
movement with obstacles and noise. -/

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

end Examples.Papers.Baker2017.Grid
