module

public import Examples.Domains.Cognition.Planning
meta import Examples.Domains.Cognition.Planning

meta import RePPL.Inference.Core.Tactic.Options

/-! # Action understanding as inverse planning

Baker, C. L., Saxe, R. and Tenenbaum, J. B. (2009). *Action understanding as inverse planning*.
Cognition 113(3), 329–349. [DOI](https://doi.org/10.1016/j.cognition.2009.07.005), [MIT author
manuscript](https://hdl.handle.net/1721.1/60852), [separate
appendix](https://ars.els-cdn.com/content/image/1-s2.0-S0010027709001607-mmc1.pdf).

This file contains source components for a fixed goal (M1), changing goals (M2), the
last-movement heuristic, the general geometric subgoal prior, the experimental zero/one-subgoal
prior and fixed-length trajectory simulation. M2 draws the latent goal chain explicitly. Its
returned goals and trajectories are in chronological order. Retrospective queries must use an
existing general inference route on that source, not a custom forward-backward implementation.

The actor's computation is in `Examples/Domains/Cognition/Planning.lean`. The appendix uses
Boltzmann-weighted Bellman updates; replacing those with hard-max updates changes the actor
model. The general M3 prior and the experimental restriction are separate declarations. No
cutoff is added to the general geometric model.

These components are not a completed reproduction. Original maze/path and participant files, the
solver stopping configuration, complex-goal trajectory assembly and the published result
comparisons remain open. Inference results remain unreproduced where the existing general
routes cannot supply them. No paper statistic or figure is claimed reproduced, and there is no
compiled paper widget yet.

Source pins: author manuscript SHA-256
`ec2d3acfe289084329b8d20a93233071a4f5cd50b0c495c0e9503770fcfd830f`; appendix SHA-256
`91efe83f31e9c78e7d4353387f1ffbc69cea133db0bd44d23b15c77fabec59b3`. Only original RePPL source
is included here. Paper figures and human observations are not embedded in these source files. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Baker2009.Model

open RePPL.Ch Examples.Domains.Cognition

-- ANCHOR: inverse-planning
ch def m1 {g : Nat} [NeZero g] (theta : ℝ≥0^[g])
    (emissions : List (ℝ≥0^[g])) ⊢ Measure (Fin [g]) := do
  let goal ← categorical theta
  for likelihood in emissions do
    score likelihood[goal]
  return goal

ch def nextGoal {g : Nat} [NeZero g] (theta : ℝ≥0^[g]) (gamma : 𝕀)
    (previous : Fin [g]) ⊢ Prob (Fin [g]) := do
  let draw ← uniform
  if draw < gamma then categorical theta else pure previous

ch def m2 {g : Nat} [NeZero g] (theta : ℝ≥0^[g]) (gamma : 𝕀)
    (emissions : List (ℝ≥0^[g])) ⊢ Measure (List (Fin [g])) := do
  let initial ← categorical theta
  let mut state := (initial, (false, ([] : List (Fin [g]))))
  for likelihood in emissions do
    let goal ← (if state.2.1 then nextGoal theta gamma state.1 else pure state.1)
    score likelihood[goal]
    state := (goal, (true, goal :: state.2.2))
  return Planning.reverseIndices state.2.2

ch def heuristic {g : Nat} [NeZero g] (theta : ℝ≥0^[g])
    (lastEmission : ℝ≥0^[g]) ⊢ Measure (Fin [g]) :=
  Planning.posterior theta lastEmission
-- ANCHOR_END: inverse-planning

ch def complexGoal {g : Nat} [NeZero g] (kappa : 𝕀)
    (theta : ℝ≥0^[g]) ⊢ Measure (List (Fin [g])) := do
  let draw ← uniform
  let more := draw < kappa
  let goal ← categorical theta
  if more then
    let rest ← complexGoal kappa theta
    return goal :: rest
  else
    lift (pure [goal])

ch def experimentalGoal {g : Nat} [NeZero g] (kappa : 𝕀)
    (theta : ℝ≥0^[g]) ⊢ Prob (List (Fin [g])) := do
  let draw ← uniform
  let goal ← categorical theta
  if draw < kappa then
    let subgoal ← categorical theta
    return [subgoal, goal]
  else
    return [goal]

ch def trajectory {s a g : Nat} [NeZero s] [NeZero a]
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (q : ((ℝ^[a])^[s])^[g]) (allowed : (𝔹^[a])^[s])
    (beta : ℝ≥0) (goal : Fin [g]) (initial : Fin [s])
    (steps : Count) ⊢ Prob (List (Fin [s])) := do
  let mut state := (initial, [initial])
  for step in steps do
    let next ← Planning.act transition q[goal] allowed beta state.1
    state := (next, next :: state.2)
  return Planning.reverseIndices state.2

end Examples.Papers.Baker2009.Model
