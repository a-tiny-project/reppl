module

public import RePPL
public import RePPL.Ch.Surface.Derived.Normalize
public import RePPL.Inference.Exact.Inner
public import Examples.Papers.Baker2017.Model
public import Examples.Domains.Cognition.Planning.POMDP
meta import RePPL
meta import RePPL.Inference.Exact.Inner
meta import Examples.Papers.Baker2017.Model
meta import Examples.Domains.Cognition.Planning.POMDP
meta import RePPL.Inference.Core.Tactic.Options

/-! # Checked observer inference for Baker et al. (2017)

First-order QMDP and value-iteration observer wrappers over `Baker2017.Model.observedModel`
and `Planning.POMDP.observedTrajectoryQMDP`, together with a four-state food-truck
false-belief instance derived through RePPL's production inference rules (`Mass`,
`Integral`, `NormalizedSampler`, and `WeightedSampler`).

Positions are `0` (occluded origin), `1` (vantage seeing the north spot), `2` (north spot,
holding Korean in world `0` or Lebanese in world `1`), and `3` (south spot, always Mexican).
Actions are `0` (stay/eat), `1` (move north), and `2` (move south). Desires `0`, `1`, `2`
prefer Korean, Lebanese, and Mexican respectively. On the turnaround trajectory `[1, 3]` in
world `1`, the observer jointly attributes an initial false belief (`believes Korean`) and
Korean desire even though the actor finishes at the south Mexican spot. -/

set_option autoImplicit false
set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Baker2017.Observer

open scoped RePPL
open RePPL RePPL.Ch Examples.Domains.Cognition Examples.Papers.Baker2017.Model

/-- First-order QMDP observer directly instantiating `Baker2017.Model.observedModel`. -/
ch def observedQMDP {s a b d w o : Nat}
    [NeZero s] [NeZero a] [NeZero o] [NeZero b] [NeZero d] [NeZero w]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (qTables : (((ℝ^[a])^[s])^[w])^[d])
    (allowed : (𝔹^[a])^[s]) (beliefGrid : (ℝ≥0^[w])^[b])
    (beliefPrior : ℝ≥0^[b]) (desirePrior : ℝ≥0^[d]) (worldPrior : ℝ≥0^[w])
    (beta : ℝ≥0) (initial : Fin [s]) (observedPositions : List (Fin [s]))
    ⊢ Measure (((Fin [b]) × (Fin [d]) × (Fin [w])) × (ℝ≥0^[w])) :=
  observedModel transition observations
    ⟨desire ↦ fun (belief : ℝ≥0^[w]) (state : Fin [s]) =>
      Planning.POMDP.qmdpValues qTables[desire] belief state⟩
    allowed beliefGrid beliefPrior desirePrior worldPrior beta initial observedPositions

/-- First-order observer that solves per-world MDPs by Bellman value iteration inside λCh. -/
ch def observedSolved {s a b d w o : Nat}
    [NeZero s] [NeZero a] [NeZero o] [NeZero b] [NeZero d] [NeZero w]
    (transition : (((ℝ≥0^[s])^[a])^[s])^[w])
    (observations : ((ℝ≥0^[o])^[s])^[w])
    (rewards : (((ℝ^[a])^[s])^[w])^[d])
    (discount : 𝕀) (planningSteps : Count)
    (allowed : (𝔹^[a])^[s]) (beliefGrid : (ℝ≥0^[w])^[b])
    (beliefPrior : ℝ≥0^[b]) (desirePrior : ℝ≥0^[d]) (worldPrior : ℝ≥0^[w])
    (beta : ℝ≥0) (initial : Fin [s]) (observedPositions : List (Fin [s]))
    ⊢ Measure (((Fin [b]) × (Fin [d]) × (Fin [w])) × (ℝ≥0^[w])) := do
  let qTables := ⟨desire ↦
    Planning.POMDP.worldQTables transition rewards[desire] discount planningSteps⟩
  Planning.POMDP.observedTrajectoryQMDP transition observations qTables
    allowed beliefGrid beliefPrior desirePrior worldPrior beta initial observedPositions

ch def foodTruckSingleTransition : ((ℝ≥0^[4])^[3])^[4] :=
  [ [[1, 0, 0, 0], [1/10, 9/10, 0, 0], [1/10, 0, 0, 9/10]],
    [[0, 1, 0, 0], [0, 1/10, 9/10, 0], [0, 1/10, 0, 9/10]],
    [[0, 0, 1, 0], [0, 0, 1, 0], [0, 9/10, 1/10, 0]],
    [[0, 0, 0, 1], [0, 9/10, 0, 1/10], [0, 0, 0, 1]] ]

ch def foodTruckTransitions : (((ℝ≥0^[4])^[3])^[4])^[2] :=
  [foodTruckSingleTransition, foodTruckSingleTransition]

ch def foodTruckObservations : ((ℝ≥0^[2])^[4])^[2] :=
  [ [[1, 0], [19/20, 1/20], [19/20, 1/20], [1, 0]],
    [[1, 0], [1/20, 19/20], [1/20, 19/20], [1, 0]] ]

ch def foodTruckAllowed : (𝔹^[3])^[4] :=
  [[true, true, true], [true, true, true], [true, true, true], [true, true, true]]

ch def foodTruckBeliefGrid : (ℝ≥0^[2])^[3] :=
  [[4/5, 1/5], [1/2, 1/2], [1/5, 4/5]]

ch def foodTruckBeliefPrior : ℝ≥0^[3] := [1/3, 1/3, 1/3]

ch def foodTruckDesirePrior : ℝ≥0^[3] := [1/3, 1/3, 1/3]

ch def foodTruckWorldReward (northReward southReward : ℝ) ⊢ (ℝ^[3])^[4] :=
  [ [-1, -1, -1],
    [-1, -1, -1],
    [northReward, -1, -1],
    [southReward, -1, -1] ]

ch def foodTruckRewards : (((ℝ^[3])^[4])^[2])^[3] :=
  [ [foodTruckWorldReward 10 6, foodTruckWorldReward 1 6],
    [foodTruckWorldReward 1 6, foodTruckWorldReward 10 6],
    [foodTruckWorldReward 3 10, foodTruckWorldReward 3 10] ]

ch def foodTruckDiscount : 𝕀 := 9/10

ch def foodTruckPlanningSteps : Count := 6

ch def foodTruckQTables : (((ℝ^[3])^[4])^[2])^[3] :=
  ⟨desire ↦
    Planning.POMDP.worldQTables foodTruckTransitions foodTruckRewards[desire]
      foodTruckDiscount foodTruckPlanningSteps⟩

/-- Food-truck BToM observer scoring observed position transitions directly. -/
ch def foodTruckObserver (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure (((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) :=
  Planning.POMDP.observedTrajectoryQMDP foodTruckTransitions foodTruckObservations qTables
    foodTruckAllowed foodTruckBeliefGrid foodTruckBeliefPrior foodTruckDesirePrior
    worldPrior beta 0 observedPositions

/-- Food-truck BToM observer calling `Baker2017.Model.observedModel` verbatim. -/
ch def foodTruckDirectObserved (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure (((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) :=
  observedQMDP foodTruckTransitions foodTruckObservations qTables
    foodTruckAllowed foodTruckBeliefGrid foodTruckBeliefPrior foodTruckDesirePrior
    worldPrior beta 0 observedPositions

/-- Food-truck BToM observer running Bellman value iteration inside the model. -/
ch def foodTruckSolvedObserver (rewards : (((ℝ^[3])^[4])^[2])^[3])
    (planningSteps : Count) (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure (((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) :=
  observedSolved foodTruckTransitions foodTruckObservations rewards
    foodTruckDiscount planningSteps
    foodTruckAllowed foodTruckBeliefGrid foodTruckBeliefPrior foodTruckDesirePrior
    worldPrior beta 0 observedPositions

ch def desireIndicator0 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.2.1 == 0 then 1 else 0

ch def desireIndicator1 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.2.1 == 1 then 1 else 0

ch def desireIndicator2 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.2.1 == 2 then 1 else 0

ch def beliefIndicator0 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.1 == 0 then 1 else 0

ch def beliefIndicator1 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.1 == 1 then 1 else 0

ch def beliefIndicator2 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.1 == 2 then 1 else 0

ch def worldIndicator0 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  if answer.1.2.2 == 0 then 1 else 0

ch def finalBeliefWorld0 (answer : ((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) ⊢ ℝ≥0 :=
  answer.2[0]

/-- Discrete mental-state marginal `(initialBelief, desire, world)` of the food-truck observer. -/
ch def foodTruckMentalState (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure ((Fin [3]) × (Fin [3]) × (Fin [2])) := do
  let answer ← foodTruckObserver qTables beta worldPrior observedPositions
  return answer.1

request foodTruckEvidence : Mass foodTruckObserver := derive
request foodTruckDesire0 : Integral foodTruckObserver desireIndicator0 := derive
request foodTruckDesire1 : Integral foodTruckObserver desireIndicator1 := derive
request foodTruckDesire2 : Integral foodTruckObserver desireIndicator2 := derive
request foodTruckBelief0 : Integral foodTruckObserver beliefIndicator0 := derive
request foodTruckBelief1 : Integral foodTruckObserver beliefIndicator1 := derive
request foodTruckBelief2 : Integral foodTruckObserver beliefIndicator2 := derive
request foodTruckWorld0 : Integral foodTruckObserver worldIndicator0 := derive
request foodTruckFinalBelief0 : Integral foodTruckObserver finalBeliefWorld0 := derive
request foodTruckPosteriorSampler : NormalizedSampler foodTruckMentalState := derive
request foodTruckWeighted : WeightedSampler foodTruckMentalState := derive
request foodTruckPopulation : WeightedSampler foodTruckMentalState (count := 32) := derive

request foodTruckDirectEvidence : Mass foodTruckDirectObserved := derive
request foodTruckDirectDesire2 : Integral foodTruckDirectObserved desireIndicator2 := derive

request foodTruckSolvedEvidence : Mass foodTruckSolvedObserver := derive
request foodTruckSolvedDesire0 : Integral foodTruckSolvedObserver desireIndicator0 := derive
request foodTruckSolvedBelief0 : Integral foodTruckSolvedObserver beliefIndicator0 := derive

/-- Inner rational actor's one-step next-position distribution expressed as a
promoted normalized Boltzmann planner whose positivity receipt is derived
automatically by RePPL's nested `prob` rule. -/
ch def foodTruckActorStep (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (desire : Fin [3]) (world : Fin [2])
    (pos : Fin [4]) (belief : ℝ≥0^[2]) ⊢ Prob (Fin [4]) :=
  promote (normalizeOk (do
    let action ← categorical ([1, 1, 1] : ℝ≥0^[3])
    let weights := Planning.softmaxWeights beta
      (Planning.POMDP.qmdpValues qTables[desire] belief pos) foodTruckAllowed[pos]
    score weights[action]
    categorical ((foodTruckTransitions[world])[pos])[action]))

/-- Nested-`prob` Baker et al. (2017) BToM observer conditioning on each observed
step directly through bare `prob (foodTruckActorStep ...) observedPosition`. -/
ch def foodTruckNestedObserver (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure (((Fin [3]) × (Fin [3]) × (Fin [2])) × (ℝ≥0^[2])) := do
  let beliefIdx ← categorical foodTruckBeliefPrior
  let desire ← categorical foodTruckDesirePrior
  let world ← categorical worldPrior
  let firstBelief ← perceive foodTruckObservations world 0 foodTruckBeliefGrid[beliefIdx]
  let mut state := ((0 : Fin [4]), firstBelief)
  for observedPosition in observedPositions do
    score (prob (foodTruckActorStep qTables beta desire world state.1 state.2) observedPosition)
    let updated ← perceive foodTruckObservations world observedPosition state.2
    state := (observedPosition, updated)
  return ((beliefIdx, desire, world), state.2)

/-- Discrete mental-state marginal of the nested-`prob` food-truck observer. -/
ch def foodTruckNestedMentalState (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4]))
    ⊢ Measure ((Fin [3]) × (Fin [3]) × (Fin [2])) := do
  let answer ← foodTruckNestedObserver qTables beta worldPrior observedPositions
  return answer.1

ch def mentalDesire0 (state : (Fin [3]) × (Fin [3]) × (Fin [2])) ⊢ ℝ≥0 :=
  if state.2.1 == 0 then 1 else 0

ch def mentalDesire2 (state : (Fin [3]) × (Fin [3]) × (Fin [2])) ⊢ ℝ≥0 :=
  if state.2.1 == 2 then 1 else 0

ch def mentalBelief0 (state : (Fin [3]) × (Fin [3]) × (Fin [2])) ⊢ ℝ≥0 :=
  if state.1 == 0 then 1 else 0

/-- Parameterized `Mass` query for the nested-`prob` observer (`0`: evidence,
`1`: Korean desire, `2`: Mexican desire, `3`: initial Korean belief). -/
ch def foodTruckNestedQuery (qTables : (((ℝ^[3])^[4])^[2])^[3])
    (beta : ℝ≥0) (worldPrior : ℝ≥0^[2])
    (observedPositions : List (Fin [4])) (queryIdx : Fin [4])
    ⊢ Measure Unit := do
  let answer ← foodTruckNestedObserver qTables beta worldPrior observedPositions
  let w : ℝ≥0 :=
    if queryIdx == 0 then 1
    else if queryIdx == 1 then (if answer.1.2.1 == 0 then 1 else 0)
    else if queryIdx == 2 then (if answer.1.2.1 == 2 then 1 else 0)
    else (if answer.1.1 == 0 then 1 else 0)
  score w

request foodTruckNestedEvidence : Mass foodTruckNestedObserver := derive
request foodTruckNestedQueryMass : Mass foodTruckNestedQuery := derive
request foodTruckNestedDesire0 : Integral foodTruckNestedMentalState mentalDesire0 := derive
request foodTruckNestedDesire2 : Integral foodTruckNestedMentalState mentalDesire2 := derive
request foodTruckNestedBelief0 : Integral foodTruckNestedMentalState mentalBelief0 := derive
request foodTruckNestedPosterior : NormalizedSampler foodTruckNestedMentalState := derive

end Examples.Papers.Baker2017.Observer
