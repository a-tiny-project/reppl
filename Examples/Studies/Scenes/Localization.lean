module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Localization

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population

abbrev Vector : Ty := ty% ℝ × ℝ
abbrev Wall : Ty := ty% Vector × Vector
abbrev Room : Ty := ty% {width : ℝ>0, height : ℝ>0, walls : List Wall}
abbrev Pose : Ty := ty% {x : ℝ, y : ℝ, heading : ℝ}

ch def segments (room : Room) : List Wall :=
  let w := toReal room.width
  let h := toReal room.height
  [((0, 0), (w, 0)), ((w, 0), (w, h)), ((w, h), (0, h)), ((0, h), (0, 0))] ++ room.walls

ch def cross (a b : Vector) : ℝ := a.1 * b.2 - a.2 * b.1

ch def intersect (origin direction : Vector) (wall : Wall) (limit : ℝ) : ℝ :=
  let edge := (wall.2.1 - wall.1.1, wall.2.2 - wall.1.2)
  let start := (wall.1.1 - origin.1, wall.1.2 - origin.2)
  match toNonzero? (cross direction edge) with
  | none => limit
  | some det =>
    let t := cross start edge / det
    let s := cross start direction / det
    if 0 ≤ t && t < limit && 0 ≤ s && s ≤ 1 then t else limit

ch def distance (walls : List Wall) (pose : Pose) (bearing : ℝ) : ℝ :=
  let angle := pose.heading + bearing
  let direction := (cos angle, sin angle)
  foldr (fun wall best => intersect (pose.x, pose.y) direction wall best) 10 walls

ch def clip (x : ℝ) (size : ℝ>0) : ℝ :=
  let high := toReal size - 1/10
  if x < 1/10 then 1/10 else if high < x then high else x

ch def move (room : Room) (previous : Pose) (first : 𝔹) ⊢ Prob Pose := do
  let spread : ℝ>0 := if first then 1/2 else 1/4
  let turn : ℝ>0 := if first then 3/10 else 1/10
  let x ← normal previous.x spread
  let y ← normal previous.y spread
  let heading ← normal previous.heading turn
  return {x := clip x room.width, y := clip y room.height, heading := heading}

ch def model {k : Nat} (room : Room) (bearings : ℝ^[k]) (scans : List (ℝ^[k]))
    ⊢ Measure Pose := do
  let walls := segments room
  let mut pose : Pose := {x := 3/2, y := 3/2, heading := 0}
  let mut first := true
  for scan in scans do
    let current ← move room pose first
    score (∏ i ∈ range k, toNNReal (normalDensity (distance walls current bearings[i]) (3/10) scan[i]))
    pose := current
    first := false
  return pose

request sampler {k : Nat} : WeightedSampler (model (k)) := by
  likelihood_weighting

request filter {k : Nat} (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler (model (k)) (count := count) :=
  derive using (foldMPopulationAt (between := between) (extend := by likelihood_weighting))

request localProposals {k : Nat} (count proposals : Nat) [NeZero count] [NeZero proposals]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler (model (k)) (count := count) :=
  derive using (foldMPopulationAt (between := between) (extend := by
    apply Pick.pickAt proposals
    apply Resample.resampleAt proposals
    apply Replicate.replicateAt proposals
    likelihood_weighting))

abbrev Estimate : Ty := ty% {meanX : ℝ, ess : ℝ>0}

ch def estimate {n : Nat} (particles : (Pose × ℝ≥0)^[n]) ⊢ Option Estimate :=
  let mass := ∑ i ∈ range n, particles[i].2
  let squares := ∑ i ∈ range n, particles[i].2 * particles[i].2
  match toPositive? (toReal mass) with
  | none => none
  | some total =>
    let mean := ∑ i ∈ range n, toReal (particles[i].2 / total) * particles[i].1.x
    match toPositive? (toReal squares) with
    | none => none
    | some sumSquares => some {meanX := mean, ess := total * total / sumSquares}

end Examples.Studies.Scenes.Localization
