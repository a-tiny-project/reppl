module

public import RePPL.Ch.Data.Field
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Functions.List.Traverse
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Fields

open RePPL.Ch RePPL.Ch.Syntax.Type
open RePPL.Distributions
open RePPL.Distributions.Prelude.Bernoulli (bernoulli)

abbrev Interval : Ty := ty% {lo : ℝ, hi : ℝ}

ch def covers (interval : Interval) (x : ℝ) : 𝔹 :=
  interval.lo ≤ x && x < interval.hi

ch def occupancy (intervals : List Interval) ⊢ ℝ → 𝔹 :=
  Field.foldMap intervals covers (fun (a b : 𝔹) => a || b) false

ch def depth (intervals : List Interval) ⊢ ℝ → ℕ :=
  Field.foldMap intervals
    (fun (part : Interval) (x : ℝ) => if covers part x then (1 : ℕ) else 0)
    (fun (a b : ℕ) => a + b) 0

ch def histogram (labels : List ℕ) ⊢ ℕ → ℕ :=
  Field.foldMap labels
    (fun (label query : ℕ) => if label == query then (1 : ℕ) else 0)
    (fun (a b : ℕ) => a + b) 0

ch def scene : List Interval := [{lo := 0, hi := 2}, {lo := 1, hi := 3}]

ch def randomFrame : Prob (ℝ → ℝ) := do
  let shifted ← bernoulli (1/2)
  return fun (x : ℝ) => if shifted then x - 1 else x

ch def detector (occupied : 𝔹) (count : ℕ) ⊢ Measure 𝔹 := do
  score (if occupied then 3/4 else 1/4)
  return 1 < count

ch def readFields (presence : ℝ → 𝔹) (layers : ℝ → ℕ) (sensor query : ℝ) ⊢ Measure 𝔹 := do
  let coordinates ← randomFrame
  let occupied := Field.pullback coordinates presence
  let count := Field.pullback coordinates layers
  detector (occupied sensor) (count query)

ch def observe (intervals : List Interval) (sensor query : ℝ) ⊢ Measure 𝔹 :=
  readFields (occupancy intervals) (depth intervals) sensor query

ch def band (doubled : 𝔹) ⊢ Measure 𝔹 := do
  let covered := fun (x : ℝ) => 0 ≤ x && x < 3
  let layers : ℝ → ℕ := fun (x : ℝ) =>
    if doubled && 1 ≤ x && x < 2 then 2 else if covered x then 1 else 0
  readFields covered layers 0 1

ch def separateFrames : Measure 𝔹 := do
  let here ← randomFrame
  let there ← randomFrame
  let occupied := Field.pullback here (occupancy scene)
  let count := Field.pullback there (depth scene)
  detector (occupied 0) (count 1)

ch def place (right : 𝔹) : Interval :=
  let x : ℝ := if right then 1 else 0
  {lo := x, hi := x + 1}

ch def randomScene : Prob (List Interval) := do
  let pair ← bernoulli (1/2)
  let slots : List Unit := if pair then [(), ()] else []
  Functions.List.traverse slots (fun (_slot : Unit) => thunk (do
    let right ← bernoulli (1/2)
    return place right))

ch def clearSensor : Measure 𝔹 := do
  let parts ← randomScene
  let occupied := occupancy parts
  let count := depth parts
  score (if occupied 0 then 0 else 1)
  return 1 < count 1

end Examples.Fields
