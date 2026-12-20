import Examples.OrnsteinUhlenbeck.Model
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.OrnsteinUhlenbeck

open Church.Lists Church.Sampler
open Examples.OrnsteinUhlenbeck (draw)

def eulerVariance (h : Float) (steps : Nat) : Float := Id.run do
  let mut v := 1.0
  for _ in [:steps] do
    v := (1 - h) * (1 - h) * v + 2 * h
  return v

structure Totals where
  weight : Float := 0
  weightedSquare : Float := 0

def main : IO Unit := do
  let grids := [1, 2, 4, 8, 16, 32, 64]
  let samples := 65536
  let attempts := 128
  let seed : UInt64 := 0x5eed
  let program ← compileAt draw (.within attempts) (exhausts := true)
    (data := some ⟨1 <<< 14, some (listWords .unit 64)⟩)
  IO.println s!"{samples} draws per grid, {attempts} loop attempts, base seed {seed}"
  IO.println "steps,grid evidence,mean weight,standard error,grid posterior E[X²],estimate"
  for steps in grids do
    let h := 1.0 / steps.toFloat
    let ticks := ofList (element := .unit) (List.replicate steps ())
    let totals ← program.fold (h, ticks, ()) (seed + steps.toUInt64) samples
        ({} : Totals) fun sums answer => do
      match answer with
      | .inl _ => throw (IO.userError s!"loop exhausted on the {steps}-step grid")
      | .inr (x, w) =>
        unless x.isFinite && w.isFinite && w == x * x do
          throw (IO.userError s!"invalid draw on the {steps}-step grid")
        return ⟨sums.weight + w, sums.weightedSquare + w * x * x⟩
    unless totals.weight.isFinite && totals.weight > 0 && totals.weightedSquare.isFinite do
      throw (IO.userError s!"invalid totals on the {steps}-step grid")
    let v := eulerVariance h steps
    let se := Float.sqrt (2 * v * v / samples.toFloat)
    let mean := totals.weight / samples.toFloat
    let posterior := totals.weightedSquare / totals.weight
    IO.println s!"{steps},{v},{mean},{se},{3 * v},{posterior}"

#eval main

end ChurchExamples.OrnsteinUhlenbeck
