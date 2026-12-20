import RePPL
import Church.Sampler

open RePPL

namespace ChurchExamples.ScoredCoin

ch def observedCoin (probability : 𝕀) ⊢ Measure 𝔹 := do
  let draw ← uniform
  let heads := draw < probability
  score (if heads then 3/4 else 1/4)
  return heads

request sampler : WeightedSampler observedCoin := by
  apply_rule weightedBind
  case initial => derive
  case next => derive

#deliver weightedProgram := sampler.exhibit

def reference (prior : Rat) (loopAttempts : Nat) :
    Except String (Probability.Discrete.FiniteMeasure Bool) := do
  let some point := Graphics.chance prior | throw "probability must lie in [0, 1]"
  let table ← (Choir.Exact.checkedTable weightedProgram point loopAttempts).mapError
    Choir.Exact.TableError.describe
  let scored := table.bind fun (heads, weight) =>
    (Ch.Exact.Table.dirac heads).scale weight
  let some measure := scored.rational? | throw "the scored masses are not rational"
  return measure

structure QueryTotals where
  count : Nat := 0
  numerator : Float := 0
  denominator : Float := 0

def QueryTotals.add (totals : QueryTotals)
    (event : Bool) (weight : Float) : QueryTotals :=
  { count := totals.count + 1
    numerator := totals.numerator +
      if event then weight else 0
    denominator := totals.denominator + weight }

def QueryTotals.posterior (totals : QueryTotals) :
    Option Float :=
  if totals.denominator > 0 then
    some (totals.numerator / totals.denominator)
  else none

def main : IO Unit := do
  let prior : Rat := 1/2
  let probability := Graphics.displayNumber prior
  let seed : UInt64 := 42
  let drawCount : Nat := 4096
  let loopAttempts : Nat := 0
  let workspaceBytes :=
    Church.Native.defaultWorkspaceBudget
  unless probability.isFinite &&
      0 ≤ probability && probability ≤ 1 do
    throw (IO.userError "probability must lie in [0, 1]")
  unless drawCount > 0 do
    throw (IO.userError "drawCount must be positive")
  let measure ← IO.ofExcept (reference prior loopAttempts)
  let program ← Church.Sampler.compileOpen weightedProgram
    (attempts := .within loopAttempts)
    (budget := workspaceBytes)
  let profile ←
    ChurchRuntime.randomProfileHandle program.handle
  let totals ← program.fold probability seed drawCount
      ({} : QueryTotals) fun totals (heads, weight) => do
    unless weight.isFinite && 0 ≤ weight do
      throw (IO.userError
        "weight must be finite and nonnegative")
    pure (totals.add heads weight)
  unless totals.numerator.isFinite &&
      totals.denominator.isFinite do
    throw (IO.userError "weight sums must be finite")
  IO.println s!"input probability: {probability}"
  IO.println s!"seed: {seed}"
  IO.println s!"profile: {reprStr profile}"
  IO.println s!"loop attempts: {loopAttempts}"
  IO.println "data arena: none"
  IO.println s!"workspace budget bytes: {workspaceBytes}"
  IO.println s!"attempted calls: {drawCount}"
  IO.println s!"successful draws: {totals.count}"
  IO.println "losses: 0"
  let heads := (measure.mass true).val
  let total := measure.total.val
  IO.println s!"exact event mass: {Graphics.ratio heads}"
  IO.println s!"exact evidence: {Graphics.ratio total}"
  if total > 0 then
    IO.println s!"exact posterior: {Graphics.ratio (heads / total)}"
  else
    IO.println "exact posterior: unavailable (zero total weight)"
  let eventMass := totals.numerator / totals.count.toFloat
  let evidence := totals.denominator / totals.count.toFloat
  IO.println s!"event mass estimate: {eventMass}"
  IO.println s!"evidence estimate: {evidence}"
  match totals.posterior with
  | some value => IO.println s!"posterior estimate: {value}"
  | none =>
    IO.println
      "posterior estimate: unavailable (zero total weight)"

#eval main

end ChurchExamples.ScoredCoin
