import Examples.Studies.Scenes
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.Scenes

open RePPL RePPL.Ch RePPL.Ch.Syntax.Type
open Examples.Studies.Scenes
open Church.Native Church.Lists Church.Sampler

def tau : Float := 6.283185307179586

def check (label : String) (observed expected tolerance : Float) : IO Unit := do
  unless observed.isFinite && tolerance.isFinite && (observed - expected).abs ≤ tolerance do
    throw (IO.userError s!"{label} expected {expected} ± {tolerance}, got {observed}")

def report (label : String) (observed error expected : Float) : IO Unit := do
  IO.println s!"{label}   estimate {observed}, standard error {error}, reference {expected}"
  check label observed expected (6 * error + 1e-8)

structure Estimates where
  evidence : Mean := {}
  posterior : Weighted := {}

def exposure : IO Unit := do
  let size := listWords Matter.Patch 8 + listWords Matter.Ray 65
  let program ← compileAt matterSampler .exact (exhausts := true)
    (data := some ⟨1 <<< 18, some size⟩)
  let sensor : Matter.Sensor.Native := (2, 0, 0.5)
  let area := 0.3413447460685429 / tau
  let density := 1 / (tau * Float.sqrt tau)
  for copies in [1, 2, 8] do
    let piece : Matter.Patch.Native := ((0, 0, 1, 1), 2 / copies.toFloat, 1)
    let patches := ofList (element := Matter.Patch) (List.replicate copies piece)
    for n in [0, 1, 16, 64] do
      for hit in [false, true] do
        let misses : List Matter.Ray.Native := List.replicate n (0, 0, .inl ())
        let rays := if hit then misses ++ [(0, 0, .inr 1)] else misses
        let input := (sensor, patches, ofList (element := Matter.Ray) rays, ())
        let b := 1 + (2 * n.toFloat + if hit then 1 else 0) * area
        let evidence := if hit then 2 * density / (b * b * b) else 1 / (b * b)
        program.fold input 42 1 () fun _ answer => do
          let .inr ((owners, ps), weight) := answer | throw (IO.userError "depth sampler exhausted")
          let posterior := toList (element := Matter.Patch) ps
          unless posterior.length == copies && (toList (element := Matter.Owner) owners).length == rays.length do
            throw (IO.userError "wrong number of patches or ray assignments")
          let mut shape := 0.0
          for (_, a, rate) in posterior do
            check "posterior rate" rate b 1e-8
            shape := shape + a
          check "aggregate shape" shape (if hit then 3 else 2) 1e-8
          check "ray evidence" weight evidence 1e-8
          if n == 64 && hit then
            IO.println s!"64 misses and a hit   patches {copies}, total shape {shape}, rate {b}, evidence {weight}"

  let patch (x : Float) : Matter.Patch.Native := ((x, 0, 1, 1), 2, 1)
  let pair := ofList (element := Matter.Patch) [patch (-1), patch 1]
  for n in [0, 16, 64] do
    let misses : List Matter.Ray.Native := List.replicate n (-1, 0, .inl ())
    let rays := ofList (element := Matter.Ray) (misses ++ [(0, 0, .inr 1)])
    let common := 1 + Float.exp (-0.5) * area
    let bLeft := common + 2 * n.toFloat * area
    let bRight := common + 2 * n.toFloat * area * Float.exp (-2)
    let hazard := 2 * Float.exp (-0.5) * density * (1 / bLeft + 1 / bRight)
    let evidence := hazard / (bLeft * bLeft * bRight * bRight)
    let total ← program.fold (sensor, pair, rays, ()) 47 4096 ({} : Mean) fun acc result => do
      let .inr ((_, ps), w) := result | throw (IO.userError "two-patch sampler exhausted")
      let [(_, left, rateL), (_, right, rateR)] := toList (element := Matter.Patch) ps
        | throw (IO.userError "expected two patches")
      check "left rate" rateL bLeft 1e-8
      check "right rate" rateR bRight 1e-8
      check "sum of shapes" (left + right) 5 1e-8
      check "two-patch evidence" w evidence 1e-8
      return acc.push (left - 2)
    report s!"{n} misses on the left, P(left owner)" total.value total.error (bRight / (bLeft + bRight))

#deliver full := Registration.usingStore (.dense [256] .bool)
#deliver bits := Registration.usingStore (.packed 256)
#deliver list := Registration.usingStore (.association [256] .bool)

abbrev Pixel := Registration.Pixel 256

def scan (n : Nat) : (Ty.list Pixel).Native :=
  let key (i : Nat) : (Ty.index [256]).Native := (⟨i % 256, Nat.mod_lt i (by decide)⟩, ())
  let strip := List.range n
  let first := strip.map fun i => (key i, key i, i % 2 == 0)
  let second := strip.map fun i => (key i, key ((i + 1) % n), i % 2 == 0)
  ofList (element := Pixel) (first ++ second)

def registration : IO Unit := do
  let layouts := [("tensor", full), ("packed", bits), ("list", list), ("nine lists", grouped)]
  let programs ← layouts.mapM fun (label, sampler) => do
    let program ← compileAt sampler .exact (exhausts := true)
      (data := some ⟨1 <<< 16, some (listWords Pixel 128)⟩)
    return (label, program)
  for n in [4, 64] do
    let input := ((7/16 : Float), scan n, ())
    for (label, program) in programs do
      let total ← program.fold input 44 8192 ({} : Estimates) fun acc result => do
        let .inr (shift, w) := result | throw (IO.userError s!"{label} exhausted")
        unless w.isFinite && w > 0 do throw (IO.userError "invalid registration weight")
        return {
          evidence := acc.evidence.push (w.scaleB (2 * (n : Int)))
          posterior := acc.posterior.push w (if shift then 1 else 0) }
      let agree := (65/64 : Float) ^ n.toFloat
      let disagree := (63/64 : Float) ^ n.toFloat
      let words ← program.usedOn input
      IO.println s!"{label}, {2*n} readings   workspace {program.workspaceBytes} bytes, arena {words} words"
      report "Scaled evidence" total.evidence.value total.evidence.error ((agree + disagree) / 2)
      report "P(shift)" total.posterior.value total.posterior.error (disagree / (agree + disagree))

    let draws := 1024
    let mut batches := Array.replicate programs.length (#[] : Array Nat)
    let indexed := programs.zipIdx
    for block in [:4 * programs.length] do
      let rotated := indexed.rotateLeft (block / 2)
      let order := if block % 2 == 0 then rotated else rotated.reverse
      for ((label, program), index) in order do
        let start ← IO.monoNanosNow
        let mass ← program.fold input (45 + block.toUInt64) draws (0.0 : Float) fun total result => do
          let .inr (_, w) := result | throw (IO.userError s!"{label} exhausted")
          return total + w
        let elapsed := (← IO.monoNanosNow) - start
        unless mass.isFinite && mass > 0 do throw (IO.userError s!"{label} invalid mass")
        batches := batches.modify index (·.push elapsed)
    for ((label, _), times) in programs.zip batches.toList do
      let sorted := times.qsort (· < ·)
      let micros (t : Nat) := t.toFloat / draws.toFloat / 1000
      let middle := sorted.size / 2
      let median := (micros sorted[middle - 1]! + micros sorted[middle]!) / 2
      let interval := s!"{micros sorted[0]!} to {micros sorted.back!}"
      IO.println s!"{label}, {2*n} readings   µs/draw {median} median, range {interval}"

ch def rescaled (s : ℝ≥0) ⊢ Prob (Option Localization.Estimate) := do
  let w := s * s
  return twoPoses w (3 * w)

def rescaling : IO Unit := do
  let program ← compileAt rescaled .exact (exhausts := true)
  for (weights, s) in [("(1, 3)", (1 : Float)), ("(1e-400, 3e-400)", 1e-200)] do
    let .inr (.inr (x, ess)) ← program.call (s, ())
      | throw (IO.userError "no estimate for two positive weights")
    check "position after rescaling" x 2 1e-12
    check "effective sample size after rescaling" ess (8/5) 1e-12
    IO.println s!"Weights {weights}   mean x {x}, ESS {ess}"

#deliver drifting := Localization.filter (k := 8) 32 RePPL.Inference.SMC.Population.Step.stay

abbrev Scan : Ty := ty% ℝ^[8]

def scanAt (x : Float) : IO Scan.Native := do
  let root := Float.sqrt 2
  let east := 3 - x
  IO.ofExcept (Nodes.tensorOf (s := [8]) (e := .real .all)
    #[east, east * root, 4.5, x * root, x, 1.5 * root, 1.5, east * root])

def localization : IO Unit := do
  let walls := ofList (element := Localization.Wall) [((3, 0), (3, 6))]
  let room : Localization.Room.Native := (6, 6, walls)
  let angles ← IO.ofExcept (Nodes.tensorOf (s := [8]) (e := .real .all)
    ((List.range 8).map fun i => i.toFloat * tau / 8).toArray)
  let readings ← (List.range 17).mapM fun i => scanAt (1.5 + i.toFloat / 16)
  let input := (room, angles, ofList (element := Scan) readings, ())
  let size := listWords Localization.Wall 1 + listWords Scan readings.length
  for (label, sampler) in [
    ("No resampling", drifting), ("Bootstrap", tracking), ("Four proposals", proposing)] do
    let read : Syntax.Core.Code [.list Scan, Scan, Localization.Room] .prob (ty% Option Localization.Estimate) :=
      ch% room, angles, scans ⊢ do
        let particles ← sampler room angles scans
        return Localization.estimate particles
    let program ← compileAt read .exact (exhausts := true)
      (data := some ⟨1 <<< 16, some size⟩)
    let (total, effective) ← program.fold input 45 32 (({} : Mean), ({} : Mean)) fun acc result => do
      let .inr answer := result | throw (IO.userError s!"{label} exhausted")
      let .inr (position, ess) := answer | throw (IO.userError s!"{label} no surviving particles")
      unless 0.1 ≤ position && position ≤ 5.9 && 1 - 1e-8 ≤ ess && ess ≤ 32 + 1e-8 do
        throw (IO.userError s!"{label} invalid position or effective sample size")
      return (acc.1.push position, acc.2.push ess)
    IO.println s!"{label}   mean final x {total.value}, standard error {total.error}, mean final ESS {effective.value}"

def main : IO Unit := do
  exposure
  registration
  rescaling
  localization

#eval main

end ChurchExamples.Scenes
