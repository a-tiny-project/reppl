import Examples.Studies.Scenes
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.Features

open RePPL RePPL.Ch RePPL.Ch.Syntax.Type
open Examples.Studies.Scenes
open Church.Native Church.Lists Church.Sampler

def tau : Float := 6.283185307179586

def report (label : String) (estimate error reference : Float) : IO Unit := do
  IO.println s!"{label}   {estimate} ± {error}, reference {reference}"
  unless estimate.isFinite && error.isFinite && (estimate - reference).abs ≤ 6 * error + 1e-8 do
    throw (IO.userError s!"{label} fell outside the comparison interval")

abbrev Sample : Ty := ty% List (List 𝔹) × ℝ≥0

structure Estimates where
  evidence : Mean := {}
  posterior : Weighted := {}

def oneImage : IO Unit := do
  let program ← compileClosed (Choir.Law.Cps.prepare blank) .exact
    (s := ⟨.unit, .sum .unit Sample⟩) (data := some ⟨1 <<< 16, none⟩)
  let mut total : Estimates := {}
  for seed in [42, 43, 44, 45] do
    total ← program.fold () seed 16384 total fun acc result => do
      let .inr (masks, w) := result | throw (IO.userError "feature sampler exhausted")
      let [row] := toList (element := .list .bool) masks | throw (IO.userError "expected one image")
      let active := toList (element := .bool) row
      unless active.all id && w.isFinite && w ≥ 0 do throw (IO.userError "invalid first image")
      if active.isEmpty && (w - 2 * Float.exp (-1) / tau).abs > 1e-8 then
        throw (IO.userError "wrong weight for no births")
      return {
        evidence := acc.evidence.push w
        posterior := acc.posterior.push w (if active.isEmpty then 1 else 0) }
  report "One image, evidence" total.evidence.value total.evidence.error ((1 - Float.exp (-1)) / tau)
  report "One image, P(empty)" total.posterior.value total.posterior.error (1 / (Float.exp 1 - 1))

#deliver cloud := Features.filter (d := 2) 4

ch def pair := cloud 1 [1, 1] 1 [[0, 0], [0, 0]]

def dot (x y : Array Float) : Float :=
  (x.zip y).foldl (fun s (a, b) => s + a * b) 0

def reference (x y : Array Float) (variance : Float) : Float × Float := Id.run do
  let xx := dot x x
  let xy := dot x y
  let yy := dot y y
  let d := x.size.toFloat
  let mut pmf := #[Float.exp (-0.5)]
  for n in [1:20] do
    pmf := pmf.push (pmf.back! / (2 * n.toFloat))
  let mut evidence := 0.0
  let mut joint := 0.0
  for l in [:pmf.size] do
    for k in [:pmf.size] do
      for r in [:pmf.size] do
        let a := 1 + (l + k).toFloat * variance
        let b := k.toFloat * variance
        let c := 1 + (r + k).toFloat * variance
        let det := a * c - b * b
        let square := (c * xx - 2 * b * xy + a * yy) / det
        let density := Float.exp (-(d * Float.log tau + (d * Float.log det + square) / 2))
        let mass := pmf[l]! * pmf[k]! * pmf[r]! * density
        evidence := evidence + mass
        if k > 0 then joint := joint + mass
  return (evidence, joint / evidence)

abbrev Population : Ty := .sum .unit (.tensor [4] Sample)

def readPair (acc : Estimates) (result : Population.Native) : IO Estimates := do
  let .inr particles := result | throw (IO.userError "feature filter exhausted")
  let samples ← IO.ofExcept (Nodes.tensorEntries particles)
  let mut mass := 0.0
  let mut shared := 0.0
  for (masks, w) in samples do
    let [first, second] := toList (element := .list .bool) masks
      | throw (IO.userError "expected two images")
    let old := toList (element := .bool) first
    let next := toList (element := .bool) second
    unless old.all id && next.length ≥ old.length && (next.drop old.length).all id &&
        w.isFinite && w ≥ 0 do throw (IO.userError "invalid feature history")
    mass := mass + w
    if (next.take old.length).any id then shared := shared + w
  unless mass > 0 do throw (IO.userError "empty population")
  return {
    evidence := acc.evidence.push (mass / 4)
    posterior := acc.posterior.push mass (shared / mass) }

def twoImages : IO Unit := do
  let program ← compileClosed (Choir.Law.Cps.prepare pair) .exact
    (s := ⟨.unit, Population⟩) (data := some ⟨1 <<< 18, none⟩)
  let total ← program.fold () 43 8192 ({} : Estimates) readPair
  let (density, p) := reference #[0, 0] #[0, 0] 1
  report "Two images, evidence" total.evidence.value total.evidence.error density
  report "Two images, P(shared)" total.posterior.value total.posterior.error p

#deliver templates := Features.filter (d := 64) 4
#deliver counts := Features.sharing (d := 64)

abbrev Image := ty% ℝ^[64]

def bar (horizontal : Bool) : Array Float :=
  let stripe (i : Nat) := if horizontal then i / 8 else i % 8
  ((List.range 64).map fun i => if stripe i == 3 then 2.5 else 0).toArray

def image (pixels : Array Float) : IO Image.Native :=
  IO.ofExcept (Nodes.tensorOf (s := [64]) (e := .real .all) pixels)

def bars : IO Unit := do
  let full ← compileAt (Choir.Law.Cps.prepare templates) .exact (exhausts := true)
    (data := some ⟨1 <<< 18, some (listWords Image 2)⟩)
  let integrated ← compileAt (Choir.Law.Cps.prepare counts) .exact (exhausts := true)
    (data := some ⟨1 <<< 16, none⟩)
  let sd := 0.25
  let scales ← IO.ofExcept (Nodes.tensorOf (s := [64]) (e := ty% ℝ>0) (Array.replicate 64 sd))
  let x := bar true
  for (label, y) in [("Aligned", x), ("Crossed", bar false)] do
    let (density, p) := reference x y (sd * sd)
    IO.println s!"{label} bars   P(shared) {p}, log evidence {Float.log density}"
    let left ← image x
    let right ← image y
    let images := ofList (element := Image) [left, right]
    for seed in [137, 138, 139] do
      let raw ← full.fold (1, scales, 1, images, ()) seed 512 ({} : Estimates) readPair
      let ratio := raw.evidence.value / density
      IO.println s!"Templates, seed {seed}   P(shared) {raw.posterior.value}, evidence ratio {ratio}"
      let input := (1.0, sd * sd, 1.0, left, right, ())
      let total ← integrated.fold input seed 2048 ({} : Estimates) fun acc result => do
        let .inr (shared, w) := result | throw (IO.userError "count sampler exhausted")
        let weight := w / density
        return {
          evidence := acc.evidence.push weight
          posterior := acc.posterior.push weight (if shared then 1 else 0) }
      report s!"Counts, seed {seed}, P(shared)" total.posterior.value total.posterior.error p
      report "Counts, evidence ratio" total.evidence.value total.evidence.error 1

#eval oneImage
#eval twoImages
#eval bars

end ChurchExamples.Features
