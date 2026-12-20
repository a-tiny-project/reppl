import Examples.Studies.Scenes.Segmentation
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.Segmentation

open RePPL RePPL.Ch RePPL.Ch.Syntax.Type
open RePPL.Inference.SMC.Population
open Examples.Studies.Scenes
open Church.Native Church.Lists Church.Sampler

def evidence (pixels : List Bool) (cut : Rat) : Rat := Id.run do
  let mut partials : Array Rat := #[1]
  let mut history := []
  for pixel in pixels do
    history := pixel :: history
    let mut lit := 0
    let mut dark := 0
    let mut likelihood : Rat := 1
    let mut total : Rat := 0
    for value in history do
      let same := if value then lit else dark
      likelihood := likelihood * ((same + 1 : Nat) : Rat) / ((lit + dark + 2 : Nat) : Rat)
      if value then lit := lit + 1 else dark := dark + 1
      let start := partials.size - lit - dark
      total := total + partials[start]! * (if start == 0 then 1 else cut) * likelihood
      likelihood := likelihood * (1 - cut)
    partials := partials.push total
  return partials.back!

def asFloat (q : Rat) := Float.ofInt q.num / q.den.toFloat

abbrev Pixel : Ty := ty% Point × 𝔹

def check (label : String) (estimate error reference : Float) : IO Unit := do
  unless estimate.isFinite && error.isFinite && (estimate - reference).abs ≤ 6 * error + 1e-8 do
    throw (IO.userError s!"{label} expected {reference}, got {estimate} with standard error {error}")

request sampleBrightness : WeightedSampler Segmentation.model := derive

#deliver raw := sampleBrightness
#deliver collapsed := Segmentation.sampler
#deliver informed := Segmentation.informed

def twoPixels : IO Unit := do
  let pixels := ofList (element := Pixel) [((0, 0), true), ((1, 0), true)]
  let input := ((1 : Float), (1 : UInt64), pixels, ())
  for (label, sampler) in [("Sample brightness", raw), ("Integrate brightness", collapsed),
      ("Use brightness to choose a region", informed)] do
    let program ← compileAt sampler .exact (exhausts := true)
      (data := some ⟨1 <<< 14, some (listWords Pixel 2)⟩)
    let (mass, same) ← program.fold input 48 16384 (({} : Mean), ({} : Weighted)) fun acc result => do
      let .inr (path, w) := result | throw (IO.userError s!"{label} exhausted")
      let [first, last] := toList (element := .nat) path
        | throw (IO.userError "expected two pixel labels")
      unless w.isFinite && w ≥ 0 do throw (IO.userError s!"{label} invalid weight")
      return (acc.1.push w, acc.2.push w (if first == last then 1 else 0))
    IO.println s!"{label}   P(same) {same.value}, evidence {mass.value}, weight variance {mass.variance}"
    check s!"{label} P(same)" same.value same.error (4/7)
    check s!"{label} evidence" mass.value mass.error (7/24)

#deliver sequential := Segmentation.filter 16 Step.stay
#deliver adaptive := Segmentation.filter 16

def stripExperiment : IO Unit := do
  let left := List.replicate 32 true
  let right := List.replicate 32 false
  let strip := left ++ right
  let α : Rat := 1/7
  let cut := α / (1 + α)
  let z := evidence strip cut
  let boundary := cut * evidence left cut * evidence right cut / z
  let normalizingConstant := asFloat z
  let pixels := ofList (element := Pixel) <|
    strip.zipIdx.map fun (lit, i) => ((i.toUInt64, 0), lit)
  let input := (asFloat α, (1 : UInt64), pixels, ())
  IO.println s!"Boundary between pixels {left.length} and {left.length + 1}, exact probability {asFloat boundary}"
  for (label, sampler) in [("No resampling", sequential), ("Adaptive", adaptive)] do
    let program ← compileAt sampler .exact (exhausts := true)
      (data := some ⟨1 <<< 20, some (listWords Pixel strip.length)⟩)
    let (ratio, edge) ← program.fold input 46 128 (({} : Mean), ({} : Weighted)) fun acc result => do
      let .inr particles := result | throw (IO.userError s!"{label} exhausted")
      let samples ← IO.ofExcept (Nodes.tensorEntries particles)
      let mut mass := 0.0
      let mut split := 0.0
      for (path, weight) in samples do
        let regions := toList (element := .nat) path
        unless regions.length == strip.length && weight.isFinite && weight > 0 do
          throw (IO.userError s!"{label} invalid path or weight")
        if regions[left.length - 1]! != regions[left.length]! then split := split + weight
        mass := mass + weight
      return (acc.1.push (mass / samples.size.toFloat / normalizingConstant), acc.2.push mass (split / mass))
    IO.println s!"{label}   P(boundary) {edge.value} ± {edge.error}, evidence ratio {ratio.value} ± {ratio.error}"
    check s!"{label} P(boundary)" edge.value edge.error (asFloat boundary)
    check s!"{label} evidence ratio" ratio.value ratio.error 1

#eval twoPixels
#eval stripExperiment

end ChurchExamples.Segmentation
