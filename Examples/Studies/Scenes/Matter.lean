module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Matter

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.List (reverseList)
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population

abbrev Sensor : Ty := ty% {limit : ℝ>0, outlier : 𝕀, dropout : 𝕀}
abbrev Ray : Ty := ty% {x : ℝ, y : ℝ, depth : Option ℝ}
abbrev Blob : Ty := ty% {x : ℝ, y : ℝ, z : ℝ, width : ℝ>0}
abbrev Patch : Ty := ty% {blob : Blob, shape : ℝ>0, rate : ℝ>0}
abbrev Exposure : Ty := ty% {patch : Patch, rate : ℝ>0, survival : ℝ≥0, hazard : ℝ≥0}

ch data Owner where
  | clutter : Owner
  | escape : Owner
  | hit : ℕ → Owner

open Owner

ch def expose (patch : Patch) (ray : Ray) (d : ℝ) : Exposure :=
  let b := patch.blob
  let area := normalDensity b.x b.width ray.x * normalDensity b.y b.width ray.y
  let start := normalCdf ((-b.z) / b.width)
  let stop := normalCdf ((d - b.z) / b.width)
  let exposure := toNNReal (toReal area * (toReal stop - toReal start))
  let rate := patch.rate + exposure
  let survival : ℝ>0 := exp (toReal patch.shape * log (patch.rate / rate))
  let hazard := (patch.shape / rate) * area * normalDensity b.z b.width d
  {patch := patch, rate := rate, survival := toNNReal survival, hazard := toNNReal hazard}

ch def weights (sensor : Sensor) (ray : Ray) (rows : List Exposure) : List ℝ≥0 :=
  let ε := toNNReal sensor.outlier
  let through := toNNReal (1 - toReal sensor.outlier) * (∏ row ∈ rows, row.survival)
  match ray.depth with
  | none => [ε * toNNReal sensor.dropout, through]
  | some d =>
    let uniformDepth := toNNReal (1 - toReal sensor.dropout) / sensor.limit
    if 0 < d && d < toReal sensor.limit then
      (ε * uniformDepth) :: (rows.map fun row => through * row.hazard)
    else [0]

ch def cause (depth : Option ℝ) (choice : ℕ) : Owner :=
  let signal := match depth with
    | none => escape
    | some _z => hit (choice - 1)
  if choice == 0 then clutter else signal

ch def assign (sensor : Sensor) (ray : Ray) (rows : List Exposure) ⊢ Measure Owner := do
  let masses := weights sensor ray rows
  let choice ← categorical masses
  score (∑ mass ∈ masses, mass)
  return cause ray.depth choice

ch def update (owner : Owner) (index : ℕ) (row : Exposure) : Patch :=
  let p := row.patch
  match owner with
  | clutter => p
  | escape => {blob := p.blob, shape := p.shape, rate := row.rate}
  | hit j =>
    let shape := if j == index then p.shape + 1 else p.shape
    {blob := p.blob, shape := shape, rate := row.rate}

ch def advance (rows : List Exposure) (owner : Owner) : List Patch :=
  (foldr (fun (row : Exposure) (rest : ℕ × List Patch) =>
    let index := rest.1 - 1
    (index, update owner index row :: rest.2)) (rows.length, []) rows).2

ch def model (sensor : Sensor) (patches : List Patch) (rays : List Ray)
    ⊢ Measure (List Owner × List Patch) := do
  let mut scene := patches
  let mut owners : List Owner := []
  for ray in rays do
    let d := match ray.depth with
      | none => toReal sensor.limit
      | some z => z
    let rows := scene.map fun p => expose p ray d
    let owner ← assign sensor ray rows
    scene := advance rows owner
    owners := owner :: owners
  return (reverseList owners, scene)

request sampler : WeightedSampler model := by
  likelihood_weighting

request filter (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler model (count := count) := by
  apply_rule foldMPopulationAt (between := between) (extend := by likelihood_weighting)

end Examples.Studies.Scenes.Matter
