module

public import RePPL.Graphics.Grammar
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Summaries of values that a figure draws. -/

set_option autoImplicit false

namespace RePPL.Graphics

open Grammar

/-- One histogram bin recording the half-open interval `[low, high)` (or closed
at the top endpoint for the final bin) and the number of sample values that fell
inside it. -/
structure Bin where
  low : Float
  high : Float
  count : Nat
  deriving Inhabited, Repr

/-- Partition a sample array into `count` equal-width histogram bins covering
`domain` (or the finite sample range when `domain` is `none`), counting how many
observations fall in each bin. Nonfinite values and values outside `domain` are
omitted. -/
def bins (values : Array Float) (count : Nat := 20) (domain : Option Domain := none) :
    Array Bin :=
  let finite := values.filter fun value => !value.isNaN && !value.isInf
  let count := max count 1
  let found : Domain := domain.getD
    { low := finite.foldl min (finite.getD 0 0), high := finite.foldl max (finite.getD 0 0) }
  let span := if found.high > found.low then found.high - found.low else 1
  let width := span / count.toFloat
  let counts := finite.foldl (init := Array.replicate count 0) fun counts value =>
    if value < found.low || value > found.low + span then counts
    else counts.modify (min ((value - found.low) / width).floor.toUInt64.toNat (count - 1)) (· + 1)
  (Array.range count).map fun index =>
    { low := found.low + width * index.toFloat,
      high := found.low + width * (index + 1).toFloat,
      count := counts.getD index 0 }

/-- Plot the empirical distribution of continuous sample `values` as a histogram
of `count` equal-width bars, letting you inspect posterior shape, spread, and
modes directly.

Bins `values` over `domain` (or their empirical range when `domain` is `none`)
and renders each bin as a rectangle from zero to its sample count. -/
def Grammar.Plot.histogram (values : Array Float) (count : Nat := 20)
    (domain : Option Domain := none) (title : String := "") (subtitle : String := "")
    (quantity : String := "") (measure : String := "Count") : Plot :=
  let found := bins values count domain
  let low := (found.getD 0 default).low
  let high := (found.getD (found.size - 1) default).high
  { title,
    subtitle,
    x := { label := quantity, scale := .quantitative (some ⟨low, high⟩) }
    y := { label := measure, scale := .quantitative none true }
    layers := #[Layer.from found
      { x := fun bin => .number bin.low,
        x2 := fun bin => some (.number bin.high),
        y := fun bin => .number bin.count.toFloat,
        y2 := fun _ => some (.number 0) } (.rect 2)] }

/-- Convert unnormalized importance weights into normalized posterior weights
that sum to `1`, so weighted particles can be averaged, summarized, or plotted
as an approximate posterior distribution.

Nonfinite or nonpositive entries are set to zero. If the sum overflows, the
weights are divided by the largest entry before summing again. Only an
all-zero array falls back to uniform weights `1 / n`.

**Obligations.** Input weights should be nonnegative finite `Float` values. An
empty array returns `#[]`.

**Surface spelling.** `normalizeWeights rawWeights`. -/
@[api execution]
def normalizeWeights (weights : Array Float) : Array Float := Id.run do
  if weights.isEmpty then return #[]
  let clean := weights.map fun w => if !w.isNaN && !w.isInf && w > 0 then w else 0
  let total := clean.foldl (· + ·) 0
  if total.isInf then
    let largest := clean.foldl max 0
    let scaled := clean.map (· / largest)
    let sum := scaled.foldl (· + ·) 0
    return scaled.map (· / sum)
  if total > 0 then
    return clean.map (· / total)
  let uniform := 1 / weights.size.toFloat
  return Array.replicate weights.size uniform

/-- Estimate how many independent, equally weighted posterior draws a weighted
particle population is worth, diagnosing weight degeneracy when a few particles
dominate the total importance weight.

Computes Kish's effective sample size `1 / ∑ pᵢ²` from the normalized weights
`p = normalizeWeights weights`.

**Obligations.** Returns `0` for an empty array and a value in `[1, n]` for any
non-empty array of nonnegative finite weights.

**Surface spelling.** `effectiveSampleSize particleWeights`. -/
@[api execution]
def effectiveSampleSize (weights : Array Float) : Float := Id.run do
  if weights.isEmpty then return 0
  let p := normalizeWeights weights
  let sumSq := p.foldl (fun acc w => acc + w * w) 0
  if sumSq > 0 then 1 / sumSq else 0

/-- Summarize a weighted posterior sample of a scalar quantity by its weighted
mean and standard deviation `(mean, sd)`, accounting for unequal importance
weights across particles.

**Obligations.** `values` and `weights` should have the same length and contain
finite numbers. Empty inputs return `(0, 0)`.

**Surface spelling.** `let (mu, sigma) := weightedMeanSD depths weights`. -/
@[api execution]
def weightedMeanSD (values weights : Array Float) : Float × Float := Id.run do
  let n := min values.size weights.size
  if n == 0 then return (0, 0)
  let mut xs : Array Float := #[]
  let mut ws : Array Float := #[]
  for i in [:n] do
    let x := values[i]!
    let w := weights[i]!
    if !x.isNaN && !x.isInf && !w.isNaN && !w.isInf && w ≥ 0 then
      xs := xs.push x
      ws := ws.push w
  if xs.isEmpty then return (0, 0)
  let p := normalizeWeights ws
  let mut mu : Float := 0
  for i in [:xs.size] do
    mu := mu + p[i]! * xs[i]!
  let mut variance : Float := 0
  for i in [:xs.size] do
    let d := xs[i]! - mu
    variance := variance + p[i]! * d * d
  return (mu, Float.sqrt (max 0 variance))

/-- Summarize a weighted 2D posterior cloud of `(x, y)` points by its weighted
center `((mx, my))` and symmetric covariance `(cxx, cxy, cyy)`, ready to pass
into `ellipse2D` to plot uncertainty contours.

**Obligations.** `points` and `weights` should have matching lengths with
finite coordinates and nonnegative weights. Empty inputs return
`((0, 0), (0, 0, 0))`.

**Surface spelling.** `let (center, cov) := weightedMeanCov2D projected weights`. -/
@[api execution]
def weightedMeanCov2D (points : Array (Float × Float)) (weights : Array Float) :
    (Float × Float) × (Float × Float × Float) := Id.run do
  let n := min points.size weights.size
  if n == 0 then return ((0, 0), (0, 0, 0))
  let mut pts : Array (Float × Float) := #[]
  let mut ws : Array Float := #[]
  for i in [:n] do
    let (x, y) := points[i]!
    let w := weights[i]!
    if !x.isNaN && !x.isInf && !y.isNaN && !y.isInf && !w.isNaN && !w.isInf && w ≥ 0 then
      pts := pts.push (x, y)
      ws := ws.push w
  if pts.isEmpty then return ((0, 0), (0, 0, 0))
  let p := normalizeWeights ws
  let mut mx : Float := 0
  let mut my : Float := 0
  for i in [:pts.size] do
    mx := mx + p[i]! * pts[i]!.1
    my := my + p[i]! * pts[i]!.2
  let mut cxx : Float := 0
  let mut cxy : Float := 0
  let mut cyy : Float := 0
  for i in [:pts.size] do
    let dx := pts[i]!.1 - mx
    let dy := pts[i]!.2 - my
    let wi := p[i]!
    cxx := cxx + wi * dx * dx
    cxy := cxy + wi * dx * dy
    cyy := cyy + wi * dy * dy
  return ((mx, my), (cxx, cxy, cyy))

/-- Generate the outline vertices of a 2D posterior uncertainty ellipse around
`mean` from its symmetric covariance `(cxx, cxy, cyy)` at radius `scale`
standard deviations, suitable for plotting as a shaded `Mark.polygon` layer.

Samples `segments` vertices (clamped to at least `3`) around the eigen-aligned
ellipse.

**Obligations.** `mean`, `cov`, and `scale` must be finite, with `cxx ≥ 0` and
`cyy ≥ 0`.

**Surface spelling.** `ellipse2D center cov (scale := 2.0) (segments := 36)`. -/
@[api execution]
def ellipse2D (mean : Float × Float) (cov : Float × Float × Float)
    (scale : Float := 2.0) (segments : Nat := 36) : Array (Float × Float) := Id.run do
  let (mx, my) := mean
  let (cxx, cxy, cyy) := cov
  let count := max segments 3
  let trace := cxx + cyy
  let diff := cxx - cyy
  let disc := Float.sqrt (max 0 (diff * diff + 4 * cxy * cxy))
  let lam1 := max 0 (0.5 * (trace + disc))
  let lam2 := max 0 (0.5 * (trace - disc))
  let theta :=
    if cxy.abs < 1e-15 && diff.abs < 1e-15 then 0
    else 0.5 * Float.atan2 (2 * cxy) diff
  let a := scale * Float.sqrt lam1
  let b := scale * Float.sqrt lam2
  let ct := Float.cos theta
  let st := Float.sin theta
  let twoPi : Float := 6.283185307179586
  let mut pts : Array (Float × Float) := #[]
  for i in [:count] do
    let phi := twoPi * i.toFloat / count.toFloat
    let u := a * Float.cos phi
    let v := b * Float.sin phi
    pts := pts.push (mx + u * ct - v * st, my + u * st + v * ct)
  return pts

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
