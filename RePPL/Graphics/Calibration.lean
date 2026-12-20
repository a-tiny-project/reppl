module

public import RePPL.Api
public import RePPL.Graphics.Grammar
public import Probability.Statistics.SimultaneousECDF
public import Probability.Statistics.ConfidenceBound
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Graphics

open Grammar
open Probability.Statistics.SimultaneousECDF
open Probability.Statistics.ConfidenceBound

def ratToFloat (q : Rat) : Float :=
  (if q.num < 0 then -q.num.natAbs.toFloat else q.num.natAbs.toFloat) / q.den.toFloat

def formatRat (q : Rat) (places : Nat := 3) : String :=
  let scale : Nat := 10 ^ places
  let rounded := (q * scale + 1 / 2).floor
  let digits := toString (rounded.natAbs % scale)
  let padding := "".pushn '0' (places - digits.length)
  s!"{if rounded < 0 then "-" else ""}{rounded.natAbs / scale}.{padding}{digits}"

def finiteFloat (x : Float) : Bool :=
  !x.isNaN && !x.isInf

structure RankBinRow where
  low : Float
  high : Float
  count : Float
  expected : Float
  bandLow : Float
  bandHigh : Float
  deriving Inhabited, Repr

structure BandVertex where
  x : Float
  upper : Float
  lower : Float
  deriving Inhabited, Repr

structure ECDFPoint where
  z : Float
  diff : Float
  bandLow : Float
  bandHigh : Float
  deriving Inhabited, Repr

structure RuleSegment where
  x1 : Float
  y1 : Float
  x2 : Float
  y2 : Float
  label : String := ""
  deriving Inhabited, Repr

/-- Visualize a Simulation-Based Calibration (SBC) check as a rank histogram so
you can spot posterior bias, under-dispersion, or over-dispersion at a glance:
when an inference algorithm is well-calibrated, the rank of the true simulated
parameter among posterior draws is uniformly distributed, so the blue bars sit
near the dashed expected line and inside the shaded simultaneous confidence
band.

Groups `ranks` across `cells` discrete rank positions into `bins` histogram
bars (defaulting to `min cells 20`), drawing a simultaneous Bonferroni binomial
confidence band at error rate `alpha` alongside the uniform expectation rule.

**Obligations.** Requires `cells ≥ 2`, non-empty `ranks` with every entry
`< cells`, and `0 < alpha < 1`. Invalid inputs return a `Plot` carrying a
non-empty `problem` diagnostic.

**Surface spelling.**
`Plot.rankHistogram ranks (cells := 20) (bins := 20) (alpha := 1 / 20)`. -/
@[api execution]
def Grammar.Plot.rankHistogram (ranks : Array Nat) (cells : Nat)
    (bins : Nat := 0) (alpha : Rat := 1 / 20)
    (title : String := "Rank histogram") (subtitle : String := "")
    (quantity : String := "Rank") (measure : String := "Count") : Plot := Id.run do
  if cells < 2 then
    return { title, problem := "rankHistogram requires at least 2 rank cells" }
  if ranks.isEmpty then
    return { title, problem := "rankHistogram requires at least one rank observation" }
  if alpha ≤ 0 || 1 ≤ alpha then
    return { title, problem := "rankHistogram requires 0 < alpha < 1" }
  if ranks.any (· ≥ cells) then
    return { title, problem := s!"rankHistogram observed rank out of range [0, {cells - 1}]" }
  let m := ranks.size
  let binCount := max 1 (min cells (if bins == 0 then min cells 20 else bins))
  let mut cellCounts : Array Nat := Array.replicate cells 0
  for r in ranks do
    cellCounts := cellCounts.modify r (· + 1)
  let tailProb : Rat := alpha / ((2 * binCount : Nat) : Rat)
  let mut rows : Array RankBinRow := Array.mkEmpty binCount
  let mut bandVertices : Array BandVertex := Array.mkEmpty (2 * binCount)
  let mut expectedRules : Array RuleSegment := Array.mkEmpty binCount
  for b in [:binCount] do
    let loCell := (b * cells) / binCount
    let hiCell := ((b + 1) * cells) / binCount
    let width := hiCell - loCell
    let mut binSum := 0
    for c in [loCell:hiCell] do
      binSum := binSum + cellCounts.getD c 0
    let p : Rat := (width : Rat) / (cells : Rat)
    let loCount := binomQuantile m p tailProb
    let hiCount := binomQuantile m p (1 - tailProb)
    let expCount := ratToFloat ((m : Rat) * p)
    let xLo := loCell.toFloat
    let xHi := hiCell.toFloat
    let bLo := loCount.toFloat
    let bHi := hiCount.toFloat
    rows := rows.push {
      low := xLo,
      high := xHi,
      count := binSum.toFloat,
      expected := expCount,
      bandLow := bLo,
      bandHigh := bHi
    }
    bandVertices := bandVertices.push { x := xLo, upper := bHi, lower := bLo }
    bandVertices := bandVertices.push { x := xHi, upper := bHi, lower := bLo }
    expectedRules := expectedRules.push { x1 := xLo, y1 := expCount, x2 := xHi, y2 := expCount }
  let ruleRows : Array RuleSegment :=
    if cells % binCount == 0 then
      let expUniform := m.toFloat / binCount.toFloat
      #[{ x1 := 0, y1 := expUniform, x2 := cells.toFloat, y2 := expUniform }]
    else
      expectedRules
  let pct := formatRat ((1 - alpha) * 100) 1
  let shownSubtitle :=
    if subtitle.isEmpty then
      s!"M = {m}, K = {cells}, bins = {binCount}, alpha = {formatRat alpha 3}"
    else subtitle
  return {
    title,
    subtitle := shownSubtitle,
    x := { label := quantity, scale := .quantitative (some ⟨0, cells.toFloat⟩) },
    y := { label := measure, scale := .quantitative none true },
    layers := #[
      Layer.from bandVertices
        { x := fun v => .number v.x,
          y := fun v => .number v.upper,
          x2 := fun v => some (.number v.x),
          y2 := fun v => some (.number v.lower) }
        (.band 1) .gray s!"{pct}% simultaneous band" (opacity := 0.22),
      Layer.from rows
        { x := fun r => .number r.low,
          x2 := fun r => some (.number r.high),
          y := fun r => .number r.count,
          y2 := fun _ => some (.number 0) }
        (.rect 2) .blue "Observed counts" (opacity := 0.85),
      Layer.from ruleRows
        { x := fun r => .number r.x1,
          y := fun r => .number r.y1,
          x2 := fun r => some (.number r.x2),
          y2 := fun r => some (.number r.y2) }
        (.rule 2) .orange "Uniform expectation" (dash := #[6, 4])
    ]
  }

/-- Plot a simultaneous ECDF difference calibration curve (Säilynoja, Bürkner,
and Vehtari 2022) to check whether simulated posterior ranks follow the uniform
distribution without choosing a histogram bin width. A well-calibrated sampler
keeps the empirical curve `ECDF(z) - z` near zero and completely inside the
shaded confidence oval across all fractional ranks `z ∈ [0, 1]`.

Computes the exact rational dynamic-programming simultaneous confidence band at
nominal error rate `alpha` over `cells` discrete rank positions, coloring the
curve blue when every point stays inside the band and purple when any point
exits it.

**Obligations.** Requires `cells ≥ 2`, non-empty `ranks` with every entry
`< cells`, and `0 < alpha < 1`. Invalid inputs return a `Plot` carrying a
non-empty `problem` diagnostic.

**Surface spelling.**
`Plot.rankECDF ranks (cells := 20) (alpha := 1 / 20)`. -/
@[api execution]
def Grammar.Plot.rankECDF (ranks : Array Nat) (cells : Nat)
    (alpha : Rat := 1 / 20) (calibrationSteps : Nat := 20)
    (title : String := "ECDF difference") (subtitle : String := "")
    (quantity : String := "Fractional rank z") (measure : String := "ECDF(z) - z") : Plot := Id.run do
  if cells < 2 then
    return { title, problem := "rankECDF requires at least 2 rank cells" }
  if ranks.isEmpty then
    return { title, problem := "rankECDF requires at least one rank observation" }
  if alpha ≤ 0 || 1 ≤ alpha then
    return { title, problem := "rankECDF requires 0 < alpha < 1" }
  if ranks.any (· ≥ cells) then
    return { title, problem := s!"rankECDF observed rank out of range [0, {cells - 1}]" }
  let m := ranks.size
  let cal := calibrateGamma alpha m cells calibrationSteps
  let counts := empiricalCounts ranks cells
  let ok := insideBands ranks cells cal.bands
  let mut pts : Array ECDFPoint := Array.mkEmpty (cells + 1)
  pts := pts.push { z := 0, diff := 0, bandLow := 0, bandHigh := 0 }
  for idx in [:cells - 1] do
    let i := idx + 1
    let zRat : Rat := (i : Rat) / (cells : Rat)
    let c := counts.getD idx 0
    let (lo, hi) := cal.bands.getD idx (0, m)
    let diffRat : Rat := (c : Rat) / (m : Rat) - zRat
    let loRat : Rat := (lo : Rat) / (m : Rat) - zRat
    let hiRat : Rat := (hi : Rat) / (m : Rat) - zRat
    pts := pts.push {
      z := ratToFloat zRat,
      diff := ratToFloat diffRat,
      bandLow := ratToFloat loRat,
      bandHigh := ratToFloat hiRat
    }
  pts := pts.push { z := 1, diff := 0, bandLow := 0, bandHigh := 0 }
  let zeroRule : Array RuleSegment := #[{ x1 := 0, y1 := 0, x2 := 1, y2 := 0 }]
  let statusText := if ok then "inside" else "outside"
  let covPct := formatRat (cal.coverage * 100) 1
  let shownSubtitle :=
    if subtitle.isEmpty then
      s!"M = {m}, K = {cells}, alpha = {formatRat alpha 3}, coverage = {formatRat cal.coverage 4}, status = {statusText}"
    else subtitle
  return {
    title,
    subtitle := shownSubtitle,
    x := { label := quantity, scale := .quantitative (some ⟨0, 1⟩) },
    y := { label := measure, scale := .quantitative none true },
    layers := #[
      Layer.from pts
        { x := fun p => .number p.z,
          y := fun p => .number p.bandHigh,
          x2 := fun p => some (.number p.z),
          y2 := fun p => some (.number p.bandLow) }
        (.band 1.2) .gray s!"Certified {covPct}% band" (opacity := 0.22),
      Layer.from zeroRule
        { x := fun r => .number r.x1,
          y := fun r => .number r.y1,
          x2 := fun r => some (.number r.x2),
          y2 := fun r => some (.number r.y2) }
        (.rule 1.5) .orange "Uniform reference" (dash := #[6, 4]),
      Layer.from pts
        { x := fun p => .number p.z,
          y := fun p => .number p.diff }
        (.path 2.2) (if ok then .blue else .purple) s!"Empirical ECDF diff ({statusText})"
    ]
  }

/-- One data point in a sandwich or divergence-bound plot, recording a
horizontal setting `x` (such as particle count `N`) together with lower and
upper bound values, an optional point estimate, and optional vertical error bars
around each bound.

**Obligations.** Every numeric coordinate present in a `BoundPoint` must be a
finite `Float`. When rendered on a logarithmic x-axis, `x` must be strictly
positive.

**Surface spelling.**
`{ x := 16, lower := -2.1, upper := -1.8, lowerErrorLow := some (-2.3), lowerErrorHigh := some (-1.9) }`. -/
@[api execution]
structure BoundPoint where
  x : Float
  lower : Float
  upper : Float
  estimate : Option Float := none
  lowerErrorLow : Option Float := none
  lowerErrorHigh : Option Float := none
  upperErrorLow : Option Float := none
  upperErrorHigh : Option Float := none
  label : String := ""
  deriving Inhabited, Repr

/-- Package a certified rational confidence interval `(lo, hi)` at horizontal
coordinate `x` (with an optional rational point estimate) as a `BoundPoint`
ready for `Plot.sandwich` or `Plot.divergenceBounds`.

Converts rational bounds to `Float` at the display boundary while keeping the
underlying interval certification in exact rational arithmetic.

**Obligations.** `x` must be finite.

**Surface spelling.**
`BoundPoint.ofInterval 32 (bettingBoundsBounded 0 10 xs (1 / 20)) (some (ratMean xs))`. -/
@[api execution]
def BoundPoint.ofInterval (x : Float) (bounds : Rat × Rat)
    (estimate : Option Rat := none) (label : String := "") : BoundPoint :=
  { x,
    lower := ratToFloat bounds.1,
    upper := ratToFloat bounds.2,
    estimate := estimate.map ratToFloat,
    label }

/-- Package a two-sided estimator sandwich (such as ELBO below log evidence and
EUBO above it, or SDOS and AIDE divergence bounds) into a `BoundPoint` when both
the lower and upper bounds are themselves estimated with certified rational
confidence intervals.

Uses `lowerEstimate` and `upperEstimate` as the main curve heights (falling
back to the outer endpoints of `lowerInterval` and `upperInterval`) and stores
both certified intervals as vertical error bars.

**Obligations.** `x` must be finite.

**Surface spelling.**
`BoundPoint.ofCertifiedSandwich 64 elboCI euboCI (some elboMean) (some euboMean)`. -/
@[api execution]
def BoundPoint.ofCertifiedSandwich (x : Float)
    (lowerInterval upperInterval : Rat × Rat)
    (lowerEstimate : Option Rat := none) (upperEstimate : Option Rat := none)
    (label : String := "") : BoundPoint :=
  { x,
    lower := ratToFloat (lowerEstimate.getD lowerInterval.1),
    upper := ratToFloat (upperEstimate.getD upperInterval.2),
    lowerErrorLow := some (ratToFloat lowerInterval.1),
    lowerErrorHigh := some (ratToFloat lowerInterval.2),
    upperErrorLow := some (ratToFloat upperInterval.1),
    upperErrorHigh := some (ratToFloat upperInterval.2),
    label }

/-- Convert an extended-real confidence interval into a finite `BoundPoint` for
plotting, returning `none` when either endpoint certifies `+∞` so infinite
bounds are skipped cleanly instead of producing nonfinite SVG coordinates.

**Obligations.** `x` must be finite.

**Surface spelling.**
`BoundPoint.ofExtended? 32 (extendedBettingBounds 0 10 xs (1 / 20))`. -/
@[api execution]
def BoundPoint.ofExtended? (x : Float) (bounds : ExtendedBound × ExtendedBound)
    (estimate : Option Rat := none) (label : String := "") : Option BoundPoint :=
  match bounds with
  | (.finite lo, .finite hi) => some (BoundPoint.ofInterval x (lo, hi) estimate label)
  | _ => none

def validateBoundPoint (p : BoundPoint) (logX : Bool) : Option String :=
  if !finiteFloat p.x || !finiteFloat p.lower || !finiteFloat p.upper then
    some "sandwich requires finite x, lower, and upper values"
  else if logX && p.x ≤ 0 then
    some "sandwich with logX requires strictly positive x values"
  else
    let optOk (o : Option Float) : Bool := match o with | none => true | some v => finiteFloat v
    if !optOk p.estimate || !optOk p.lowerErrorLow || !optOk p.lowerErrorHigh ||
        !optOk p.upperErrorLow || !optOk p.upperErrorHigh then
      some "sandwich requires finite estimate and error-bar coordinates"
    else none

/-- Plot lower and upper bounds bracketing a target quantity (such as ELBO and
EUBO bracketing log model evidence, or certified confidence intervals) across a
parameter such as particle count `N`, shading the gap between them so you can
see how tightly the bounds close as compute increases.

Draws paired lower and upper curves with points, a shaded band between them,
optional vertical error bars around each bound, an optional dashed point
estimate, and an optional horizontal reference line.

**Obligations.** `points` must be non-empty with finite coordinates. When
`logX := true`, every `p.x` must be strictly positive. Invalid inputs return a
`Plot` carrying a non-empty `problem` diagnostic.

**Surface spelling.**
`Plot.sandwich points (title := "Evidence sandwich") (lowerLegend := "ELBO") (upperLegend := "EUBO")`. -/
@[api execution]
def Grammar.Plot.sandwich (points : Array BoundPoint)
    (title : String := "Bound sandwich") (subtitle : String := "")
    (xLabel : String := "Particles N") (yLabel : String := "Value")
    (lowerLegend : String := "Lower bound") (upperLegend : String := "Upper bound")
    (bandLegend : String := "Certified gap")
    (estimateLegend : String := "Estimate")
    (reference : Option Float := none) (referenceLegend : String := "Reference")
    (logX : Bool := false) (includeZeroY : Bool := false) : Plot := Id.run do
  if points.isEmpty then
    return { title, problem := "sandwich requires at least one bound point" }
  for p in points do
    if let some err := validateBoundPoint p logX then
      return { title, problem := err }
  if let some ref := reference then
    if !finiteFloat ref then
      return { title, problem := "sandwich reference value must be finite" }
  let bandRows : Array BandVertex := points.map fun p =>
    { x := p.x, upper := max p.lower p.upper, lower := min p.lower p.upper }
  let mut layers : Array Layer := #[
    Layer.from bandRows
      { x := fun v => .number v.x,
        y := fun v => .number v.upper,
        x2 := fun v => some (.number v.x),
        y2 := fun v => some (.number v.lower) }
      (.band 0) .gray bandLegend (opacity := 0.20)
  ]
  if let some ref := reference then
    let xMin := points.foldl (fun acc p => min acc p.x) points[0]!.x
    let xMax := points.foldl (fun acc p => max acc p.x) points[0]!.x
    let refRules : Array RuleSegment := #[{ x1 := xMin, y1 := ref, x2 := xMax, y2 := ref }]
    layers := layers.push (Layer.from refRules
      { x := fun r => .number r.x1,
        y := fun r => .number r.y1,
        x2 := fun r => some (.number r.x2),
        y2 := fun r => some (.number r.y2) }
      (.rule 1.5) .green referenceLegend (dash := #[6, 4]))
  let mut loBars : Array RuleSegment := #[]
  let mut hiBars : Array RuleSegment := #[]
  let mut estPts : Array (Float × Float) := #[]
  for p in points do
    if let (some a, some b) := (p.lowerErrorLow, p.lowerErrorHigh) then
      loBars := loBars.push { x1 := p.x, y1 := a, x2 := p.x, y2 := b }
    if let (some a, some b) := (p.upperErrorLow, p.upperErrorHigh) then
      hiBars := hiBars.push { x1 := p.x, y1 := a, x2 := p.x, y2 := b }
    if let some e := p.estimate then
      estPts := estPts.push (p.x, e)
  if !loBars.isEmpty then
    layers := layers.push (Layer.from loBars
      { x := fun r => .number r.x1,
        y := fun r => .number r.y1,
        x2 := fun r => some (.number r.x2),
        y2 := fun r => some (.number r.y2) }
      (.rule 2) .blue "" (opacity := 0.65))
  if !hiBars.isEmpty then
    layers := layers.push (Layer.from hiBars
      { x := fun r => .number r.x1,
        y := fun r => .number r.y1,
        x2 := fun r => some (.number r.x2),
        y2 := fun r => some (.number r.y2) }
      (.rule 2) .orange "" (opacity := 0.65))
  layers := layers.push (Layer.from points
    { x := fun p => .number p.x,
      y := fun p => .number p.lower }
    (.path 2) .blue lowerLegend)
  layers := layers.push (Layer.from points
    { x := fun p => .number p.x,
      y := fun p => .number p.lower,
      label := fun p => p.label }
    (.point 3.5) .blue "")
  layers := layers.push (Layer.from points
    { x := fun p => .number p.x,
      y := fun p => .number p.upper }
    (.path 2) .orange upperLegend)
  layers := layers.push (Layer.from points
    { x := fun p => .number p.x,
      y := fun p => .number p.upper }
    (.point 3.5) .orange "")
  if !estPts.isEmpty then
    layers := layers.push (Layer.from estPts
      { x := fun p => .number p.1,
        y := fun p => .number p.2 }
      (.path 1.8) .purple estimateLegend (dash := #[4, 3]))
    layers := layers.push (Layer.from estPts
      { x := fun p => .number p.1,
        y := fun p => .number p.2 }
      (.point 3) .purple "")
  return {
    title,
    subtitle,
    x := { label := xLabel, scale := if logX then .log none 10 else .quantitative none false },
    y := { label := yLabel, scale := .quantitative none includeZeroY },
    layers
  }

/-- Plot certified upper and lower bounds on posterior approximation divergence
(such as ELBO/EUBO gaps or SDOS/AIDE bounds in nats) as a function of particle
count `N`, showing how quickly an approximate sampler approaches the exact
posterior toward zero divergence.

Specializes `Plot.sandwich` with a logarithmic x-axis (`logX := true`),
y-axis anchored at zero (`includeZeroY := true`), and a dashed zero-divergence
reference line.

**Obligations.** `points` must be non-empty with finite values and strictly
positive `x` when `logX := true`. Invalid inputs return a `Plot` carrying a
non-empty `problem` diagnostic.

**Surface spelling.**
`Plot.divergenceBounds points (title := "SMC KL divergence bounds") (lowerLegend := "SDOS lower") (upperLegend := "AIDE upper")`. -/
@[api execution]
def Grammar.Plot.divergenceBounds (points : Array BoundPoint)
    (title : String := "Divergence bounds") (subtitle : String := "")
    (xLabel : String := "Particles N") (yLabel : String := "Divergence (nats)")
    (lowerLegend : String := "Lower bound") (upperLegend : String := "Upper bound")
    (logX : Bool := true) : Plot :=
  Grammar.Plot.sandwich points
    (title := title)
    (subtitle := subtitle)
    (xLabel := xLabel)
    (yLabel := yLabel)
    (lowerLegend := lowerLegend)
    (upperLegend := upperLegend)
    (bandLegend := "Certified interval")
    (reference := some 0)
    (referenceLegend := "Zero divergence")
    (logX := logX)
    (includeZeroY := true)

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
