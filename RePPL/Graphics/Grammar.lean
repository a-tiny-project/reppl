module

public import RePPL.Api
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Suppose we want to compare samples from two inference algorithms. We can
keep each sample in the form the algorithm returns it and give `Layer.from` a
function for each coordinate we want to plot. We can then superimpose the two
layers on the same axes, put the plots side by side, or vary a parameter of
the model and plot the result for each setting. -/

set_option autoImplicit false

namespace RePPL.Graphics.Grammar

/-- A coordinate is either a number (e.g. a log likelihood) or a category
(e.g. the name of an inference algorithm). -/
inductive Value where
  | number (value : Float)
  | category (label : String)
  deriving Inhabited, Repr

/-- The range of values to display on a numeric axis. Both endpoints must be
finite and `low < high`. -/
structure Domain where
  low : Float
  high : Float
  deriving Inhabited, Repr

/-- How to place values along an axis. A quantitative scale spaces numbers
linearly. A logarithmic scale spaces powers of `base` evenly. Its domain must
be positive and its base finite and greater than one. For either scale we can
specify the domain or infer it from the data.

A categorical scale gives each label the same amount of space. For example,
`.categorical #["exact", "bootstrap"]` puts these two labels first, followed
by any others in the data. -/
@[api execution]
inductive Scale where
  | quantitative (domain : Option Domain := none) (includeZero : Bool := false)
  | log (domain : Option Domain := none) (base : Float := 10)
  | categorical (order : Array String := #[])
  deriving Inhabited, Repr

/-- An axis pairs a label with a scale. For example, `{ label := "Evidence",
scale := .log }` takes positive, finite numbers. A categorical axis takes
labels. -/
@[api execution]
structure Axis where
  label : String := ""
  scale : Scale := .quantitative
  deriving Inhabited, Repr

/-- The coordinates and appearance of one observation after applying `Aes`.
Rows from different types of data can now appear in the same plot. -/
structure Datum where
  x : Value
  y : Value
  x2 : Option Value := none
  y2 : Option Value := none
  label : String := ""
  opacity : Option Float := none
  size : Option Float := none
  deriving Inhabited, Repr

/-- Which functions of a row to plot. For example, given pairs of floats we
can take `x := fun r => .number r.1` and `y := fun r => .number r.2`. We can
also choose a label, opacity and size as functions of the row.

A rule, rectangle or band requires a second pair of coordinates on every row.
Each numeric coordinate must be finite, opacity must lie in `[0, 1]` and size
must be positive. -/
@[api execution]
structure Aes (α : Type) where
  x : α → Value
  y : α → Value
  x2 : α → Option Value := fun _ => none
  y2 : α → Option Value := fun _ => none
  label : α → String := fun _ => ""
  opacity : α → Option Float := fun _ => none
  size : α → Option Float := fun _ => none

/-- The color of a layer. The notebook supplies light and dark variants of
each of the five colors. -/
@[api execution]
inductive Color where
  | blue | orange | green | purple | gray
  deriving Inhabited, Repr, BEq

/-- How to draw a sequence of observations. For example, we can plot samples
as points, connect evaluations of a density with a path, and shade the region
between two quantile curves with a band. A rule, rectangle or band uses both
pairs of coordinates on each row.

Radii and widths must be positive. Gaps and stroke widths may also be zero.
All must be finite. A polygon's fill opacity lies in `[0, 1]`. -/
@[api execution]
inductive Mark where
  | point (radius : Float := 4)
  | path (width : Float := 2)
  | bar (baseline : Float := 0) (width : Float := 24)
  | rect (gap : Float := 0)
  | rule (width : Float := 2)
  | band (stroke : Float := 0)
  | polygon (stroke : Float := 1.5) (fillOpacity : Float := 0.18)
  deriving Inhabited, Repr

/-- A set of observations drawn with the same mark. A plot can contain several
layers, e.g. posterior samples and a reference density. Each row must supply
the coordinates the mark requires on the plot's scales.

Opacity ranges from zero to one. Each length in a dash pattern must be finite
and nonnegative. -/
@[api execution]
structure Layer where
  mark : Mark := .point
  data : Array Datum := #[]
  color : Color := .blue
  legend : String := ""
  opacity : Float := 1
  dash : Array Float := #[]
  deriving Inhabited, Repr

/-- Apply `aes` to each row and collect the resulting observations in a layer.
For example, if `rows` is an array of pairs of floats, we can draw a
scatterplot with

```lean
Layer.from rows
  { x := fun r => .number r.1, y := fun r => .number r.2 }
  .point .blue "Samples"
``` -/
@[api execution]
def Layer.from {α : Type} (rows : Array α) (aes : Aes α) (mark : Mark := .point)
    (color : Color := .blue) (legend : String := "")
    (opacity : Float := 1) (dash : Array Float := #[]) : Layer :=
  { mark,
    color,
    legend,
    opacity,
    dash,
    data := rows.map fun row =>
      { x := aes.x row,
        y := aes.y row,
        x2 := aes.x2 row,
        y2 := aes.y2 row,
        label := aes.label row,
        opacity := aes.opacity row,
        size := aes.size row } }

/-- A set of layers drawn on the same pair of axes. A plot occupies one panel
of a `Figure`. We can also give a single plot directly to `#show`. -/
@[api execution]
structure Plot where
  title : String := ""
  subtitle : String := ""
  x : Axis := {}
  y : Axis := {}
  layers : Array Layer := #[]
  /-- If the plot could not be constructed, supply the reason here. The
  renderer reports the error and leaves the plot undrawn. -/
  problem : String := ""
  deriving Inhabited, Repr

/-- A grid of plots with a common title and description. `columns` gives the
number of plots in each full row. The column count and both panel dimensions
must be positive. -/
@[api execution]
structure Figure where
  title : String := ""
  description : String := ""
  plots : Array Plot := #[]
  columns : Nat := 1
  panelWidth : Nat := 480
  panelHeight : Nat := 380
  deriving Inhabited, Repr

/-- One parameter we can vary in a `Family` of figures. `values` gives the
labels in order. There must be at least one label and `initial` must index one
of them, starting at zero. -/
@[api execution]
structure Control where
  name : String
  values : Array String
  initial : Nat := 0
  deriving Inhabited, Repr

/-- A figure for each combination of parameter values. Moving a slider selects
a precomputed figure, so we can inspect the effect of changing a parameter
without rerunning inference.

There is one frame for each choice of a value from each control. The last
control varies fastest. A single `Figure` coerces to a family with one frame
and no controls. -/
@[api execution]
structure Family where
  controls : Array Control := #[]
  frames : Array Figure := #[]
  deriving Inhabited, Repr

/-- Wrap a single static `Figure` as a one-frame `Family` with no interactive
controls. -/
def Figure.family (figure : Figure) : Family := { frames := #[figure] }

instance : Coe Figure Family := ⟨Figure.family⟩

/-- Wrap a single `Plot` as a one-panel `Figure`. -/
def Plot.figure (plot : Plot) : Figure := { plots := #[plot] }

instance : Coe Plot Figure := ⟨Plot.figure⟩

/-- Format a parameter setting of type `α` as a short display string for an
interactive `Control` slider or selector. -/
class Label (α : Type) where
  label : α → String

instance : Label String := ⟨id⟩
instance : Label Nat := ⟨toString⟩
instance : Label Int := ⟨toString⟩
instance : Label Bool := ⟨toString⟩

/-- Add an outer parameter to a family of figures. For example, if `body`
varies the number of particles, `Family.overM "noise" noiseLevels body` lets
us vary both the noise level and the number of particles.

We run `body` once per value, in order. Supply a nonempty array of values with
a `Label` instance and a valid initial index. Each call must return the same
inner controls. We take these controls from the first family and concatenate
the frames of all the families. -/
@[api execution]
def Family.overM {m : Type → Type} [Monad m] {α : Type} [Label α] (name : String)
    (values : Array α) (body : α → m Family) (initial : Nat := 0) : m Family := do
  let parts ← values.mapM body
  return {
    controls :=
      #[{ name, values := values.map Label.label, initial }] ++
        (parts[0]?.map (·.controls)).getD #[]
    frames := parts.flatMap (·.frames) }

/-- Add a parameter to a family computed by a pure function. As in
`Family.overM`, supply a nonempty array of labeled values and return the same
inner controls for every setting. -/
@[api execution]
def Family.over {α : Type} [Label α] (name : String) (values : Array α) (body : α → Family)
    (initial : Nat := 0) : Family :=
  Id.run (Family.overM name values (fun value => pure (body value)) initial)

/-- Run `figure` once for each parameter value, in order, and give the reader
a slider to choose among the results. For example, `figure` can simulate
observations at each noise level in `IO` and plot the resulting posterior.

Supply a nonempty array of values with a `Label` instance and an initial index
less than `values.size`. -/
@[api execution]
def Figure.sweepM {m : Type → Type} [Monad m] {α : Type} [Label α] (name : String)
    (values : Array α) (figure : α → m Figure) (initial : Nat := 0) : m Family :=
  Family.overM name values (fun value => return (← figure value).family) initial

/-- Plot a pure function of one parameter at each of a nonempty array of
labeled values. For example, `Figure.sweep "sigma" #[0.5, 1.0, 2.0] plot
(initial := 1)` first displays `plot 1.0`. -/
@[api execution]
def Figure.sweep {α : Type} [Label α] (name : String) (values : Array α) (figure : α → Figure)
    (initial : Nat := 0) : Family :=
  Family.over name values (fun value => (figure value).family) initial

/-- Divide the interval from `low` to `high` into `count` equal parts and
return the `count + 1` endpoints. For example, `grid 0 1 100` gives 101 inputs
at which to evaluate a density. Supply finite endpoints. If `count` is zero
the result is `#[low]`. -/
@[api execution]
def grid (low high : Float) (count : Nat) : Array Float :=
  if count == 0 then #[low]
  else (Array.range (count + 1)).map fun i => low + (high - low) * i.toFloat / count.toFloat

def poolDomain (values : Array Float) : Option Domain :=
  if values.isEmpty then none
  else
    let low := values.foldl min values[0]!
    let high := values.foldl max values[0]!
    if low < high then some { low, high }
    else
      let pad := max 1 (low.abs * 0.05)
      some { low := max (-1000000000000) (low - pad),
             high := min 1000000000000 (high + pad) }

def poolLogDomain (values : Array Float) (base : Float) : Option Domain :=
  let positive := values.filter (· > 0)
  if positive.isEmpty || !(base > 1) || base.isNaN || base.isInf then none
  else
    let low := positive.foldl min positive[0]!
    let high := positive.foldl max positive[0]!
    if low < high then some { low, high }
    else
      let lo := low / base
      let hi := min 1000000000000 (high * base)
      let lo := if lo > 0 && lo < hi then lo else low * 0.5
      let hi := if hi > lo then hi else min 1000000000000 (low * 2)
      if lo > 0 && lo < hi then some { low := lo, high := hi } else none

def finiteDisplay (x : Float) : Bool :=
  !x.isNaN && !x.isInf && x.abs ≤ 1000000000000

/-- Use the same numeric ranges in corresponding panels across all frames.
This lets us see how far a distribution moves as we vary a parameter. Each
panel should plot the same quantities on the same kinds of scales across
frames.

We pool the data and any explicit bounds for each axis, accounting for
`includeZero` and the base of a log scale. By default we do this for every
panel. Pass `panels := some #[0, 1]` to share ranges only for the first two
panels. -/
@[api execution]
def Family.withSharedScales (family : Family) (panels : Option (Array Nat) := none) : Family := Id.run do
  let maxPlots := family.frames.foldl (fun n frame => max n frame.plots.size) 0
  let mut xDomains : Array (Option Domain) := Array.replicate maxPlots none
  let mut yDomains : Array (Option Domain) := Array.replicate maxPlots none
  for idx in [:maxPlots] do
    let keep := match panels with
      | none => true
      | some chosen => chosen.contains idx
    if keep then
      let mut xQuant := true
      let mut yQuant := true
      let mut xLog : Option Float := none
      let mut yLog : Option Float := none
      let mut xs : Array Float := #[]
      let mut ys : Array Float := #[]
      for frame in family.frames do
        if let some plot := frame.plots[idx]? then
          match plot.x.scale with
          | .quantitative explicit includeZero =>
              if includeZero then xs := xs.push 0
              if let some d := explicit then
                if finiteDisplay d.low then xs := xs.push d.low
                if finiteDisplay d.high then xs := xs.push d.high
          | .log explicit base =>
              xQuant := false
              if xLog.isNone then xLog := some base
              if let some d := explicit then
                if finiteDisplay d.low && d.low > 0 then xs := xs.push d.low
                if finiteDisplay d.high && d.high > 0 then xs := xs.push d.high
          | .categorical _ => xQuant := false
          match plot.y.scale with
          | .quantitative explicit includeZero =>
              if includeZero then ys := ys.push 0
              if let some d := explicit then
                if finiteDisplay d.low then ys := ys.push d.low
                if finiteDisplay d.high then ys := ys.push d.high
          | .log explicit base =>
              yQuant := false
              if yLog.isNone then yLog := some base
              if let some d := explicit then
                if finiteDisplay d.low && d.low > 0 then ys := ys.push d.low
                if finiteDisplay d.high && d.high > 0 then ys := ys.push d.high
          | .categorical _ => yQuant := false
          for layer in plot.layers do
            if let .bar baseline _ := layer.mark then
              if finiteDisplay baseline then ys := ys.push baseline
            for row in layer.data do
              if let .number v := row.x then
                if finiteDisplay v then xs := xs.push v
              if let some (.number v) := row.x2 then
                if finiteDisplay v then xs := xs.push v
              if let .number v := row.y then
                if finiteDisplay v then ys := ys.push v
              if let some (.number v) := row.y2 then
                if finiteDisplay v then ys := ys.push v
      if xQuant then xDomains := xDomains.set! idx (poolDomain xs)
      else if let some base := xLog then xDomains := xDomains.set! idx (poolLogDomain xs base)
      if yQuant then yDomains := yDomains.set! idx (poolDomain ys)
      else if let some base := yLog then yDomains := yDomains.set! idx (poolLogDomain ys base)
  let frames := family.frames.map fun frame =>
    { frame with
      plots := frame.plots.mapIdx fun idx plot =>
        let xScale := match plot.x.scale, xDomains.getD idx none with
          | .quantitative _ includeZero, some d => .quantitative (some d) includeZero
          | .log _ base, some d => .log (some d) base
          | scale, _ => scale
        let yScale := match plot.y.scale, yDomains.getD idx none with
          | .quantitative _ includeZero, some d => .quantitative (some d) includeZero
          | .log _ base, some d => .log (some d) base
          | scale, _ => scale
        { plot with
          x := { plot.x with scale := xScale },
          y := { plot.y with scale := yScale } } }
  return { family with frames }

end RePPL.Graphics.Grammar

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
