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

/-! A small data grammar for offline figures. Data preparation stays in ordinary
Lean functions. Aesthetic mappings erase the row type only at the layer boundary. -/

set_option autoImplicit false

namespace RePPL.Graphics.Grammar

/-- One coordinate value plotted on an axis: either a continuous floating-point
number (`.number`) or a named discrete category (`.category`). -/
inductive Value where
  | number (value : Float)
  | category (label : String)
  deriving Inhabited, Repr

/-- Explicit numeric endpoints `[low, high]` fixing the visible range of a
quantitative or logarithmic plot axis. -/
structure Domain where
  low : Float
  high : Float
  deriving Inhabited, Repr

/-- How raw data values are placed along a plot axis: linearly for continuous
quantities (`quantitative`), logarithmically for positive scales spanning orders
of magnitude (`log`), or as evenly spaced slots for discrete labels
(`categorical`).

**Obligations.** Any explicit `Domain` in `.quantitative (some d)` must satisfy
finite `low < high`. In `.log (some d) base`, `base` must be finite and greater
than `1` with `0 < low < high`. In `.categorical order`, listed categories
appear in the given order before any unlisted labels encountered in the data.

**Surface spelling.** `{ label := "Evidence", scale := .log }`,
`{ label := "Count", scale := .quantitative none true }`, or
`{ label := "Model", scale := .categorical #["exact", "bootstrap"] }`. -/
@[api execution]
inductive Scale where
  | quantitative (domain : Option Domain := none) (includeZero : Bool := false)
  | log (domain : Option Domain := none) (base : Float := 10)
  | categorical (order : Array String := #[])
  deriving Inhabited, Repr

/-- Display settings for one coordinate axis of a `Plot`, pairing a human-facing
axis `label` with its `Scale` mapping.

**Obligations.** Every datum projected onto this axis must match the scale kind
(`Value.number` for quantitative or logarithmic scales, `Value.category` for
categorical scales) and carry finite numbers.

**Surface spelling.** `x := { label := "Run" }` or
`y := { label := "Evidence", scale := .quantitative none true }`. -/
@[api execution]
structure Axis where
  label : String := ""
  scale : Scale := .quantitative
  deriving Inhabited, Repr

/-- One erased plot row ready for rendering, holding primary coordinates
(`x`, `y`), optional secondary endpoints (`x2`, `y2`) for intervals, rules, and
bands, plus optional text `label`, `opacity`, and `size` overrides. -/
structure Datum where
  x : Value
  y : Value
  x2 : Option Value := none
  y2 : Option Value := none
  label : String := ""
  opacity : Option Float := none
  size : Option Float := none
  deriving Inhabited, Repr

/-- Recipe mapping each typed simulation or data record `α` onto visual plot
channels: primary coordinates (`x`, `y`), optional interval endpoints
(`x2`, `y2`), optional text `label`, and optional per-point `opacity` and
`size`.

Separating data preparation from `Aes` lets you keep simulation outputs in
ordinary Lean structures and map them to geometry only at the `Layer.from`
boundary.

**Obligations.** `x2` and `y2` must return `some _` on every row when paired
with `Mark.rule`, `Mark.rect`, or `Mark.band`. Numeric coordinates must be
finite `Float`s, `opacity` must lie in `[0, 1]`, and `size` must be positive.

**Surface spelling.**
`{ x := fun row => .number row.1.toFloat, y := fun row => .number row.2 }`. -/
@[api execution]
structure Aes (α : Type) where
  x : α → Value
  y : α → Value
  x2 : α → Option Value := fun _ => none
  y2 : α → Option Value := fun _ => none
  label : α → String := fun _ => ""
  opacity : α → Option Float := fun _ => none
  size : α → Option Float := fun _ => none

/-- Theme-aware series color distinguishing data layers (such as observed
samples, exact reference curves, and confidence bands) across both light and
dark notebook themes.

**Obligations.** Choose from the five palette constructors (`.blue`, `.orange`,
`.green`, `.purple`, `.gray`). External CSS color strings are not accepted.

**Surface spelling.** Passed to `Layer.from`, for example `.point .blue
"Bootstrap"` or `.rule .orange "Derived filter"`. -/
@[api execution]
inductive Color where
  | blue | orange | green | purple | gray
  deriving Inhabited, Repr, BEq

/-- Visual shape drawn for each row of a `Layer`: scatter `point`, connected
`path`, vertical `bar`, interval `rect` (such as histogram bins), straight
segment `rule`, shaded confidence ribbon `band`, or closed `polygon` (such as
covariance ellipses).

**Obligations.** `Mark.rule`, `Mark.rect`, and `Mark.band` require both `x2`
and `y2` endpoints on every datum in the layer. Radii, widths, strokes, and
gaps must be finite and nonnegative (`point`, `path`, `rule`, and `bar` widths
must be strictly positive), and `polygon` `fillOpacity` must lie in `[0, 1]`.

**Surface spelling.** Passed to `Layer.from`, for example `.point`, `.path 2`,
`.bar 0 24`, `.rect 2`, `.rule`, `.band 0`, or `.polygon 1.5 0.18`. -/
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

/-- One visual series overlaid inside a `Plot` (such as posterior draws, a true
reference curve, or a shaded credible band), pairing a geometric `Mark` with
projected `Datum` rows, a palette `Color`, an optional `legend` entry, `opacity`
in `[0, 1]`, and an optional stroke `dash` pattern.

**Obligations.** Every datum must supply coordinates compatible with the plot's
axis scales and any endpoints required by `mark`. `opacity` must lie in
`[0, 1]` and every entry of `dash` must be finite and nonnegative.

**Surface spelling.** Usually built with `Layer.from rows aes mark color legend`
inside a `Plot`'s `layers := #[...]` array. -/
@[api execution]
structure Layer where
  mark : Mark := .point
  data : Array Datum := #[]
  color : Color := .blue
  legend : String := ""
  opacity : Float := 1
  dash : Array Float := #[]
  deriving Inhabited, Repr

/-- Turn an array of typed records `rows : Array α` into a plot `Layer` by
projecting each row through aesthetic mapping `aes` and styling the result with
`mark`, `color`, optional `legend`, `opacity`, and stroke `dash` pattern.

**Obligations.** All coordinates emitted by `aes` must be finite and satisfy
the endpoint requirements of `mark`. `opacity` must lie in `[0, 1]` and `dash`
entries must be finite and nonnegative.

**Surface spelling.**
`Layer.from rows { x := fun r => .number r.1, y := fun r => .number r.2 } .point .blue "Samples"`. -/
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

/-- One coordinate chart panel displaying one or more overlaid data `layers` on
shared `x` and `y` axes, with optional `title` and `subtitle`. Setting `problem`
to a non-empty message halts rendering and displays that diagnostic instead of
drawing a misleading chart.

**Obligations.** Every layer's data must conform to the `x` and `y` scales with
finite numeric values, and `problem` must be empty for rendering to succeed.

**Surface spelling.** Constructed as a record inside `Figure.plots := #[{ ... }]`
or coerced directly to a single-panel `Figure` inside `#show`. -/
@[api execution]
structure Plot where
  title : String := ""
  subtitle : String := ""
  x : Axis := {}
  y : Axis := {}
  layers : Array Layer := #[]
  /-- Why the plot could not be made. A plot with a problem is not drawn:
  rendering fails with this text. -/
  problem : String := ""
  deriving Inhabited, Repr

/-- A multi-panel visual figure arranging one or more `plots` in a `columns`-wide
grid with an optional shared `title`, accessible `description`, and panel size
(`panelWidth`, `panelHeight`).

**Obligations.** `columns`, `panelWidth`, and `panelHeight` must be positive,
and every panel in `plots` must render without errors.

**Surface spelling.** Returned from `#show` or `Figure.sweepM`:
`{ title := "Evidence of eight observations", plots := #[...] }`. -/
@[api execution]
structure Figure where
  title : String := ""
  description : String := ""
  plots : Array Plot := #[]
  columns : Nat := 1
  panelWidth : Nat := 480
  panelHeight : Nat := 380
  deriving Inhabited, Repr

/-- One interactive slider or selector attached to a `Family` of figures,
showing the parameter `name`, ordered choice labels `values`, and the `initial`
selected position so readers can scrub across parameter settings in the browser.

**Obligations.** `values` must be non-empty and `initial < values.size`.

**Surface spelling.** Constructed automatically by `Figure.sweep`,
`Figure.sweepM`, `Family.over`, and `Family.overM`. -/
@[api execution]
structure Control where
  name : String
  values : Array String
  initial : Nat := 0
  deriving Inhabited, Repr

/-- An interactive figure family holding precomputed `Figure` frames indexed by
zero or more slider `controls`, so readers can explore how posteriors,
predictions, or diagnostics change across parameter settings without waiting for
re-simulation.

Frames are stored in row-major order across `controls` (the last control varies
fastest). A static `Figure` coerces automatically to a single-frame `Family`
with no controls.

**Obligations.** `frames.size` must equal the product of `c.values.size` over
all `c` in `controls`, and every frame must render cleanly.

**Surface spelling.** Built with `Figure.sweep`, `Figure.sweepM`, `Family.over`,
or `Family.overM`, and displayed with `#show (name := "...") ...`. -/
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

/-- Add an outer interactive slider `name` over `values` around an effectful
figure-family builder `body` (such as one calling compiled samplers in `IO`),
letting you build multi-control interactive sweeps.

Executes `body` once per setting in `values` order and flattens the resulting
sub-families in row-major order.

**Obligations.** `α` must have a `Label` instance, `values` must be non-empty,
and every call to `body` must produce the same inner `controls` shape so the
total frame count equals the product of all control sizes.

**Surface spelling.**
`Family.overM "noise" #[0.1, 0.5, 1.0] (initial := 1) fun r => do ...`. -/
@[api execution]
def Family.overM {m : Type → Type} [Monad m] {α : Type} [Label α] (name : String)
    (values : Array α) (body : α → m Family) (initial : Nat := 0) : m Family := do
  let parts ← values.mapM body
  return {
    controls :=
      #[{ name, values := values.map Label.label, initial }] ++
        (parts[0]?.map (·.controls)).getD #[]
    frames := parts.flatMap (·.frames) }

/-- Add an outer interactive slider `name` over `values` around a pure
figure-family builder `body`, tabulating a multi-control interactive sweep
without `IO` effects.

Pure counterpart of `Family.overM`.

**Obligations.** `α` must have a `Label` instance and every call to `body` must
share the same inner `controls` shape.

**Surface spelling.**
`Family.over "prior" #[1, 2, 4] (initial := 0) fun k => ...`. -/
@[api execution]
def Family.over {α : Type} [Label α] (name : String) (values : Array α) (body : α → Family)
    (initial : Nat := 0) : Family :=
  Id.run (Family.overM name values (fun value => pure (body value)) initial)

/-- Sweep a parameter `name` across `values` by running an effectful simulation
and plotting function (`α → m Figure`) at each setting, producing a one-slider
interactive `Family` you can inspect with `#show`.

**Obligations.** `α` must have a `Label` instance, `values` must be non-empty,
and `initial < values.size`. Effects execute once per setting in `values` order.

**Surface spelling.**
`Figure.sweepM "observation noise" #[0.1, 0.25, 0.5, 1, 2] (initial := 2) fun r => do ...`. -/
@[api execution]
def Figure.sweepM {m : Type → Type} [Monad m] {α : Type} [Label α] (name : String)
    (values : Array α) (figure : α → m Figure) (initial : Nat := 0) : m Family :=
  Family.overM name values (fun value => return (← figure value).family) initial

/-- Sweep a parameter `name` across `values` using a pure plotting function
(`α → Figure`), producing a one-slider interactive `Family` without `IO`
effects.

Pure counterpart of `Figure.sweepM`.

**Obligations.** `α` must have a `Label` instance, `values` must be non-empty,
and `initial < values.size`.

**Surface spelling.**
`Figure.sweep "sigma" #[0.5, 1.0, 2.0] (initial := 1) fun s => ...`. -/
@[api execution]
def Figure.sweep {α : Type} [Label α] (name : String) (values : Array α) (figure : α → Figure)
    (initial : Nat := 0) : Family :=
  Family.over name values (fun value => (figure value).family) initial

/-- Generate `count + 1` evenly spaced numbers from `low` through `high`
inclusive (or `#[low]` when `count == 0`), useful for evaluating smooth density
curves, reference functions, or parameter grids.

**Obligations.** `low` and `high` must be finite `Float` values.

**Surface spelling.** `for x in grid (-3) 3 120 do ...` or
`Layer.from (grid 0 1 100) { x := ..., y := ... } .path`. -/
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

/-- Lock axis ranges across every frame of an interactive `Family` so moving a
slider lets you compare distribution shifts directly on fixed coordinates
instead of having axes rescale on each frame.

Pools quantitative and logarithmic domains across all frames for every panel
position when `panels` is `none`, or only for the zero-based panel indices
listed in `some indices`.

**Obligations.** Every frame in the family should share the same panel layout.
Existing explicit domains, `includeZero` settings, and log bases are preserved
in the pooled bounds.

**Surface spelling.** `family.withSharedScales` or
`family.withSharedScales (panels := some #[0, 1])`. -/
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
