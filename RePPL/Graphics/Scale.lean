import RePPL.Graphics.Grammar
import Std.Data.HashMap

/-! Scale training pools every layer before projection. Explicit domains reject
out-of-domain data instead of silently cropping it. Display magnitudes are bounded
to keep subtraction and SVG decimal formatting finite. -/

set_option autoImplicit false

namespace RePPL.Graphics

/-- A display bound, not a restriction on the inference model's numbers. -/
def validNumber (x : Float) : Bool :=
  !x.isNaN && !x.isInf && x.abs ≤ 1000000000000

inductive TrainedScale where
  | quantitative (domain : Domain)
  | categorical (labels : Array String) (indices : Std.HashMap String Nat)
  deriving Inhabited, Repr

private def checkDomain (d : Domain) : Except String Unit := do
  unless validNumber d.low && validNumber d.high && d.low < d.high do
    throw "quantitative domain requires finite increasing bounds within +/-1e12"

/-- Empty numeric data uses [0,1]. Constant data gets a nonzero span within display limits.
An explicit category order is complete: unknown categories are errors. -/
def trainScale (spec : Scale) (values : Array Value) : Except String TrainedScale := do
  match spec with
  | .quantitative explicit includeZero =>
    let mut numbers : Array Float := #[]
    for value in values do
      match value with
      | .number x =>
        unless validNumber x do throw "nonfinite or oversized display value"
        numbers := numbers.push x
      | .category _ => throw "categorical value on a quantitative axis"
    let noData := numbers.isEmpty
    if includeZero then numbers := numbers.push 0
    let domain ← match explicit with
      | some d => pure d
      | none => do
        if noData then pure { low := 0, high := 1 }
        else
          let low := numbers.foldl min numbers[0]!
          let high := numbers.foldl max numbers[0]!
          if low < high then pure { low, high }
          else
            let pad := max 1 (low.abs * 0.05)
            pure { low := max (-1000000000000) (low - pad), high := min 1000000000000 (high + pad) }
    checkDomain domain
    for x in numbers do
      unless domain.low ≤ x && x ≤ domain.high do
        throw "data or mark baseline lies outside the explicit domain"
    return .quantitative domain
  | .categorical order =>
    let mut labels := order
    let mut indices : Std.HashMap String Nat := {}
    for label in order do
      if indices.contains label then throw "duplicate category in explicit order"
      indices := indices.insert label indices.size
    for value in values do
      match value with
      | .number _ => throw "quantitative value on a categorical axis"
      | .category label =>
        if !indices.contains label then
          if !order.isEmpty then throw s!"category absent from explicit order: {label}"
          indices := indices.insert label labels.size
          labels := labels.push label
    return .categorical labels indices

/-- Unit coordinates. Categorical coordinates are centered in equally sized bands. -/
def TrainedScale.project (scale : TrainedScale) (value : Value) : Except String Float := do
  match scale, value with
  | .quantitative d, .number x =>
    checkDomain d
    unless validNumber x && d.low ≤ x && x ≤ d.high do
      throw "value outside trained quantitative scale"
    return (x - d.low) / (d.high - d.low)
  | .categorical labels indices, .category label =>
    match indices[label]? with
    | some index => return (index.toFloat + 0.5) / labels.size.toFloat
    | none => throw s!"unknown category: {label}"
  | _, _ => throw "value and trained scale have different kinds"

structure Scales where
  x : TrainedScale
  y : TrainedScale
  deriving Inhabited, Repr

/-- Training includes interval/rectangle endpoints and bar baselines. -/
def Plot.train (plot : Plot) : Except String Scales := do
  let mut xs := #[]
  let mut ys := #[]
  for layer in plot.layers do
    match layer.mark with
    | .bar baseline width =>
      unless validNumber baseline && validNumber width && width > 0 do
        throw "bar requires a finite baseline and positive width"
      ys := ys.push (.number baseline)
    | .point size | .path size | .rule size =>
      unless validNumber size && size > 0 do throw "mark size must be finite and positive"
    | .rect => pure ()
    for row in layer.data do
      xs := xs.push row.x
      ys := ys.push row.y
      if let some x := row.x2 then xs := xs.push x
      if let some y := row.y2 then ys := ys.push y
      match layer.mark with
      | .rect | .rule _ =>
        unless row.x2.isSome && row.y2.isSome do
          throw "rectangle and rule marks require x2 and y2"
      | _ => pure ()
  return { x := ← trainScale plot.x.scale xs, y := ← trainScale plot.y.scale ys }

end RePPL.Graphics
