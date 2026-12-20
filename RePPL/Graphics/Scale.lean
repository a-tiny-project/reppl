module

public import RePPL.Graphics.Grammar
public import Std.Data.HashMap
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
import all Lean.DocString.Links
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.DocString.Links
import all Lean.Setup
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Setup
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Scale training pools every layer before projection. Explicit domains reject
out-of-domain data instead of silently cropping it. Display magnitudes are bounded
to keep subtraction and SVG decimal formatting finite. -/

set_option autoImplicit false

namespace RePPL.Graphics.Scale

/-- A display bound, not a restriction on the inference model's numbers. -/
def validNumber (x : Float) : Bool := !x.isNaN && !x.isInf && x.abs ≤ 1000000000000

inductive TrainedScale where
  | quantitative (domain : Grammar.Domain)
  | log (domain : Grammar.Domain) (base : Float)
  | categorical (labels : Array String) (indices : Std.HashMap String Nat)
  deriving Inhabited, Repr

def checkDomain (d : Grammar.Domain) : Except String Unit := do
  unless validNumber d.low && validNumber d.high && d.low < d.high do
    throw "quantitative domain requires finite increasing bounds within +/-1e12"

def checkLogDomain (d : Grammar.Domain) (base : Float) : Except String Unit := do
  unless validNumber base && base > 1 do
    throw "log scale base must be finite and greater than 1"
  unless validNumber d.low && validNumber d.high && d.low > 0 && d.low < d.high do
    throw "log domain requires finite positive increasing bounds within 1e12"

/-- Empty numeric data uses [0,1] (or [1, base] for log). Constant data gets a
nonzero span within display limits. An explicit category order is complete:
unknown categories are errors. -/
def trainScale (spec : Grammar.Scale) (values : Array Grammar.Value) :
    Except String TrainedScale := do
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
        | none =>
            do
              if noData then pure { low := 0, high := 1 }
              else
                let low := numbers.foldl min numbers[0]!
                let high := numbers.foldl max numbers[0]!
                if low < high then pure { low, high }
                else
                  let pad := max 1 (low.abs * 0.05)
                  pure { low := max (-1000000000000) (low - pad),
                         high := min 1000000000000 (high + pad) }
      checkDomain domain
      for x in numbers do
        unless domain.low ≤ x && x ≤ domain.high do
          throw "data or mark baseline lies outside the explicit domain"
      return .quantitative domain
  | .log explicit base =>
      unless validNumber base && base > 1 do
        throw "log scale base must be finite and greater than 1"
      let mut numbers : Array Float := #[]
      for value in values do
        match value with
        | .number x =>
            unless validNumber x && x > 0 do
              throw "log axis requires strictly positive finite values"
            numbers := numbers.push x
        | .category _ => throw "categorical value on a log axis"
      let domain ← match explicit with
        | some d => pure d
        | none =>
            if numbers.isEmpty then pure { low := 1, high := base }
            else
              let low := numbers.foldl min numbers[0]!
              let high := numbers.foldl max numbers[0]!
              if low < high then pure { low, high }
              else
                let lo := low / base
                let hi := min 1000000000000 (high * base)
                let lo := if lo > 0 && lo < hi then lo else low * 0.5
                let hi := if hi > lo then hi else min 1000000000000 (low * 2)
                pure { low := lo, high := hi }
      checkLogDomain domain base
      for x in numbers do
        unless domain.low ≤ x && x ≤ domain.high do
          throw "data or mark baseline lies outside the explicit log domain"
      return .log domain base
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
def TrainedScale.project (scale : TrainedScale) (value : Grammar.Value) : Except String Float := do
  match scale, value with
  | .quantitative d, .number x =>
      checkDomain d
      unless validNumber x && d.low ≤ x && x ≤ d.high do
        throw "value outside trained quantitative scale"
      return (x - d.low) / (d.high - d.low)
  | .log d base, .number x =>
      checkLogDomain d base
      unless validNumber x && d.low ≤ x && x ≤ d.high do
        throw "value outside trained log scale"
      let logLow := Float.log d.low
      let logHigh := Float.log d.high
      return (Float.log x - logLow) / (logHigh - logLow)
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
def _root_.RePPL.Graphics.Grammar.Plot.train (plot : Grammar.Plot) : Except String Scales := do
  unless plot.problem.isEmpty do throw plot.problem
  let mut xs := #[]
  let mut ys := #[]
  for layer in plot.layers do
    unless validNumber layer.opacity && 0 ≤ layer.opacity && layer.opacity ≤ 1 do
      throw "layer opacity must be finite and between 0 and 1"
    for seg in layer.dash do
      unless validNumber seg && seg ≥ 0 do
        throw "dash lengths must be finite and not negative"
    match layer.mark with
    | .bar baseline width =>
        unless validNumber baseline && validNumber width && width > 0 do
          throw "bar requires a finite baseline and positive width"
        ys := ys.push (.number baseline)
    | .point size | .path size | .rule size =>
        unless validNumber size && size > 0 do throw "mark size must be finite and positive"
    | .rect gap =>
        unless validNumber gap && gap ≥ 0 do throw "a rectangle's gap must be finite and not negative"
    | .band stroke =>
        unless validNumber stroke && stroke ≥ 0 do
          throw "band stroke width must be finite and not negative"
    | .polygon stroke fillOpacity =>
        unless validNumber stroke && stroke ≥ 0 do
          throw "polygon stroke width must be finite and not negative"
        unless validNumber fillOpacity && 0 ≤ fillOpacity && fillOpacity ≤ 1 do
          throw "polygon fill opacity must be finite and between 0 and 1"
    for row in layer.data do
      if let some op := row.opacity then
        unless validNumber op && 0 ≤ op && op ≤ 1 do
          throw "datum opacity must be finite and between 0 and 1"
      if let some sz := row.size then
        unless validNumber sz && sz > 0 do
          throw "datum size must be finite and positive"
      xs := xs.push row.x
      ys := ys.push row.y
      if let some x := row.x2 then xs := xs.push x
      if let some y := row.y2 then ys := ys.push y
      match layer.mark with
      | .rect _ | .rule _ | .band _ =>
          unless row.x2.isSome && row.y2.isSome do
            throw "rectangle, rule, and band marks require x2 and y2"
      | _ => pure ()
  return { x := ← trainScale plot.x.scale xs, y := ← trainScale plot.y.scale ys }

end RePPL.Graphics.Scale

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
