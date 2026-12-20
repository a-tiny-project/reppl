module

public import RePPL.Graphics.Scale
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Setup
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Setup
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Deterministic standalone SVG. Only display geometry uses Float. Layer order
is painter order; paths preserve row order without sorting or aggregation.

Colors are CSS custom properties with a fallback, set through `style`, so a
file opened alone shows the fallbacks and a page that inlines it can supply its
own. A family is one SVG holding every frame, of which only the initial one is
displayed; the controls are listed as JSON in a `metadata` element. -/

set_option autoImplicit false

namespace RePPL.Graphics.SVG

/-- Escape XML markup and replace characters disallowed by XML 1.0. -/
def escape (text : String) : String :=
  if !text.any (fun c =>
      c == '&' || c == '<' || c == '>' || c == '"' || c == '\'' ||
        (c.toNat < 32 && c != '\n' && c != '\t' && c != '\r') ||
        c.toNat == 65534 || c.toNat == 65535) then
    text
  else
    text.foldl (init := "") fun acc c =>
      match c with
      | '&' => acc ++ "&amp;"
      | '<' => acc ++ "&lt;"
      | '>' => acc ++ "&gt;"
      | '"' => acc ++ "&quot;"
      | '\'' => acc ++ "&apos;"
      | _ =>
          if c.toNat < 32 && c != '\n' && c != '\t' && c != '\r' ||
              c.toNat == 65534 ||
              c.toNat == 65535 then
            acc.push (Char.ofNat 0xFFFD)
          else acc.push c

/-- Three decimals suffice for pixel coordinates. Model labels are supplied by rows. -/
def decimal (x : Float) : String := Id.run do
  let n := (x.abs * 1000 + 0.5).toUInt64.toNat
  let whole := toString (n / 1000)
  let fraction := n % 1000
  let sign := if x < 0 && n != 0 then "-" else ""
  if fraction == 0 then return sign ++ whole
  let d1 := fraction / 100
  let d2 := (fraction / 10) % 10
  let d3 := fraction % 10
  let mut out := sign ++ whole ++ "."
  out := out.push (Char.ofNat (48 + d1))
  if d2 != 0 || d3 != 0 then
    out := out.push (Char.ofNat (48 + d2))
    if d3 != 0 then
      out := out.push (Char.ofNat (48 + d3))
  return out

/-- Scientific display with a bounded normalization loop (including subnormals). -/
def scientific (x : Float) (digits : Nat := 3) : String := Id.run do
  if x == 0 then return "0"
  let mut mantissa := x.abs
  let mut exponent : Int := 0
  for _ in [:324] do
    if mantissa < 1 then
      mantissa := mantissa * 10
      exponent := exponent - 1
    else if mantissa ≥ 10 then
      mantissa := mantissa / 10
      exponent := exponent + 1
    else
      break
  let factor := (10 ^ digits : Nat)
  let mut n := (mantissa * factor.toFloat + 0.5).toUInt64.toNat
  if n ≥ 10 * factor then
    n := n / 10
    exponent := exponent + 1
  let rem := n % factor
  if rem == 0 then
    return (if x < 0 then "-" else "") ++ toString (n / factor) ++ "e" ++ toString exponent
  let mut trimmed := rem
  let mut width := digits
  while trimmed % 10 == 0 && width > 0 do
    trimmed := trimmed / 10
    width := width - 1
  let raw := toString trimmed
  let zeros := if raw.length < width then String.ofList (List.replicate (width - raw.length) '0') else ""
  return (if x < 0 then "-" else "") ++ toString (n / factor) ++ "." ++ zeros ++ raw ++
    "e" ++ toString exponent

/-- Compact ordinary tick labels. Domain-aware guides add an offset when needed. -/
def tickLabel (x : Float) : String :=
  if x == 0 then "0"
  else if x.abs ≥ 0.01 && x.abs < 1000000 then decimal x
  else scientific x

structure Guide where
  ticks : Array (Float × String)
  note : String := ""
  deriving Inhabited, Repr

/-- The multiples of a round step inside a domain: the step is 1, 2, 2.5 or 5
times a power of ten, the one nearest a quarter of the span. -/
def roundTicks (d : Grammar.Domain) : Array Float := Id.run do
  let span := d.high - d.low
  if !(span > 0) || span.isInf then return #[]
  let quarter := span / 4
  let magnitude := Float.pow 10 (Float.log10 quarter).floor
  let step := #[1, 2, 2.5, 5, 10].foldl (init := magnitude) fun (best : Float) (unit : Float) =>
    let each := unit * magnitude
    if (Float.log (each / quarter)).abs < (Float.log (best / quarter)).abs then each else best
  let slack := step * 1e-9
  let first := ((d.low - slack) / step).ceil
  let last := ((d.high + slack) / step).floor
  if last - first > 8 || last < first then return #[]
  let mut values := #[]
  for index in [0:(last - first).toUInt64.toNat + 1] do
    values := values.push ((first + index.toFloat) * step)
  return values

/-- Exact label for `mantissa * 10^exp` without floating-point power jitter. -/
def logTenLabel (mantissa : Float) (exp : Int) : String :=
  let v := mantissa * Float.pow 10 exp.toFloat
  if exp ≥ -2 && exp ≤ 5 then decimal v
  else
    let m := decimal mantissa
    s!"{m}e{exp}"

/-- Log-scale guides: integer powers of `base` when spanning at least three
powers (strided if wider than eight powers), base-10 sub-decade multiples
(`1, 2, 5` then `1..9`) for shorter spans, and positive round or geometric
ticks for very narrow ranges. -/
def logGuides (d : Grammar.Domain) (base : Float) : Guide := Id.run do
  let logLow := Float.log d.low
  let logHigh := Float.log d.high
  let logSpan := logHigh - logLow
  if !(logSpan > 0) || logSpan.isInf then return { ticks := #[] }
  let logBase := Float.log base
  let kLow := logLow / logBase
  let kHigh := logHigh / logBase
  let firstFloat := (kLow - 1e-9).ceil
  let lastFloat := (kHigh + 1e-9).floor
  let firstInt : Int :=
    if firstFloat < 0 then -((-firstFloat).toUInt64.toNat : Int)
    else (firstFloat.toUInt64.toNat : Int)
  let lastInt : Int :=
    if lastFloat < 0 then -((-lastFloat).toUInt64.toNat : Int)
    else (lastFloat.toUInt64.toNat : Int)
  let isBase10 := (base - 10).abs < 1e-9
  let projectLog := fun (v : Float) =>
    max 0 (min 1 ((Float.log v - logLow) / logSpan))
  if lastInt ≥ firstInt then
    let count := (lastInt - firstInt).toNat + 1
    if count ≥ 3 then
      let stride := max 1 ((count + 7) / 8)
      let mut ticks : Array (Float × String) := #[]
      let mut offset := 0
      while offset < count do
        let k := firstInt + (offset : Int)
        let v := Float.pow base k.toFloat
        let label := if isBase10 then logTenLabel 1 k else tickLabel v
        ticks := ticks.push (projectLog v, label)
        offset := offset + stride
      return { ticks }
  if isBase10 then
    let loBound := d.low * (1 - 1e-9)
    let hiBound := d.high * (1 + 1e-9)
    let decLow := firstInt - 1
    let decHigh := lastInt + 1
    if decHigh ≥ decLow && (decHigh - decLow).toNat ≤ 6 then
      for mults in #[#[1.0, 2.0, 5.0], #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0]] do
        let mut ticks : Array (Float × String) := #[]
        let spanDec := (decHigh - decLow).toNat + 1
        for di in [:spanDec] do
          let k := decLow + (di : Int)
          let p10 := Float.pow 10 k.toFloat
          for m in mults do
            let v := m * p10
            if v ≥ loBound && v ≤ hiBound then
              ticks := ticks.push (projectLog v, logTenLabel m k)
        let labels := ticks.map Prod.snd
        if ticks.size ≥ 3 && ticks.size ≤ 8 && labels.toList.eraseDups.length == labels.size then
          return { ticks }
  let round := (roundTicks d).filter fun v => v ≥ d.low * (1 - 1e-9) && v ≤ d.high * (1 + 1e-9) && v > 0
  let roundLabels := round.map tickLabel
  if round.size ≥ 3 && roundLabels.toList.eraseDups.length == roundLabels.size then
    return { ticks := round.map fun v => (projectLog v, tickLabel v) }
  let mut values : Array Float := #[]
  for i in [:5] do
    let t := i.toFloat / 4
    let v :=
      if i == 0 then d.low
      else if i == 4 then d.high
      else max d.low (min d.high (Float.exp (logLow + logSpan * t)))
    if !values.contains v then values := values.push v
  return { ticks := values.map fun v => (projectLog v, tickLabel v) }

/-- Numeric guides sit on round values where those read apart, and otherwise on
the domain's quarters with a shared offset when ordinary labels would collide.
Logarithmic guides sit on powers of the base or clean sub-decade multiples.
Duplicate representable values are removed before positioning the ticks.
Categorical guides show a bounded, evenly strided subset without changing scales.
The label-width estimate is deliberately conservative, not font measurement. -/
def guides (scale : Scale.TrainedScale) (extent : Float) (horizontal : Bool) : Guide := Id.run do
  match scale with
  | .quantitative d =>
      let span := d.high - d.low
      let round := roundTicks d
      let named := round.map tickLabel
      if round.size ≥ 3 && named.toList.eraseDups.length == named.size then
        return { ticks := round.map fun value => ((value - d.low) / span, tickLabel value) }
      let mut values : Array Float := #[]
      for i in [:5] do
        let t := i.toFloat / 4
        let value :=
          if i == 0 then d.low
          else if i == 4 then d.high
          else max d.low (min d.high (d.low + span * t))
        if !values.contains value then values := values.push value
      let labels := values.map tickLabel
      let offset := labels.toList.eraseDups.length != labels.size
      let ticks := values.map fun value =>
        ((value - d.low) / span, tickLabel (if offset then value - d.low else value))
      return { ticks, note := if offset then "Add " ++ scientific d.low 15 ++ " to ticks" else "" }
  | .log d base => logGuides d base
  | .categorical labels _ =>
      let longest := labels.foldl (fun n label => max n label.length) 0
      let spacing := if horizontal then max 40 (longest.toFloat * 7 + 16) else 24
      let budget := max 1 (min 16 (extent / spacing).toUInt64.toNat)
      let stride := max 1 ((labels.size + budget - 1) / budget)
      let mut ticks := #[]
      for i in [:labels.size] do
        if i % stride == 0 then
          ticks := ticks.push ((i.toFloat + 0.5) / labels.size.toFloat, labels[i]!)
      return { ticks, note := if stride > 1 then s!"Category labels: every {stride}" else "" }

/-- A short reading of a number for people: about four significant digits. -/
def plain (x : Float) : String := Id.run do
  if x == 0 then return "0"
  if x.abs ≥ 1000000 || x.abs < 0.0001 then return scientific x
  let mut places := 3
  let mut bound : Float := 1
  for _ in [:3] do
    if x.abs < bound then
      places := places + 1
      bound := bound / 10
  let factor := (10 ^ places : Nat)
  let n := (x.abs * factor.toFloat + 0.5).toUInt64.toNat
  let sign := if x < 0 && n != 0 then "-" else ""
  let fraction := n % factor
  if fraction == 0 then return sign ++ toString (n / factor)
  let padded := toString (factor + fraction)
  let digits := String.ofList ((padded.toList.drop 1).reverse.dropWhile (· == '0')).reverse
  return sign ++ toString (n / factor) ++ "." ++ digits

instance : Grammar.Label Float := ⟨plain⟩

def valueLabel : Grammar.Value → String
  | .category label => label
  | .number x => plain x

/-- A color a page may override, with the value a standalone file shows. -/
def paint (role fallback : String) : String := s!"var(--figure-{role},{fallback})"

def ground := paint "ground" "#f9f9f7"
def surface := paint "surface" "#fcfcfb"
def inkSoft := paint "ink-soft" "#52514e"
def gridline := paint "grid" "#e1e0d9"
def axisline := paint "axis" "#c3c2b7"

def ink : Grammar.Color → String
  | .blue => paint "blue" "#2a78d6"
  | .orange => paint "orange" "#eb6834"
  | .green => paint "green" "#1baf7a"
  | .purple => paint "purple" "#6250d6"
  | .gray => paint "gray" "#898781"

def textAt (x y : Float) (text : String) (size : Nat := 12) (anchor : String := "start")
    (extra : String := "") : String :=
  if text.isEmpty then ""
  else s!"<text x=\"{decimal x}\" y=\"{decimal y}\" font-size=\"{size}\" text-anchor=\"{anchor}\" {extra}>{escape text}</text>\n"

def soft : String := s!"style=\"fill:{inkSoft}\""

def line (x1 y1 x2 y2 : Float) (stroke : String) (width : Float := 1) : String :=
  s!"<line x1=\"{decimal x1}\" y1=\"{decimal y1}\" x2=\"{decimal x2}\" y2=\"{decimal y2}\" {stroke} stroke-width=\"{decimal width}\"/>\n"

def rect (x y w h : Float) (fill : String) : String :=
  s!"<rect x=\"{decimal x}\" y=\"{decimal y}\" width=\"{decimal w}\" height=\"{decimal h}\" {fill}/>\n"

def currentFill : String := "fill=\"currentColor\""
def currentStroke : String := "stroke=\"currentColor\""

def dashAttr (dash : Array Float) : String :=
  if dash.isEmpty then ""
  else s!" stroke-dasharray=\"{String.intercalate " " (dash.toList.map decimal)}\""

def opacityAttr (value : Float) : String :=
  if value ≥ 1 then "" else s!" opacity=\"{decimal value}\""

def fillOpacityAttr (value : Float) : String :=
  if value ≥ 1 then "" else s!" fill-opacity=\"{decimal value}\""

/-- A bar is square at its baseline and rounded at its data end. A bar of no
height is still a path, so every frame of a family has the same shapes. -/
def bar (x0 x1 y zero : Float) (extra : String := "") : String :=
  let height := (y - zero).abs
  let r := min 4 (min ((x1 - x0) / 2) height)
  let toward := if y < zero then r else -r
  s!"<path d=\"M{decimal x0} {decimal zero}V{decimal (y + toward)}Q{decimal x0} {decimal y} {decimal (x0 + r)} {decimal y}H{decimal (x1 - r)}Q{decimal x1} {decimal y} {decimal x1} {decimal (y + toward)}V{decimal zero}Z\" {currentFill}{extra}/>\n"

/-- A region that answers the pointer without being painted. -/
def reach (x y w h : Float) : String :=
  s!"<rect x=\"{decimal x}\" y=\"{decimal y}\" width=\"{decimal w}\" height=\"{decimal h}\" fill=\"none\" pointer-events=\"all\"/>\n"

def reading (axis : Grammar.Axis) : Grammar.Value → String
  | .category label => label
  | .number x => (if axis.label.isEmpty then "" else axis.label ++ " ") ++ plain x

def swatchWidth (mark : Grammar.Mark) : Float :=
  match mark with
  | .point _ | .bar _ _ | .rect _ => 10
  | .polygon _ _ => 12
  | .path _ | .rule _ | .band _ => 16

def legendRows (layers : Array Grammar.Layer) (width : Nat) : Nat := Id.run do
  let mut rows := 0
  let mut x : Float := 22
  let limit := width.toFloat - 20
  for layer in layers do
    if !layer.legend.isEmpty then
      let item := swatchWidth layer.mark + 22 + layer.legend.length.toFloat * 7.2
      if rows == 0 then
        rows := 1
        x := 22 + item
      else if x + item - 14 > limit && x > 22 then
        rows := rows + 1
        x := 22 + item
      else
        x := x + item
  return rows

def panel (plot : Grammar.Plot) (width height : Nat) (index : Nat) (scope : String := "") : Except String String := do
  let scales ← plot.train
  let lRows := legendRows plot.layers width
  let top : Float :=
    30 + (if plot.title.isEmpty then 0 else 24) + (if plot.subtitle.isEmpty then 0 else 20) +
      (if lRows == 0 then 0 else 26 + 20 * (lRows - 1).toFloat)
  let h := height.toFloat - top - (if plot.x.label.isEmpty then 44 else 68)
  let bottom := top + h
  let yGuide := guides scales.y h false
  let maxYChars := yGuide.ticks.foldl (fun n (_, label) => max n label.length) 0
  let neededLeft := (if plot.y.label.isEmpty then 16 else 32) + maxYChars.toFloat * 7.8 + 10
  let left : Float := min (width.toFloat * 0.38) (max 70 neededLeft)
  let w := width.toFloat - left - 26
  let xGuide := guides scales.x w true
  let px := fun v => do return left + (← scales.x.project v) * w
  let py := fun v => do return bottom - (← scales.y.project v) * h
  let mut out := rect 0 0 width.toFloat height.toFloat s!"rx=\"4\" style=\"fill:{surface}\""
  let mut head : Float := 6
  if !plot.title.isEmpty then
    head := head + 24
    out := out ++ textAt 22 head plot.title 16 "start" "font-weight=\"600\""
  if !plot.subtitle.isEmpty then
    head := head + 20
    out := out ++ textAt 22 head plot.subtitle 13 "start" soft
  if lRows > 0 then
    head := head + 24
    let mut legendX : Float := 22
    let limit := width.toFloat - 20
    for layer in plot.layers do
      if !layer.legend.isEmpty then
        let wide := swatchWidth layer.mark
        let item := wide + 22 + layer.legend.length.toFloat * 7.2
        if legendX > 22 && legendX + item - 14 > limit then
          legendX := 22
          head := head + 20
        let key := s!"style=\"color:{ink layer.color}\""
        let op := opacityAttr layer.opacity
        let dAttr := dashAttr layer.dash
        match layer.mark with
        | .point _ =>
            out := out ++ s!"<circle cx=\"{decimal (legendX + 5)}\" cy=\"{decimal (head - 4)}\" r=\"5\" {currentFill}{op} {key}/>\n"
        | .bar _ _ | .rect _ =>
            out := out ++ rect legendX (head - 9) 10 10 s!"rx=\"2\" {currentFill}{op} {key}"
        | .path _ | .rule _ =>
            out := out ++ line legendX (head - 4) (legendX + 16) (head - 4)
              s!"stroke-linecap=\"round\" {currentStroke}{dAttr}{op} {key}" 3
        | .band stroke =>
            let fillOp := if layer.opacity < 1 then layer.opacity else 0.25
            let edge := if stroke > 0 then s!" {currentStroke} stroke-width=\"1.2\"{dAttr}" else ""
            out := out ++ rect legendX (head - 9) 16 10
              s!"rx=\"2\" {currentFill} fill-opacity=\"{decimal fillOp}\"{edge} {key}"
        | .polygon stroke fillOpacity =>
            let fillOp := fillOpacity * layer.opacity
            let fillPart :=
              if fillOp > 0 then s!"{currentFill} fill-opacity=\"{decimal fillOp}\""
              else "fill=\"none\""
            let edge :=
              if stroke > 0 then s!" {currentStroke} stroke-width=\"1.5\"{dAttr}{if layer.opacity < 1 then s!" stroke-opacity=\"{decimal layer.opacity}\"" else ""}"
              else ""
            out := out ++ rect legendX (head - 9) 12 10 s!"rx=\"3\" {fillPart}{edge} {key}"
        out := out ++ textAt (legendX + wide + 6) head layer.legend 13
        legendX := legendX + item
  out := out ++ textAt left (top - 10) yGuide.note 11 "start" soft
  out := out ++ textAt (left + w) (top - 10) xGuide.note 11 "end" soft
  for (t, label) in yGuide.ticks do
    let y := bottom - t * h
    out := out ++ line left y (left + w) y s!"style=\"stroke:{gridline}\""
    out := out ++ textAt (left - 10) (y + 4) label 13 "end" soft
  for (t, label) in xGuide.ticks do
    let x := left + t * w
    out := out ++ line x bottom x (bottom + 5) s!"style=\"stroke:{axisline}\""
    out := out ++ textAt x (bottom + 23) label 13 "middle" soft
  out := out ++ line left bottom (left + w) bottom s!"style=\"stroke:{axisline}\""
  out := out ++ textAt (left + w / 2) (height.toFloat - 16) plot.x.label 13 "middle"
  out := out ++ textAt 16 (top + h / 2) plot.y.label 13 "middle"
    s!"transform=\"rotate(-90 16 {decimal (top + h / 2)})\""
  out := out ++ s!"<defs><clipPath id=\"{scope}panel-{index}\"><rect x=\"{decimal (left - 6)}\" y=\"{decimal (top - 6)}\" width=\"{decimal (w + 12)}\" height=\"{decimal (h + 12)}\"/></clipPath></defs>\n"
  let mut hasData := false
  for layer in plot.layers do
    out := out ++ s!"<g data-layer=\"{escape layer.legend}\" style=\"color:{ink layer.color}\">\n<g clip-path=\"url(#{scope}panel-{index})\">\n"
    let dAttr := dashAttr layer.dash
    match layer.mark with
    | .band stroke =>
        if !layer.data.isEmpty then
          hasData := true
          let mut upper : Array String := #[]
          let mut lower : Array String := #[]
          for row in layer.data do
            let x ← px row.x
            let y ← py row.y
            let endX ← match row.x2 with | some v => pure v | none => throw "missing x2"
            let endY ← match row.y2 with | some v => pure v | none => throw "missing y2"
            let x2 ← px endX
            let y2 ← py endY
            upper := upper.push s!"{decimal x} {decimal y}"
            lower := lower.push s!"{decimal x2} {decimal y2}"
          let pts := upper ++ lower.reverse
          let pathD := "M" ++ String.intercalate "L" pts.toList ++ "Z"
          let first := layer.data[0]!
          let last := layer.data[layer.data.size - 1]!
          let spanX := if valueLabel first.x == valueLabel last.x then valueLabel first.x
            else s!"{valueLabel first.x} to {valueLabel last.x}"
          let summaryY := match first.y2 with
            | some y2 => s!"{valueLabel y2} to {valueLabel first.y}"
            | none => valueLabel first.y
          let told := (if layer.legend.isEmpty then "Band" else layer.legend) ++ " · " ++ spanX
          let fillPart := s!"{currentFill}{fillOpacityAttr layer.opacity}"
          let strokePart :=
            if stroke > 0 then s!" {currentStroke} stroke-width=\"{decimal stroke}\"{dAttr}"
            else ""
          out := out ++ s!"<g data-mark=\"\" data-x=\"{escape spanX}\" data-y=\"{escape summaryY}\" data-label=\"{escape first.label}\"><title>{escape told}</title>"
          out := out ++ s!"<path d=\"{pathD}\" {fillPart}{strokePart}/>\n"
          out := out ++ "</g>\n"
    | .polygon stroke fillOpacity =>
        if !layer.data.isEmpty then
          hasData := true
          let mut pts : Array String := #[]
          for row in layer.data do
            pts := pts.push s!"{decimal (← px row.x)} {decimal (← py row.y)}"
          let pathD := "M" ++ String.intercalate "L" pts.toList ++ "Z"
          let first := layer.data[0]!
          let told := (if layer.legend.isEmpty then "Region" else layer.legend) ++
            (if first.label.isEmpty then "" else " (" ++ first.label ++ ")")
          let fillOp := fillOpacity * layer.opacity
          let fillPart :=
            if fillOp > 0 then s!"{currentFill}{fillOpacityAttr fillOp}"
            else "fill=\"none\""
          let strokePart :=
            if stroke > 0 then
              s!" {currentStroke} stroke-width=\"{decimal stroke}\" stroke-linejoin=\"round\"{dAttr}" ++
                (if layer.opacity < 1 then s!" stroke-opacity=\"{decimal layer.opacity}\"" else "")
            else ""
          out := out ++ s!"<g data-mark=\"\" data-x=\"{escape (valueLabel first.x)}\" data-y=\"{escape (valueLabel first.y)}\" data-label=\"{escape first.label}\"><title>{escape told}</title>"
          out := out ++ s!"<path d=\"{pathD}\" {fillPart}{strokePart}/>\n"
          out := out ++ "</g>\n"
    | _ =>
        if let .path stroke := layer.mark then
          let mut points : Array String := #[]
          for row in layer.data do
            points := points.push s!"{decimal (← px row.x)},{decimal (← py row.y)}"
          if !points.isEmpty then
            out := out ++ s!"<polyline points=\"{String.intercalate " " points.toList}\" fill=\"none\" {currentStroke} stroke-width=\"{decimal stroke}\" stroke-linejoin=\"round\" stroke-linecap=\"round\"{dAttr}{opacityAttr layer.opacity}/>\n"
        for row in layer.data do
          hasData := true
          let x ← px row.x
          let y ← py row.y
          let rowOp := layer.opacity * (row.opacity.getD 1)
          let along := match row.x, row.x2 with
            | .number low, some (.number high) =>
                if low == high then valueLabel row.x else s!"{plain low} to {plain high}"
            | _, _ => valueLabel row.x
          let told := (if along == valueLabel row.x then reading plot.x row.x
              else (if plot.x.label.isEmpty then "" else plot.x.label ++ " ") ++ along) ++
            " · " ++ reading plot.y row.y ++
            (if row.label.isEmpty then "" else " (" ++ row.label ++ ")")
          out := out ++ s!"<g data-mark=\"\" data-x=\"{escape along}\" data-y=\"{escape (valueLabel row.y)}\" data-label=\"{escape row.label}\"><title>{escape told}</title>"
          match layer.mark with
          | .point radius =>
              let r := row.size.getD radius
              let strokeW := if r < 3 || rowOp < 0.99 then "1" else "2"
              let sOp := if rowOp < 1 then s!" stroke-opacity=\"{decimal rowOp}\"" else ""
              out := out ++ s!"<circle cx=\"{decimal x}\" cy=\"{decimal y}\" r=\"{decimal r}\" {currentFill}{fillOpacityAttr rowOp}{sOp} style=\"stroke:{surface}\" stroke-width=\"{strokeW}\"/>\n"
              let around := max r 12
              out := out ++ s!"<circle cx=\"{decimal x}\" cy=\"{decimal y}\" r=\"{decimal around}\" fill=\"none\" pointer-events=\"all\"/>\n"
          | .path _ =>
              out := out ++ s!"<circle cx=\"{decimal x}\" cy=\"{decimal y}\" r=\"12\" fill=\"none\" pointer-events=\"all\"/>\n"
          | .bar baseline barWidth =>
              let zero ← py (.number baseline)
              out := out ++ bar (x - barWidth / 2) (x + barWidth / 2) y zero (opacityAttr rowOp)
              let around := max barWidth 24
              out := out ++ reach (x - around / 2) top around h
          | .rect _ | .rule _ =>
              let endX ← match row.x2 with
                | some value => pure value
                | none => throw "missing x2"
              let endY ← match row.y2 with
                | some value => pure value
                | none => throw "missing y2"
              let x2 ← px endX
              let y2 ← py endY
              match layer.mark with
              | .rect gap =>
                  let wide := (x2 - x).abs
                  let inset := if wide > 2 * gap then gap / 2 else 0
                  out := out ++ rect (min x x2 + inset) (min y y2) (wide - 2 * inset) (y2 - y).abs s!"{currentFill}{opacityAttr rowOp}"
              | .rule stroke =>
                  out := out ++ line x y x2 y2 s!"{currentStroke} stroke-linecap=\"round\"{dAttr}{opacityAttr rowOp}" stroke
              | _ => pure ()
          | _ => pure ()
          out := out ++ "</g>\n"
    out := out ++ "</g>\n"
    for row in layer.data do
      if !row.label.isEmpty then
        let x ← px row.x
        let y ← py row.y
        out := out ++ textAt x (max (top - 6) (y - 10)) row.label 12 "middle"
          "font-weight=\"600\" style=\"fill:var(--figure-ink,#0b0b0b)\""
    out := out ++ "</g>\n"
  if !hasData then out := out ++ textAt (left + w / 2) (top + h / 2) "No data" 14 "middle" soft
  return out

/-- The height a figure's own title and description take above its panels. -/
def banner (figure : Grammar.Figure) : Nat :=
  (if figure.title.isEmpty then 0 else 44) + (if figure.description.isEmpty then 0 else 26) +
    (if figure.title.isEmpty && figure.description.isEmpty then 0 else 18)

structure Canvas where
  width : Nat
  height : Nat
  deriving BEq

def canvas (figure : Grammar.Figure) : Except String Canvas := do
  unless figure.columns > 0 && figure.columns ≤ 8 do throw "columns must be between 1 and 8"
  unless figure.panelWidth ≥ 320 && figure.panelWidth ≤ 4096 &&
      figure.panelHeight ≥ 280 && figure.panelHeight ≤ 4096 do
    throw "panel size must be 320..4096 by 280..4096 pixels"
  unless figure.plots.size ≤ 64 do throw "at most 64 panels are supported"
  let columns := min figure.columns (max 1 figure.plots.size)
  let rows := max 1 ((figure.plots.size + columns - 1) / columns)
  let gap := 18
  return { width := columns * figure.panelWidth + (columns + 1) * gap,
           height := rows * figure.panelHeight + (rows + 1) * gap + banner figure }

/-- A figure's painted content, without the enclosing `svg` element. -/
def content (figure : Grammar.Figure) (scope : String := "") : Except String String := do
  let size ← canvas figure
  let columns := min figure.columns (max 1 figure.plots.size)
  let gap := 18
  let mut out := rect 0 0 size.width.toFloat size.height.toFloat s!"style=\"fill:{ground}\""
  let below : Float := if figure.title.isEmpty then 0 else 44
  out := out ++ textAt 24 40 figure.title 22 "start" "data-figure-title=\"\" font-weight=\"600\""
  out := out ++ textAt 24 (below + 22) figure.description 13 "start" s!"data-figure-description=\"\" {soft}"
  for i in [:figure.plots.size] do
    let x := gap + (i % columns) * (figure.panelWidth + gap)
    let y := banner figure + gap + (i / columns) * (figure.panelHeight + gap)
    let plot := figure.plots[i]!
    out := out ++ s!"<g data-plot=\"{escape plot.title}\" data-across=\"{escape plot.x.label}\" data-up=\"{escape plot.y.label}\" data-panel-width=\"{figure.panelWidth}\" data-panel-height=\"{figure.panelHeight}\" transform=\"translate({x} {y})\">\n"
    out := out ++ (← panel plot figure.panelWidth figure.panelHeight i scope)
    out := out ++ "</g>\n"
  if figure.plots.isEmpty then
    out := out ++ textAt 24 (banner figure + gap + 24).toFloat "No plots" 16
  return out

def json (text : String) : String :=
  if !text.any (fun c => c == '"' || c == '\\' || c.toNat < 32) then
    "\"" ++ text ++ "\""
  else
    (text.foldl (init := "\"") fun acc c =>
      match c with
      | '"' => acc ++ "\\\""
      | '\\' => acc ++ "\\\\"
      | '\n' => acc ++ "\\n"
      | '\r' => acc ++ "\\r"
      | '\t' => acc ++ "\\t"
      | _ => if c.toNat < 32 then acc else acc.push c).push '"'

def controlsJson (controls : Array Grammar.Control) : String :=
  "{\"controls\":[" ++ String.intercalate "," (controls.toList.map fun control =>
    s!"\{\"name\":{json control.name},\"initial\":{control.initial},\"values\":[" ++
      String.intercalate "," (control.values.toList.map json) ++ "]}") ++ "]}"

/-- The positions of a frame under each control, last control fastest. -/
def position (controls : Array Grammar.Control) (index : Nat) : Array Nat := Id.run do
  let mut rest := index
  let mut out : Array Nat := Array.replicate controls.size 0
  for back in [:controls.size] do
    let i := controls.size - 1 - back
    let size := controls[i]!.values.size
    out := out.set! i (rest % size)
    rest := rest / size
  return out

/-- Render a family as one SVG with stable IDs, no scripts, and no external
assets. A file opened alone shows the initial frame. -/
def _root_.RePPL.Graphics.Grammar.Family.svg (family : Grammar.Family) : Except String String := do
  unless family.controls.size ≤ 4 do throw "at most four controls are supported"
  let mut count := 1
  for control in family.controls do
    unless !control.values.isEmpty do throw s!"control {control.name} has no values"
    unless control.initial < control.values.size do
      throw s!"control {control.name} starts outside its values"
    count := count * control.values.size
  unless count ≤ 1024 do throw "at most 1024 frames are supported"
  unless family.frames.size == count do
    throw s!"a family of {count} settings needs {count} frames, not {family.frames.size}"
  let first := family.frames[0]!
  let size ← canvas first
  let columns := min first.columns (max 1 first.plots.size)
  let initial := family.controls.map (·.initial)
  let mut out :=
    s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{size.width}\" height=\"{size.height}\" viewBox=\"0 0 {size.width} {size.height}\" data-columns=\"{columns}\" data-panel-width=\"{first.panelWidth}\" data-panel-height=\"{first.panelHeight}\" role=\"img\" aria-labelledby=\"figure-title figure-description\">\n"
  let shown := (family.frames.zipIdx.find? fun (_, i) => position family.controls i == initial)
    |>.map (·.1) |>.getD first
  out := out ++ s!"<title id=\"figure-title\">{escape shown.title}</title>\n<desc id=\"figure-description\">{escape shown.description}</desc>\n"
  unless family.controls.isEmpty do
    out := out ++ s!"<metadata>{escape (controlsJson family.controls)}</metadata>\n"
  out := out ++ "<g font-family=\"system-ui, -apple-system, 'Segoe UI', sans-serif\" style=\"font-family:var(--figure-face,system-ui,-apple-system,'Segoe UI',sans-serif);fill:var(--figure-ink,#0b0b0b)\">\n"
  for i in [:family.frames.size] do
    let frame := family.frames[i]!
    unless (← canvas frame) == size do throw "every frame of a family must have the same size"
    if family.controls.isEmpty then
      out := out ++ (← content frame)
    else
      let place := position family.controls i
      let hidden := if place == initial then "" else " display=\"none\""
      out := out ++ s!"<g data-frame=\"{String.intercalate " " (place.toList.map toString)}\"{hidden}>\n"
      out := out ++ (← content frame s!"f{i}-")
      out := out ++ "</g>\n"
  return out ++ "</g>\n</svg>\n"

def _root_.RePPL.Graphics.Grammar.Figure.svg (figure : Grammar.Figure) : Except String String :=
  figure.family.svg

end RePPL.Graphics.SVG

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
