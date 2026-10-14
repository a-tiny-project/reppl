import RePPL.Graphics.Scale

/-! Deterministic standalone SVG. Only display geometry uses Float. Layer order
is painter order; paths preserve row order without sorting or aggregation. -/

set_option autoImplicit false

namespace RePPL.Graphics

/-- Escape XML markup and replace characters disallowed by XML 1.0. -/
def escape (text : String) : String := String.join (text.toList.map fun c =>
  match c with
  | '&' => "&amp;"
  | '<' => "&lt;"
  | '>' => "&gt;"
  | '"' => "&quot;"
  | '\'' => "&apos;"
  | _ => if c.toNat < 32 && c != '\n' && c != '\t' && c != '\r' ||
      c.toNat == 65534 || c.toNat == 65535 then "�" else String.singleton c)

/-- Three decimals suffice for pixel coordinates. Model labels are supplied by rows. -/
def decimal (x : Float) : String := Id.run do
  let n := (x.abs * 1000 + 0.5).toUInt64.toNat
  let whole := toString (n / 1000)
  let fraction := n % 1000
  let sign := if x < 0 && n != 0 then "-" else ""
  if fraction == 0 then return sign ++ whole
  let padded := toString (1000 + fraction)
  let digits := String.ofList ((padded.toList.drop 1).reverse.dropWhile (· == '0')).reverse
  return sign ++ whole ++ "." ++ digits

/-- Scientific display with a bounded normalization loop (including subnormals). -/
private def scientific (x : Float) (digits : Nat := 3) : String := Id.run do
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
  let factor := (10 ^ digits : Nat)
  let mut n := (mantissa * factor.toFloat + 0.5).toUInt64.toNat
  if n ≥ 10 * factor then
    n := n / 10
    exponent := exponent + 1
  let padded := toString (factor + n % factor)
  let tail := String.ofList ((padded.toList.drop 1).reverse.dropWhile (· == '0')).reverse
  return (if x < 0 then "-" else "") ++ toString (n / factor) ++
    (if tail.isEmpty then "" else "." ++ tail) ++ "e" ++ toString exponent

/-- Compact ordinary tick labels. Domain-aware guides add an offset when needed. -/
def tickLabel (x : Float) : String :=
  if x == 0 then "0"
  else if x.abs ≥ 0.01 && x.abs < 1000000 then decimal x
  else scientific x

structure Guide where
  ticks : Array (Float × String)
  note : String := ""
  deriving Inhabited, Repr

/-- Numeric guides use a shared offset when ordinary tick labels would collide.
Duplicate representable values are removed before positioning the ticks.
Categorical guides show a bounded, evenly strided subset without changing scales.
The label-width estimate is deliberately conservative, not font measurement. -/
def guides (scale : TrainedScale) (extent : Float) (horizontal : Bool) : Guide := Id.run do
  match scale with
  | .quantitative d =>
    let span := d.high - d.low
    let mut values : Array Float := #[]
    for i in [:5] do
      let t := i.toFloat / 4
      let value := if i == 0 then d.low else if i == 4 then d.high
        else max d.low (min d.high (d.low + span * t))
      if !values.contains value then values := values.push value
    let labels := values.map tickLabel
    let offset := labels.toList.eraseDups.length != labels.size
    let ticks := values.map fun value =>
      ((value - d.low) / span, tickLabel (if offset then value - d.low else value))
    return { ticks, note := if offset then "Add " ++ scientific d.low 15 ++ " to ticks" else "" }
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

private def valueLabel : Value → String
  | .category label => label
  | .number x => scientific x 15

private def ink : Color → String
  | .blue => "#2364AA"
  | .orange => "#BA4A13"
  | .green => "#167568"
  | .purple => "#7856A2"
  | .gray => "#64748B"

private def textAt (x y : Float) (text : String) (size : Nat := 12)
    (anchor : String := "start") (extra : String := "") : String :=
  s!"<text x=\"{decimal x}\" y=\"{decimal y}\" font-size=\"{size}\" text-anchor=\"{anchor}\" {extra}>{escape text}</text>\n"

private def line (x1 y1 x2 y2 : Float) (color : String) (width : Float := 1) : String :=
  s!"<line x1=\"{decimal x1}\" y1=\"{decimal y1}\" x2=\"{decimal x2}\" y2=\"{decimal y2}\" stroke=\"{color}\" stroke-width=\"{decimal width}\"/>\n"

private def rect (x y w h : Float) (color : String) : String :=
  s!"<rect x=\"{decimal x}\" y=\"{decimal y}\" width=\"{decimal w}\" height=\"{decimal h}\" fill=\"{color}\"/>\n"

private def circle (x y r : Float) (color : String) : String :=
  s!"<circle cx=\"{decimal x}\" cy=\"{decimal y}\" r=\"{decimal r}\" fill=\"{color}\"/>\n"

private def panel (plot : Plot) (width height : Nat) (index : Nat) : Except String String := do
  let scales ← plot.train
  let left : Float := 70
  let top : Float := 102
  let w := width.toFloat - left - 26
  let h := height.toFloat - top - 76
  let bottom := top + h
  let px := fun v => do return left + (← scales.x.project v) * w
  let py := fun v => do return bottom - (← scales.y.project v) * h
  let mut out := rect 0 0 width.toFloat height.toFloat "#FFFFFF"
  out := out ++ textAt 22 28 plot.title 18 "start" "font-weight=\"600\""
  out := out ++ textAt 22 49 plot.subtitle 12 "start" "fill=\"#526174\""
  let mut legendX : Float := 22
  for layer in plot.layers do
    if !layer.legend.isEmpty then
      out := out ++ line legendX 73 (legendX + 16) 73 (ink layer.color) 3
      out := out ++ textAt (legendX + 22) 77 layer.legend 11
      legendX := legendX + 36 + layer.legend.length.toFloat * 6
  let yGuide := guides scales.y h false
  let xGuide := guides scales.x w true
  out := out ++ textAt left (top - 10) yGuide.note 10
  out := out ++ textAt (left + w / 2) (bottom + 42) xGuide.note 10 "middle"
  for (t, label) in yGuide.ticks do
    let y := bottom - t * h
    out := out ++ line left y (left + w) y "#E2E8EF"
    out := out ++ textAt (left - 10) (y + 4) label 11 "end"
  for (t, label) in xGuide.ticks do
    let x := left + t * w
    out := out ++ line x bottom x (bottom + 5) "#94A3B8"
    out := out ++ textAt x (bottom + 23) label 11 "middle"
  out := out ++ line left bottom (left + w) bottom "#94A3B8"
  out := out ++ textAt (left + w / 2) (height.toFloat - 16) plot.x.label 12 "middle"
  out := out ++ textAt 18 (top + h / 2) plot.y.label 12 "middle"
    s!"transform=\"rotate(-90 18 {decimal (top + h / 2)})\""
  out := out ++ s!"<defs><clipPath id=\"panel-{index}\"><rect x=\"{decimal (left - 6)}\" y=\"{decimal (top - 6)}\" width=\"{decimal (w + 12)}\" height=\"{decimal (h + 12)}\"/></clipPath></defs>\n"
  let mut hasData := false
  for layer in plot.layers do
    out := out ++ s!"<g data-layer=\"{escape layer.legend}\">\n<g clip-path=\"url(#panel-{index})\">\n"
    let color := ink layer.color
    if let .path stroke := layer.mark then
      let mut points : Array String := #[]
      for row in layer.data do
        points := points.push s!"{decimal (← px row.x)},{decimal (← py row.y)}"
      if !points.isEmpty then
        out := out ++ s!"<polyline points=\"{String.intercalate " " points.toList}\" fill=\"none\" stroke=\"{color}\" stroke-width=\"{decimal stroke}\" stroke-linejoin=\"round\"/>\n"
    for row in layer.data do
      hasData := true
      let x ← px row.x
      let y ← py row.y
      out := out ++ s!"<g><title>{escape (valueLabel row.x ++ ", " ++ valueLabel row.y ++ (if row.label.isEmpty then "" else ": " ++ row.label))}</title>"
      match layer.mark with
      | .point radius => out := out ++ circle x y radius color
      | .path _ => pure ()
      | .bar baseline barWidth =>
        let zero ← py (.number baseline)
        out := out ++ rect (x - barWidth / 2) (min y zero) barWidth (y - zero).abs color
      | .rect | .rule _ =>
        let endX ← match row.x2 with
          | some value => pure value
          | none => throw "missing x2"
        let endY ← match row.y2 with
          | some value => pure value
          | none => throw "missing y2"
        let x2 ← px endX
        let y2 ← py endY
        match layer.mark with
        | .rect => out := out ++ rect (min x x2) (min y y2) (x2 - x).abs (y2 - y).abs color
        | .rule stroke => out := out ++ line x y x2 y2 color stroke
        | _ => pure ()
      out := out ++ "</g>\n"
    out := out ++ "</g>\n"
    -- Annotations sit above clipped marks, but retain their layer's painter order.
    for row in layer.data do
      if !row.label.isEmpty then
        let x ← px row.x
        let y ← py row.y
        out := out ++ textAt x (max (top + 14) (y - 10)) row.label 12 "middle"
          s!"fill=\"{color}\" font-weight=\"600\""
    out := out ++ "</g>\n"
  if !hasData then
    out := out ++ textAt (left + w / 2) (top + h / 2) "No data" 14 "middle"
  return out

/-- Render a complete figure with stable IDs, no scripts, and no external assets.
Limits bound layout arithmetic. Long prose/large category sets need larger panels. -/
def Figure.svg (figure : Figure) : Except String String := do
  unless figure.columns > 0 && figure.columns ≤ 8 do throw "columns must be between 1 and 8"
  unless figure.panelWidth ≥ 320 && figure.panelWidth ≤ 4096 &&
      figure.panelHeight ≥ 280 && figure.panelHeight ≤ 4096 do
    throw "panel size must be 320..4096 by 280..4096 pixels"
  unless figure.plots.size ≤ 64 do throw "at most 64 panels are supported"
  let columns := min figure.columns (max 1 figure.plots.size)
  let rows := max 1 ((figure.plots.size + columns - 1) / columns)
  let gap := 18
  let width := columns * figure.panelWidth + (columns + 1) * gap
  let height := rows * figure.panelHeight + (rows + 1) * gap + 88
  let mut out := s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\" role=\"img\" aria-labelledby=\"figure-title figure-description\">\n"
  out := out ++ s!"<title id=\"figure-title\">{escape figure.title}</title>\n<desc id=\"figure-description\">{escape figure.description}</desc>\n"
  out := out ++ "<g font-family=\"DejaVu Sans, sans-serif\" fill=\"#203047\">\n"
  out := out ++ rect 0 0 width.toFloat height.toFloat "#F2F5F8"
  out := out ++ textAt 24 36 figure.title 24 "start" "font-weight=\"600\""
  out := out ++ textAt 24 62 figure.description 13 "start" "fill=\"#526174\""
  for i in [:figure.plots.size] do
    let x := gap + (i % columns) * (figure.panelWidth + gap)
    let y := 88 + gap + (i / columns) * (figure.panelHeight + gap)
    out := out ++ s!"<g transform=\"translate({x} {y})\">\n"
    out := out ++ (← panel figure.plots[i]! figure.panelWidth figure.panelHeight i)
    out := out ++ "</g>\n"
  if figure.plots.isEmpty then out := out ++ textAt 24 130 "No plots" 16
  return out ++ "</g>\n</svg>\n"

end RePPL.Graphics
