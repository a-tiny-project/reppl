import RePPL.Graphics
import RePPL.Examples.InverseGraphics
import RePPL.Examples.Hospital
import RePPL.Examples.Teaching

/-! Figures consume executed finite laws. The companions' laws are exact terms,
read as the rationals they are; exact rational transformations precede Float
aesthetic mapping; none of the headline results is a transcribed constant. -/

set_option autoImplicit false

namespace RePPL.Examples.Plots

open Graphics Problib.Probability

/-- Conversion belongs at the display boundary. The examples use small rationals. -/
def displayNumber (q : Rat) : Float :=
  (if q.num < 0 then -q.num.natAbs.toFloat else q.num.natAbs.toFloat) / q.den.toFloat

/-- A term read as a rational at the display boundary: a literal as itself, and
any other term as the midpoint of its enclosure, or zero without one. -/
def displayRat : Ch.Finite.Term → Rat
  | .rat value => value
  | value => match value.enclose? with
    | some interval => (interval.lo + interval.hi) / 2
    | none => 0

structure Row where
  name : String
  value : Rat
  deriving Inhabited, Repr

def probabilityAxis : Axis :=
  { label := "Probability", scale := .quantitative (some ⟨0, 1⟩) }

def rowAes (labels : Bool := true) : Aes Row :=
  { x := fun row => .category row.name
    y := fun row => .number (displayNumber row.value)
    label := fun row => if labels then toString row.value else "" }

def comparisonRows : Array (Array Row) := #[
  #[⟨"Retain Z", displayRat InverseGraphics.inferredPosterior⟩,
    ⟨"Drop Z", displayRat InverseGraphics.droppedPosterior⟩],
  #[⟨"Shared name", displayRat Hospital.inferredPosterior⟩,
    ⟨"Redraw name", displayRat Hospital.redrawnPosterior⟩],
  #[⟨"Exact mass", (Teaching.normalizedFirst (Teaching.innerEstimate.integral id) : Rat)⟩,
    ⟨"Estimate first", (Teaching.innerEstimate.integral Teaching.normalizedFirst : Rat)⟩]]

private def comparison (title subtitle : String) (rows : Array Row) : Plot :=
  { title, subtitle
    x := { scale := .categorical (rows.map Row.name) }
    y := probabilityAxis
    layers := #[Layer.from (rows.extract 0 1) (rowAes true) (.bar 0 64) .blue,
                Layer.from (rows.extract 1 2) (rowAes true) (.bar 0 64) .orange] }

def comparisons : Figure :=
  { title := "Local inference choices change the target"
    description := "Exact finite companions · executed rational results · common probability scale"
    columns := 3
    plots := #[
      comparison "Ownership normalizer" "Probability of the second geometry" comparisonRows[0]!,
      comparison "Entity-name sharing" "Probability that both records share an entity" comparisonRows[1]!,
      comparison "Normalize an estimated mass" "Probability assigned to the first alternative" comparisonRows[2]!] }

/-- Enumerate the carrier explicitly, retaining zero-probability assignments. -/
def graphicsStates : Array (Bool × Bool) :=
  #[false, true] |>.flatMap fun g => #[false, true] |>.map fun owner => (g, owner)

def hospitalStates : Array (Bool × (Bool × Bool)) :=
  #[false, true] |>.flatMap fun shared =>
    #[false, true] |>.flatMap fun first =>
      #[false, true] |>.map fun second => (shared, (first, second))

private def geometryLabel (s : Bool × Bool) : String :=
  s!"G{if s.1 then 1 else 0}/O{if s.2 then 1 else 0}"

private def hospitalLabel (s : Bool × (Bool × Bool)) : String :=
  s!"{if s.1 then "S" else "D"}:{if s.2.1 then "B" else "A"}{if s.2.2 then "B" else "A"}"

def graphicsJoint (oracle : Bool := false) : Array Row := graphicsStates.map fun state =>
  let mass := if oracle then
      InverseGraphics.sourceTable.val.weightWhere fun (value : Bool × Bool) => value == state
    else InverseGraphics.output.val.integral fun (draw : (Bool × Bool) × Ch.Finite.NNTerm) =>
      if draw.1 == state then draw.2 else Ch.Finite.NNTerm.zero
  let total :=
    if oracle then InverseGraphics.sourceTable.val.total else InverseGraphics.weightedEvidence
  ⟨geometryLabel state, displayRat (Ch.Finite.NNTerm.div mass total).val⟩

def hospitalJoint (oracle : Bool := false) : Array Row := hospitalStates.map fun state =>
  let mass := if oracle then
      Hospital.sourceTable.val.weightWhere fun (value : Bool × (Bool × Bool)) => value == state
    else Hospital.output.val.integral fun (draw : (Bool × (Bool × Bool)) × Ch.Finite.NNTerm) =>
      if draw.1 == state then draw.2 else Ch.Finite.NNTerm.zero
  let total := if oracle then Hospital.sourceTable.val.total else Hospital.weightedEvidence
  ⟨hospitalLabel state, displayRat (Ch.Finite.NNTerm.div mass total).val⟩

private def jointPlot (title subtitle : String) (weighted oracle : Array Row) : Plot :=
  { title, subtitle
    x := { label := "Joint latent assignment", scale := .categorical (weighted.map Row.name) }
    y := probabilityAxis
    layers := #[Layer.from weighted (rowAes true) (.bar 0 32) .blue "Weighted execution",
                Layer.from oracle (rowAes false) (.point 4) .orange "Source oracle"] }

def jointStates : Figure :=
  { title := "Weighted execution retains the joint posterior"
    description := "Finite companions · exact expectations of delivered weights · dots independently evaluate the source"
    columns := 2, panelWidth := 650, panelHeight := 410
    plots := #[
      jointPlot "Geometry and owner" "G = geometry, O = owner; all 4 assignments"
        (graphicsJoint false) (graphicsJoint true),
      jointPlot "Record linking and names" "S = shared, D = distinct; all 8 assignments, including zeros"
        (hospitalJoint false) (hospitalJoint true)] }

/-- Increasing mass order is explicit; the renderer never sorts path data. -/
def normalizationCurve : Array (NNRat × NNRat) := (List.range 81).toArray.map fun (i : Nat) =>
  let mass : NNRat := ⟨(i : Rat) * (1 / 40),
    Rat.mul_nonneg (Rat.natCast_nonneg (a := i)) (by decide +kernel)⟩
  (mass, Teaching.normalizedFirst mass)

private def curveAes : Aes (NNRat × NNRat) :=
  { x := fun row => .number (displayNumber row.1.val)
    y := fun row => .number (displayNumber row.2.val) }

private def horizontal (value : Rat) : Array Datum :=
  #[{ x := .number 0, y := .number (displayNumber value),
      x2 := some (.number 2), y2 := some (.number (displayNumber value)) }]

def normalization : Figure := Id.run do
  let mean := Teaching.innerEstimate.integral id
  let exact := Teaching.normalizedFirst mean
  let plugIn := Teaching.innerEstimate.integral Teaching.normalizedFirst
  let support := Teaching.innerEstimate.weights.toArray.map fun row =>
    (row.1, Teaching.normalizedFirst row.1)
  return {
    title := "Normalization does not commute with expectation"
    description := s!"Finite witness · E[Z] = {mean.val} · E[Z/(Z+1)] = {plugIn.val} · E[Z]/(E[Z]+1) = {exact.val}"
    panelWidth := 760, panelHeight := 440
    plots := #[{
      title := "Normalize against a fixed competing mass of 1"
      subtitle := "Estimator support: " ++ String.intercalate "; "
        (Teaching.innerEstimate.weights.map fun row => s!"Z = {row.1.val} with probability {row.2.val}")
      x := { label := "Unnormalized mass Z", scale := .quantitative (some ⟨0, 2⟩) }
      y := probabilityAxis
      layers := #[
        { mark := .rule 1, data := horizontal plugIn.val, color := .orange,
          legend := s!"Mean after: {plugIn.val}" },
        { mark := .rule 1, data := horizontal exact.val, color := .green,
          legend := s!"Normalize mean: {exact.val}" },
        Layer.from normalizationCurve curveAes (.path 2) .blue "Z/(Z+1)",
        Layer.from support curveAes (.point 5) .orange,
        Layer.from #[(mean, exact)] curveAes (.point 5) .green] }] }

/-- Check the display transformations against independent exact source laws. -/
def checkData : IO Unit := do
  unless displayRat InverseGraphics.weightedEvidence.val > 0 &&
      displayRat Hospital.weightedEvidence.val > 0 do
    throw (IO.userError "posterior plots require positive evidence")
  for (weighted, oracle) in #[(graphicsJoint false, graphicsJoint true),
      (hospitalJoint false, hospitalJoint true)] do
    unless weighted.map Row.value == oracle.map Row.value do
      throw (IO.userError "plotted weighted posterior disagrees with source oracle")
    unless weighted.foldl (fun total row => total + row.value) (0 : Rat) == 1 do
      throw (IO.userError "plotted joint probabilities do not sum to one")
  unless ((hospitalJoint false).filter (fun row => row.value == 0)).size == 2 do
    throw (IO.userError "Hospital plot lost its impossible shared-name assignments")

/-- A plain-text companion keeps exact values available without reading pixels. -/
def valuesText : String := Id.run do
  let mut out := "Finite companion results (exact rationals, not full-model benchmarks)\n"
  for rows in comparisonRows do
    for row in rows do out := out ++ s!"{row.name}: {row.value}\n"
  out := out ++ s!"Graphics evidence: {InverseGraphics.weightedEvidence.val.render}\n"
  out := out ++ s!"Hospital evidence: {Hospital.weightedEvidence.val.render}\n"
  for row in graphicsJoint do out := out ++ s!"graphics {row.name}: {row.value}\n"
  for row in hospitalJoint do out := out ++ s!"Hospital {row.name}: {row.value}\n"
  return out

def write (directory : System.FilePath) : IO Unit := do
  checkData
  IO.FS.createDirAll directory
  for (name, figure) in #[("comparisons.svg", comparisons), ("joint-states.svg", jointStates),
      ("normalization.svg", normalization)] do
    let svg ← match figure.svg with
      | .ok svg => pure svg
      | .error error => throw (IO.userError s!"{name}: {error}")
    let path := directory / name
    IO.FS.writeFile path svg
    IO.println s!"wrote {path}"
  IO.FS.writeFile (directory / "values.txt") valuesText

end RePPL.Examples.Plots
