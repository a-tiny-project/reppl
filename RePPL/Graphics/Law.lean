module

public import RePPL.Graphics.Grammar
public import RePPL.Ch.Exact.Table
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Data.Random
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Random
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Figures of exact tables. The masses stay rational until a mark is placed,
and each bar is labelled from the exact value it was placed from. -/

set_option autoImplicit false

namespace RePPL.Graphics

open Grammar

def ratio (q : Rat) : String :=
  if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"

instance : Label Rat := ⟨ratio⟩

/-- A rational to `places` decimal places, rounded half up. -/
def decimal (q : Rat) (places : Nat := 4) : String :=
  let scale : Nat := 10 ^ places
  let rounded := (q * scale + 1 / 2).floor
  let digits := toString (rounded.natAbs % scale)
  let padding := "".pushn '0' (places - digits.length)
  s!"{if rounded < 0 then "-" else ""}{rounded.natAbs / scale}.{padding}{digits}"

/-- A mass as a bar's label: the exact ratio where it is at most twelve
characters, and otherwise its decimal to four places after `≈`. -/
def massLabel (q : Rat) : String :=
  let exact := ratio q
  if exact.length ≤ 12 then exact else s!"≈ {decimal q}"

/-- Conversion belongs at the display boundary. -/
def displayNumber (q : Rat) : Float :=
  (if q.num < 0 then -q.num.natAbs.toFloat else q.num.natAbs.toFloat) / q.den.toFloat

/-- The fractions `0/parts` to `parts/parts`. -/
def fractions (parts : Nat) : Array Rat :=
  (Array.range (parts + 1)).map fun (k : Nat) => mkRat k (max parts 1)

/-- Extract exact rational probabilities for each named outcome from an exact
finite enumeration table (`Ch.Exact.Table`), ordering rows by `order` first
(filling missing listed names with mass `0`) and summing repeated names.

Returns `.error` if any table weight is not a rational literal. -/
def masses {α : Type} (table : Ch.Exact.Table α) (name : α → String)
    (order : Array String := #[]) : Except String (Array (String × Rat)) := do
  let mut rows : Array (String × Rat) := order.map fun each => (each, 0)
  for (value, weight) in table.weights do
    let some mass := weight.rational?
      | throw s!"the mass of {name value} is not a rational: {weight.val.render}"
    let named := name value
    match rows.findIdx? (·.1 == named) with
    | some index => rows := rows.modify index fun row => (row.1, row.2 + mass.val)
    | none => rows := rows.push (named, mass.val)
  return rows

/-- Plot a table of exact rational outcome masses as a categorical bar chart,
labeling each bar with its exact fraction (or a four-decimal approximation when
the fraction string exceeds twelve characters).

When every mass lies in `[0, 1]`, fixes the y-axis domain to `[0, 1]` so frames
across a parameter sweep stay directly comparable. -/
def Grammar.Plot.masses (rows : Array (String × Rat)) (title : String := "")
    (subtitle : String := "") (measure : String := "Probability") : Plot :=
  let within := rows.all fun row => 0 ≤ row.2 && row.2 ≤ 1
  { title,
    subtitle,
    x := { scale := .categorical (rows.map (·.1)) }
    y := { label := measure,
           scale := .quantitative (if within then some ⟨0, 1⟩ else none) true }
    layers := #[Layer.from rows
      { x := fun row => .category row.1,
        y := fun row => .number (displayNumber row.2),
        label := fun row => massLabel row.2 } .bar] }

/-- Draw `count` independent pseudo-random samples directly from an exact
rational discrete distribution `rows` using `seed`, returning the observed tally
for each outcome.

Scales all rational probabilities to a common integer denominator so sampling
introduces no floating-point rounding bias between the exact masses and the
simulated counts. These are synthetic table draws rather than runs of a compiled
sampler. -/
def draws (rows : Array (String × Rat)) (count : Nat) (seed : Nat := 42) :
    Array (String × Nat) := Id.run do
  let parts : Nat := rows.foldl (fun (parts : Nat) row => Nat.lcm parts row.2.den) 1
  let shares : Array Nat := rows.map fun row => (row.2 * (parts : Rat)).num.toNat
  let whole := shares.foldl (· + ·) 0
  let mut seen := rows.map fun _ => 0
  if whole == 0 then return rows.map fun row => (row.1, 0)
  let mut generator := mkStdGen seed
  for _ in [0:count] do
    let (drawn, next) := randNat generator 0 (whole - 1)
    generator := next
    let mut below := 0
    for share in shares, index in [0:shares.size] do
      below := below + share
      if drawn < below then
        seen := seen.modify index (· + 1)
        break
  return rows.zipWith (fun row times => (row.1, times)) seen

/-- Overlay empirical draw frequencies (blue bars) against exact rational target
probabilities (orange points) for a discrete distribution on a fixed `[0, 1]`
axis. -/
def Grammar.Plot.draws (rows : Array (String × Rat)) (seen : Array (String × Nat))
    (title : String := "") (subtitle : String := "") (measure : String := "Probability") : Plot :=
  let total := seen.foldl (fun total row => total + row.2) 0
  { title,
    subtitle,
    x := { scale := .categorical (rows.map (·.1)) }
    y := { label := measure, scale := .quantitative (some ⟨0, 1⟩) true }
    layers := #[
      Layer.from seen
        { x := fun row => .category row.1,
          y := fun row => .number (if total == 0 then 0 else row.2.toFloat / total.toFloat) }
        .bar .blue "drawn",
      Layer.from rows
        { x := fun row => .category row.1,
          y := fun row => .number (displayNumber row.2) }
        (.point 5) .orange "exact"] }

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
