module

public import RePPL.Graphics.Law
public import RePPL.Choir.Exact
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The exact law of a delivered program as one plot. The reference
interpreter evaluates the program at a closed input, and every value it can
return gets a bar at its exact mass. -/

set_option autoImplicit false

namespace RePPL.Graphics

open Grammar RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Choir Lean

/-- Convert a rational probability in `[0, 1]` into a closed `λCh` unit-interval
input value (`Val [] 𝕀`) for passing into `Plot.exact` or `exactMasses`. Returns
`none` if the rational lies outside `[0, 1]`. -/
def chance (probability : Rat) : Option (Val [] (.real .unitInterval)) :=
  if probability.num < 0 then none
  else Exact.interval? probability.num.toNat probability.den

/-- How a result value reads on an axis. -/
partial def reading : Json → String
  | .null => "()"
  | .bool value => toString value
  | .str value => value
  | .arr parts => "(" ++ ", ".intercalate (parts.map reading).toList ++ ")"
  | other => other.compress

@[runtime_only] def probabilityTable [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result)
    (input : Option (Val [] (Exact.Context.tuple first rest))) (budget : Nat) :
    Except String (Ch.Exact.Table (result.denote Ch.Exact.Core.base)) := do
  let some value := input | throw "the input is not a value the program takes"
  let table ← (Exact.checkedTable program value budget).mapError Exact.TableError.describe
  if table.weights.isEmpty then
    throw s!"the reference run returned no outcomes at loop budget {budget}"
  return table

/-- Compute the exact discrete probability distribution of a parameterized
finite-support `λCh` program at `input`, returning each reachable outcome paired
with its exact rational probability mass.

Evaluates `program : Code (first :: rest) .prob result` using the exact
reference interpreter (`Exact.table?`) under loop budget `budget`, ordering
outcomes by `Exact.valueOrder` when available. Returns `.error` with a reason if
the input is invalid or the program cannot be enumerated exactly. -/
@[runtime_only] def exactMasses [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result)
    (input : Option (Val [] (Exact.Context.tuple first rest))) (budget : Nat := 0) :
    Except String (Array (String × Rat)) := do
  let table ← probabilityTable program input budget
  let ordered : List (result.denote Exact.Core.base × Ch.Exact.Term.NNTerm) :=
    match Exact.valueOrder result with
    | some order => table.weights.mergeSort fun left right => order left.1 right.1 != .gt
    | none => table.weights
  let mut read : List (String × Ch.Exact.Term.NNTerm) := []
  for (value, weight) in ordered do
    let some json := Exact.value? result value | throw "a result value has no reading"
    read := read ++ [(reading json, weight)]
  RePPL.Graphics.masses (Ch.Exact.Table.mk read) id

/-- Compute the exact discrete probability distribution of a closed
finite-support `λCh` program (`Code [] .prob result`) that takes no inputs,
returning each reachable outcome paired with its exact rational probability. -/
@[runtime_only] def closedMasses [Lower.Fusion.Fusions] {result : Ty}
    (program : Code [] .prob result) (budget : Nat := 0) : Except String (Array (String × Rat)) :=
  exactMasses (Exact.Context.closed program) (some .unit) budget

/-- A nonnegative real of the reference interpreter as the rational it is,
where it is a rational literal. -/
def weight? (value : (Ty.real .nonneg).denote Exact.Core.base) : Option Rat :=
  match value.val with
  | ⟨.rat literal, _⟩ => some literal
  | _ => none

/-- Compute the exact unnormalized measure of a finite-support weighted sampler
(returning `(outcome, weight)` pairs, such as a delivered `WeightedSampler`) at
`input`, summing probability times weight across every execution path that
produces each outcome.

Returns the unnormalized rational mass for every outcome without dividing by the
total evidence. Pass the result to `normalized` to obtain conditional posterior
probabilities. Returns `.error` if the input is invalid or any probability or
weight is not an exact rational. -/
@[runtime_only] def weightedMasses [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob (.product result (.real .nonneg)))
    (input : Option (Val [] (Exact.Context.tuple first rest))) (budget : Nat := 0) :
    Except String (Array (String × Rat)) := do
  let table ← probabilityTable program input budget
  let ordered :
      List ((result.denote Exact.Core.base × (Ty.real .nonneg).denote Exact.Core.base) ×
        Ch.Exact.Term.NNTerm) :=
    match Exact.valueOrder result with
    | some order => table.weights.mergeSort fun left right => order left.1.1 right.1.1 != .gt
    | none => table.weights
  let mut rows : Array (String × Rat) := #[]
  for ((value, weight), chance) in ordered do
    let some json := Exact.value? result value | throw "a result value has no reading"
    let name := reading json
    let some chance := chance.rational?
      | throw s!"the probability of {name} is not a rational: {chance.val.render}"
    let some weight := weight? weight | throw s!"a weight of {name} is not a rational"
    rows := match rows.findIdx? (·.1 == name) with
      | some index => rows.modify index fun row => (row.1, row.2 + chance.val * weight)
      | none => rows.push (name, chance.val * weight)
  return rows

/-- Compute the exact unnormalized masses of a closed weighted sampler
(`Code [] .prob (result × ℝ≥0)`) that takes no inputs. -/
@[runtime_only] def closedWeightedMasses [Lower.Fusion.Fusions] {result : Ty}
    (program : Code [] .prob (.product result (.real .nonneg))) (budget : Nat := 0) :
    Except String (Array (String × Rat)) :=
  weightedMasses (Exact.Context.closed program) (some .unit) budget

/-- Normalize a table of exact unnormalized outcome masses into a conditional
posterior probability distribution by dividing each entry by the total mass.

Returns `.error` when the masses sum to zero (zero evidence, where the
conditional distribution is undefined). -/
def normalized (masses : Except String (Array (String × Rat))) :
    Except String (Array (String × Rat)) := do
  let rows ← masses
  let total := rows.foldl (fun sum row => sum + row.2) 0
  if total == 0 then throw "the masses sum to zero, so they have no shares"
  return rows.map fun row => (row.1, row.2 / total)

/-- Rename and reorder categorical outcome rows for display (for example,
mapping `("true", "heads")` so Boolean `true` displays as `"heads"`).

Listed names appear first in the order of `names` (initialized at `zero` when
absent from `rows`), followed by any remaining rows in their original order.
Rows that map to the same display label have their values summed. -/
def arranged {β : Type} [Add β] (zero : β) (names : Array (String × String))
    (rows : Array (String × β)) : Array (String × β) := Id.run do
  let mut out : Array (String × β) := #[]
  for (_, shown) in names do
    unless out.any (·.1 == shown) do out := out.push (shown, zero)
  for (name, value) in rows do
    let shown := ((names.find? (·.1 == name)).map (·.2)).getD name
    match out.findIdx? (·.1 == shown) with
    | some index => out := out.modify index fun row => (row.1, row.2 + value)
    | none => out := out.push (shown, value)
  return out

/-- The plot, or one that carries the reason there is none, under `title`. -/
def Grammar.Plot.orProblem (title subtitle : String) :
    Except String Plot → Plot
  | .ok plot => plot
  | .error problem =>
      { title, subtitle, problem := if title.isEmpty then problem else s!"{title}: {problem}" }

/-- Plot an exact discrete distribution as a labeled bar chart, displaying each
outcome's exact rational probability directly above its bar.

Takes `masses` from `exactMasses`, `closedMasses`, `weightedMasses`, or
`normalized`, and optionally renames and orders bars via `names` (as in
`arranged`). When `masses` is an `.error`, returns a `Plot` carrying that
diagnostic in `problem`. -/
def Grammar.Plot.law (masses : Except String (Array (String × Rat))) (title : String := "")
    (subtitle : String := "") (names : Array (String × String) := #[])
    (measure : String := "Probability") : Plot :=
  Plot.orProblem title subtitle do
    return Plot.masses (arranged 0 names (← masses)) title subtitle measure

/-- Evaluate a parameterized finite-support probabilistic program at `input` and
plot its exact outcome probabilities as a bar chart, with exact rational labels
on every bar so you can inspect the ground-truth distribution directly.

Optional `names` relabel and order bars (for example, `("true", "heads")` shows
`true` as `"heads"`), with unlisted outcomes placed afterward in type order.
When the exact reference interpreter refuses the program or input, returns a
`Plot` carrying the refusal reason in `problem`. -/
@[runtime_only] def Grammar.Plot.exact [Lower.Fusion.Fusions] {first result : Ty}
    {rest : List Ty} (program : Code (first :: rest) .prob result)
    (input : Option (Val [] (Exact.Context.tuple first rest))) (title : String := "")
    (subtitle : String := "") (names : Array (String × String) := #[])
    (measure : String := "Probability") (budget : Nat := 0) : Plot :=
  Plot.law (exactMasses program input budget) title subtitle names measure

/-- Evaluate a closed finite-support probabilistic program (`Code [] .prob
result`) and plot its exact outcome distribution as a labeled bar chart.

Calls `Plot.exact` on the closed program with unit input, passing through
optional `title`, `subtitle`, `names`, `measure`, and `budget`. -/
@[runtime_only] def Grammar.Plot.closed [Lower.Fusion.Fusions] {result : Ty}
    (program : Code [] .prob result) (title : String := "") (subtitle : String := "")
    (names : Array (String × String) := #[]) (measure : String := "Probability")
    (budget : Nat := 0) : Plot :=
  Plot.exact (Exact.Context.closed program) (some .unit) title subtitle names measure budget

/-- Compare empirical draws from a sampler against the exact target distribution
in one chart: blue bars show the empirical frequency of each observed outcome,
and orange dots mark the exact target probability so sampling noise or bias
stands out immediately.

Takes exact `masses` (from `exactMasses`, `closedMasses`, or `normalized`) and
observed tallies `seen` keyed by the same outcome names. Any drawn outcome that
has zero mass under the exact law is still plotted with an exact dot at zero. -/
def Grammar.Plot.sampled (masses : Except String (Array (String × Rat)))
    (seen : Array (String × Nat)) (title : String := "") (subtitle : String := "")
    (names : Array (String × String) := #[]) (measure : String := "Probability") : Plot :=
  Plot.orProblem title subtitle do
    let seen := arranged 0 names seen
    let mut rows := arranged 0 names (← masses)
    for (name, _) in seen do
      unless rows.any (·.1 == name) do rows := rows.push (name, 0)
    return Plot.draws rows seen title subtitle measure

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
