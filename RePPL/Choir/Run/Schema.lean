module

public import RePPL.Choir.Dialect

@[expose] public section

/-! A run's parameters: named slots of its program's Church context.

`#run draws := inference.exhibit with keep ∈ [0, 1] := 3/4` says that the
program's context has one slot, that a control moves its value over `[0, 1]`,
and that a run starts at `3/4`. The name labels the slot. It rebinds no Lean
constant: the delivered program is one piece of code with an input variable,
and a value reaches it only as the argument of a call.

Clauses are written in Church's source order, outermost first, while a context
lists its innermost variable first. So of `n` clauses, clause `i` labels context
index `n - 1 - i`, and that slot's type must be the clause's carrier. A call's
argument packs the context head first (`RePPL.Choir.Run.Packed.pack`), so its words hold
slot `0`, then slot `1`, and so on: the last clause's value comes first.

A carrier is one of the four real types, and its range must lie inside the
carrier's values: `unitInterval` within `[0, 1]`, `nnreal` at or above `0`,
`positive` above `0`, and `real` anywhere. Bounds and defaults are finite
doubles, and negative zero is stored as zero, so equal values have equal bits.
A value a client asks for is admitted by `Parameter.admit`: it must be finite
(refusing `nan` and `infinite`), canonicalized so `-0.0` becomes `0.0`, and
within `[lower, upper]` (refusing `below` and `above`). -/

set_option autoImplicit false

namespace RePPL.Choir.Run.Schema

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A double with negative zero replaced by zero, so that equal values have
equal bits. -/
def canonical (value : Float) : Float := if value == 0 then 0 else value

/-- Whether `ty` is a real carrier a control can move, and the least value it
admits, with whether that value is itself admitted. -/
def realCarrier? : Ty → Option (Float × Bool)
  | .real domain =>
      if domain = .all then some (-(1 : Float) / 0, false)
      else if domain = .nonneg then some (0, true)
      else if domain = .positive then some (0, false)
      else if domain = .unitInterval then some (0, true)
      else none
  | _ => none

/-- The greatest value a real carrier admits. -/
def carrierUpper : Ty → Float
  | .real domain => if domain = .unitInterval then 1 else (1 : Float) / 0
  | _ => (1 : Float) / 0

/-- How a client moves a parameter. Every parameter has one control, a slider
over its range, which the protocol's manifest names `interval`
(`Control.key`). -/
inductive Control where
  | interval
  deriving DecidableEq, Repr, Inhabited

/-- The control's name in the protocol's manifest. -/
def Control.key : Control → String
  | .interval => "interval"

/-- One `with name ∈ [lower, upper] := default` clause, checked: the slot it
labels, the slot's carrier, its control, its range and its default. -/
structure Parameter where
  name : String
  carrier : Ty
  control : Control := .interval
  lower : Float
  default : Float
  upper : Float
  /-- The default as the source spells it, such as `3/4`. It is not
  authoritative: the default's bits are. -/
  sourceText : String
  /-- The context index this clause labels, innermost first. -/
  slot : Nat

/-- Why a value was not admitted to a parameter. -/
inductive Admission.Refusal where
  | nan
  | infinite
  | below
  | above
  deriving DecidableEq, Repr

/-- Admit a value asked of `parameter`: finite, within its range, with negative
zero stored as zero. -/
def Parameter.admit (parameter : Parameter) (value : Float) : Except Admission.Refusal Float := do
  if value.isNaN then throw .nan
  if value.isInf then throw .infinite
  let value := canonical value
  if value < parameter.lower then throw .below
  if value > parameter.upper then throw .above
  return value

/-- A clause as written: its name, bounds and default, each already rounded to
a double, and the default's spelling. -/
structure Clause where
  name : String
  lower : Float
  default : Float
  upper : Float
  sourceText : String

/-- Check `clauses` against the context they label, as the module comment
states, and give the parameters in clause order. No clauses is the empty
schema, whatever the context: such a run passes zeros. -/
def check (context : Ctx) (clauses : Array Clause) : Except String (Array Parameter) := do
  if clauses.isEmpty then return #[]
  if context.isEmpty then throw "the program is closed, so it has no slot a parameter could label"
  unless clauses.size == context.length do
    throw s!"{clauses.size} parameters label a context of {context.length} slots"
  let mut parameters := #[]
  for clause in clauses, index in [0 : clauses.size] do
    if parameters.any (·.name == clause.name) then throw s!"two parameters are named {clause.name}"
    let slot := clauses.size - 1 - index
    let some carrier := context[slot]? | throw s!"{clause.name} labels no slot"
    let some (least, admitsLeast) := realCarrier? carrier
      | throw s!"{clause.name} labels a slot of type {Dialect.typeKey carrier}, \
          which no control moves: a parameter's carrier is real, nnreal, positive or interval"
    let outside (value : Float) := !value.isFinite ||
      value < least || (value == least && !admitsLeast) || value > carrierUpper carrier
    if outside clause.lower || outside clause.upper then
      throw s!"{clause.name}'s range is outside the values of {Dialect.typeKey carrier}"
    unless clause.lower <= clause.upper do
      throw s!"{clause.name}'s range is empty"
    unless clause.lower <= clause.default && clause.default <= clause.upper do
      throw s!"{clause.name}'s default is outside its range"
    parameters := parameters.push
      { name := clause.name, carrier, lower := canonical clause.lower,
        default := canonical clause.default, upper := canonical clause.upper,
        sourceText := clause.sourceText, slot }
  return parameters

/-- The words of a call's argument holding `values`, one per parameter in
clause order: slot `0` first, as the context packs. -/
def words (parameters : Array Parameter) (values : Array Float) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (8 * parameters.size)
  for slot in [0 : parameters.size] do
    let value := (parameters.zip values).find? (·.1.slot == slot) |>.map (·.2) |>.getD 0
    let bits := (canonical value).toBits
    for byte in [0 : 8] do
      bytes := bytes.push (bits >>> (8 * byte).toUInt64).toUInt8
  return bytes

end RePPL.Choir.Run.Schema
