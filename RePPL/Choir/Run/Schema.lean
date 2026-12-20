module

public import RePPL.Choir.Dialect

@[expose] public section

/-! # Connecting notebook controls to program inputs

Consider `#run draws := inference.exhibit with keep ∈ [0, 1] := 3/4`. The
program has one input. A slider labeled `keep` starts at `3/4` and can vary
over the unit interval. Moving the slider supplies a new argument to the same
compiled program. The name identifies the control and leaves the Lean
definitions in scope unchanged.

We write the parameters in source order, starting with the outermost variable.
A Church context lists the innermost variable first. With `n` parameters,
clause `i` therefore specifies context slot `n - 1 - i`. The compiled program
takes its argument in context order, so the value of the last clause occupies
the first word.

The interval must lie in the domain of the corresponding Church type. A
`unitInterval` input takes values in `[0, 1]`, an `nnreal` input takes
nonnegative values, and a `positive` input excludes zero. A `real` input can
take any finite double. We check the bounds, default and subsequent inputs for
finiteness, and store both signs of zero as `0.0`. -/

set_option autoImplicit false

namespace RePPL.Choir.Run.Schema

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A double with negative zero replaced by zero, so that equal values have
equal bits. -/
def canonical (value : Float) : Float := if value == 0 then 0 else value

/-- For a real type supported by the controls, return its lower bound and
whether the bound belongs to the domain. -/
def realCarrier? : Ty → Option (Float × Bool)
  | .real domain =>
      if domain = .all then some (-(1 : Float) / 0, false)
      else if domain = .nonneg then some (0, true)
      else if domain = .positive then some (0, false)
      else if domain = .unitInterval then some (0, true)
      else none
  | _ => none

/-- The upper bound is one for the unit interval and positive infinity for the
other supported domains. -/
def carrierUpper : Ty → Float
  | .real domain => if domain = .unitInterval then 1 else (1 : Float) / 0
  | _ => (1 : Float) / 0

/-- A slider over a parameter's range. The manifest identifies this control as
`interval`. -/
inductive Control where
  | interval
  deriving DecidableEq, Repr, Inhabited

/-- The control's name in the protocol's manifest. -/
def Control.key : Control → String
  | .interval => "interval"

/-- A checked parameter with its context slot, type, control, interval and
default value. -/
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

/-- The reason a control rejected an input value. -/
inductive Admission.Refusal where
  | nan
  | infinite
  | below
  | above
  deriving DecidableEq, Repr

/-- Check that the value is finite and in range. Store negative zero as zero.
-/
def Parameter.admit (parameter : Parameter) (value : Float) : Except Admission.Refusal Float := do
  if value.isNaN then throw .nan
  if value.isInf then throw .infinite
  let value := canonical value
  if value < parameter.lower then throw .below
  if value > parameter.upper then throw .above
  return value

/-- A parameter name, its rounded bounds and default, and the original
spelling of the default. -/
structure Clause where
  name : String
  lower : Float
  default : Float
  upper : Float
  sourceText : String

/-- Match each clause to a distinct input and check its range and default.
Return parameters in source order. An empty list of clauses requests no
controls, even for a program with inputs. -/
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

/-- Pack the values supplied in clause order into the argument of a call.
Write one word per parameter, starting with context slot zero. -/
def words (parameters : Array Parameter) (values : Array Float) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (8 * parameters.size)
  for slot in [0 : parameters.size] do
    let value := (parameters.zip values).find? (·.1.slot == slot) |>.map (·.2) |>.getD 0
    let bits := (canonical value).toBits
    for byte in [0 : 8] do
      bytes := bytes.push (bits >>> (8 * byte).toUInt64).toUInt8
  return bytes

end RePPL.Choir.Run.Schema
