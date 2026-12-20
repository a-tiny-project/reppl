module
public import RePPL.Api
public import Lean.Syntax

public import RePPL.Choir.Run.Schema
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The run declaration's syntax and its numeric literals.

`#run name := term` names a run of the program `term` denotes.
`#run name := term with x ∈ [lower, upper] := default, ...` also names the slots
of its context that controls move, outermost first (`RePPL.Choir.Run.Schema`).

A bound or default is a literal: a natural or a decimal, optionally negated and
optionally divided by a natural, as in `3/4`, `0.75`, `-2.5e-1` or `1/3`. Its
value is an exact fraction, rounded once to the nearest double, ties to even
(`nearest`). Rounding its numerator and denominator first and dividing would
round twice: `9007199254740993/3` is `3002399751580331` exactly, while dividing
the nearest doubles gives `3002399751580330.5`. A literal past the largest
finite double is refused. Negative zero is read as zero. -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run.Syntax

/-- A numeric literal of a run's parameter clause. -/
syntax runNumber := ("-")? (num <|> scientific) ("/" num)?

/-- `name ∈ [lower, upper] := default`: one slot a control moves. -/
syntax runParameter := ident " ∈ " "[" runNumber ", " runNumber "]" " := " runNumber

/-- Compile and run a delivered probabilistic sampler directly from a Lean file
or notebook, measuring compilation time, first-draw latency, and sampling
throughput, with optional interactive parameter ranges (`with x ∈ [lo, hi] :=
default`).

**Obligations.** `term` must elaborate to a probability-graded `λCh` program
lowerable by Choir. Each optional `name ∈ [lower, upper] := default` clause
binds a parameter slot in the program's context with a default value inside the
declared bounds. Execution uses the registered `Church.Run.runExecutor` when
`Church.Run` is imported.

**Surface spelling.** `#run myRun := mySampler` or
`#run myRun := mySampler with rate ∈ [0.1, 5.0] := 1.0`. -/
@[api commands]
syntax (name := runCommand)
  "#run " ident " := " term (" with " runParameter,+)? : command

/-- The double nearest `numerator / denominator`, ties to even, or none when it
is past the largest finite double. The quotient is scaled by a power of two to
53 significant bits, or to the subnormal scale `2^-1074`, and its remainder
decides the last bit, so the fraction is rounded once. -/
def nearest (numerator denominator : Nat) : Option Float := do
  if numerator == 0 || denominator == 0 then return 0
  let divide (shift : Int) : Nat × Nat × Nat :=
    if 0 ≤ shift then
      let scaled := numerator <<< shift.toNat
      (scaled / denominator, scaled % denominator, denominator)
    else
      let scaled := denominator <<< (-shift).toNat
      (numerator / scaled, numerator % scaled, scaled)
  -- The quotient at this shift lies in [2^51, 2^53).
  let mut shift : Int := 52 - ((numerator.log2 : Int) - denominator.log2)
  if (divide shift).1 < 2 ^ 52 then shift := shift + 1
  if shift > 1074 then shift := 1074
  let (quotient, remainder, divisor) := divide shift
  let up := 2 * remainder > divisor || (2 * remainder == divisor && quotient % 2 == 1)
  let quotient := if up then quotient + 1 else quotient
  let (mantissa, scale) := if quotient == 2 ^ 53 then (2 ^ 52, shift - 1) else (quotient, shift)
  -- The largest finite double is (2^53 - 1) * 2^971.
  if scale < -971 then none
  -- A mantissa below 2^52 is subnormal, at scale 1074, and is its own bits.
  -- Otherwise the biased exponent is 1075 - scale, and the leading bit is implicit.
  if mantissa < 2 ^ 52 then return Float.ofBits mantissa.toUInt64
  let biased := (1075 - scale).toNat
  return Float.ofBits ((biased <<< 52) + (mantissa - 2 ^ 52)).toUInt64

/-- A numerator and denominator rounded once to the nearest double. -/
def rounded (numerator denominator : Nat) : Except String Float := do
  if denominator == 0 then throw "a literal divides by zero"
  let some value := nearest numerator denominator
    | throw "a literal is past the largest finite double"
  return value

/-- Read a literal as the double it is rounded to, with its spelling. -/
def readNumber (stx : Syntax) : Except String (Float × String) := do
  let negative := !stx[0].getArgs.isEmpty
  let body := stx[1]
  let (numerator, denominator, text) ← match body.isNatLit?, body.isScientificLit? with
    | some value, _ => pure (value, 1, toString value)
    | none, some (mantissa, negativeExponent, exponent) =>
        let text := body[0].getAtomVal
        if negativeExponent then pure (mantissa, 10 ^ exponent, text)
        else pure (mantissa * 10 ^ exponent, 1, text)
    | none, none => throw "a parameter's bound or default is not a numeric literal"
  let parts := stx[2].getArgs
  let parts := if parts.size == 1 then parts[0]!.getArgs else parts
  let (divisor, text) ← match parts with
    | #[] => pure (1, text)
    | parts =>
        let some divisor := parts.back!.isNatLit? | throw "a literal divides by a non-natural"
        pure (divisor, s!"{text}/{divisor}")
  let value ← rounded numerator (denominator * divisor)
  return (Schema.canonical (if negative then -value else value), if negative then "-" ++ text else text)

/-- A parameter clause as written, its literals rounded. -/
def readClause (stx : Syntax) : Except String Schema.Clause := do
  let name := stx[0].getId.eraseMacroScopes.toString
  let (lower, _) ← readNumber stx[3]
  let (upper, _) ← readNumber stx[5]
  let (default, sourceText) ← readNumber stx[8]
  return { name, lower, default, upper, sourceText }

end RePPL.Choir.Run.Syntax

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
