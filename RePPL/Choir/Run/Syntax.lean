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

/-! # Parameters of a run

A run can specify a range and a default value for each input of a program. For
example, in `#run draws := sampler with keep ∈ [0, 1] := 3/4` we can vary
`keep` from zero to one, starting at `3/4`. Write the parameters in the order
they occur in the source, outermost first.

Bounds and defaults can be integers or decimals, optionally negated and
optionally divided by a natural number. We parse `3/4`, `0.75` and `-2.5e-1`
as exact fractions, then round once to the nearest double, breaking ties
toward an even significand.

Rounding the operands before dividing can change the answer. For example,
`9007199254740993/3` is exactly `3002399751580331`, but dividing the nearest
doubles gives `3002399751580330.5`. We reject overflow and represent negative
zero as zero. -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run.Syntax

/-- A numeric literal of a run's parameter clause. -/
syntax runNumber := ("-")? (num <|> scientific) ("/" num)?

/-- A name, interval and default value for one input of a program. -/
syntax runParameter := ident " ∈ " "[" runNumber ", " runNumber "]" " := " runNumber

/-- Use `#run myRun := mySampler` to prepare a sampler while Lean checks the
declarations it uses. Import `RePPLRun` to see the size of the written module
and the verdict on the program. Import `Church.Run` to execute the sampler as
well.

Supply a probability-graded λCh program that Choir can lower. For a sampler
with one real input we can write `#run myRun := mySampler with rate ∈ [0.1,
5.0] := 1.0`. If we specify ranges, each input needs a range and a default in
that range. -/
@[api commands]
syntax (name := runCommand)
  "#run " ident " := " term (" with " runParameter,+)? : command

/-- Round a fraction with a positive denominator to the nearest double,
breaking ties toward an even significand. Return `none` on overflow.

The difference of the operands' binary logarithms gives an initial shift with
quotient in `[2^51, 2^53)`. Shift once more if necessary to get 53 significant
bits, stopping at the subnormal scale `2^-1074`. The remainder determines the
last bit.

For a subnormal result the mantissa gives the bits directly. Otherwise the
leading bit is implicit and the biased exponent is `1075 - scale`. The largest
finite result is `(2^53 - 1) * 2^971`. -/
def nearest (numerator denominator : Nat) : Option Float := do
  if numerator == 0 || denominator == 0 then return 0
  let divide (shift : Int) : Nat × Nat × Nat :=
    if 0 ≤ shift then
      let scaled := numerator <<< shift.toNat
      (scaled / denominator, scaled % denominator, denominator)
    else
      let scaled := denominator <<< (-shift).toNat
      (numerator / scaled, numerator % scaled, scaled)
  let mut shift : Int := 52 - ((numerator.log2 : Int) - denominator.log2)
  if (divide shift).1 < 2 ^ 52 then shift := shift + 1
  if shift > 1074 then shift := 1074
  let (quotient, remainder, divisor) := divide shift
  let up := 2 * remainder > divisor || (2 * remainder == divisor && quotient % 2 == 1)
  let quotient := if up then quotient + 1 else quotient
  let (mantissa, scale) := if quotient == 2 ^ 53 then (2 ^ 52, shift - 1) else (quotient, shift)
  if scale < -971 then none
  if mantissa < 2 ^ 52 then return Float.ofBits mantissa.toUInt64
  let biased := (1075 - scale).toNat
  return Float.ofBits ((biased <<< 52) + (mantissa - 2 ^ 52)).toUInt64

/-- Check the denominator and round the fraction once, reporting division by
zero or overflow. -/
def rounded (numerator denominator : Nat) : Except String Float := do
  if denominator == 0 then throw "a literal divides by zero"
  let some value := nearest numerator denominator
    | throw "a literal is past the largest finite double"
  return value

/-- Return the rounded value of a literal together with its original spelling.
-/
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

/-- Parse a parameter clause and round its bounds and default. -/
def readClause (stx : Syntax) : Except String Schema.Clause := do
  let name := stx[0].getId.eraseMacroScopes.toString
  let (lower, _) ← readNumber stx[3]
  let (upper, _) ← readNumber stx[5]
  let (default, sourceText) ← readNumber stx[8]
  return { name, lower, default, upper, sourceText }

end RePPL.Choir.Run.Syntax

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
