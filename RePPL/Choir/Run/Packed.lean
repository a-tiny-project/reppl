module

public import RePPL.Choir.Lower
public import RePPL.Ch.Surface.Reflect

@[expose] public section

/-! # Passing a program's inputs to the compiler

A `Delivered` value packages a probabilistic program `Γ ⊢ Prob τ` with its
context `Γ` and result type `τ`. To compile an open program, we combine the
variables in `Γ` into one argument and replace each use of a variable by the
corresponding projection. For one variable we pass its value directly. For two
or more we pair the first value with the remaining values, recursively.

A closed program takes no argument. In `Packed` we record this as `none`,
which distinguishes a closed program from one with a single argument of type
`unit`.

`Packed.lower` compiles the resulting program. To check which program we
compiled, `RePPLRun.Verdict` asks the kernel to compare the entire `Packed`
value, including both types, with `Delivered.packed` applied to the original
term. -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run.Packed

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A program with its context and its result type, as one value to evaluate. -/
structure Delivered where
  context : Ctx
  result : Ty
  code : Code context .prob result

/-- A context's variables as one argument: nothing for no variables, a variable
alone, or the head paired with the rest. -/
def pack : Ctx → Ty
  | [] => .unit
  | [ty] => ty
  | ty :: rest => .product ty (pack rest)

/-- Read each variable of `context` out of `value`, its packed argument. -/
def unpackAt {packed : Ty} :
    (context : Ctx) → Val [packed] (pack context) → Substitution context [packed]
  | [], _ => fun boundVar => nomatch boundVar
  | [_], value =>
      fun boundVar =>
        match boundVar with
        | .head => value
  | _ :: _ :: _, value =>
      fun boundVar =>
        match boundVar with
        | .head => .fst value
        | .tail boundVar => unpackAt _ (.snd value) boundVar

/-- A closed program, or a program reading its context from one argument.
This is what a run lowers, and what the kernel compares with the term it
came from. -/
structure _root_.RePPL.Choir.Run.Packed where
  argument : Option Ty
  result : Ty
  code : Code argument.toList .prob result

instance : ToExpr Packed where
  toExpr packed := mkApp3 (mkConst ``Packed.mk) (toExpr packed.argument) (toExpr packed.result)
    (toExpr packed.code)
  toTypeExpr := mkConst ``Packed

/-- Closed code stays in its empty context. Only open code is substituted. -/
def Delivered.packed : Delivered → Packed
  | ⟨[], result, code⟩ => ⟨none, result, code⟩
  | ⟨ty :: context, result, code⟩ =>
      ⟨some (pack (ty :: context)), result, code.subst (unpackAt (ty :: context) (.var .head))⟩

/-- Lower exactly the code held, at its closed or one-argument entry, each
guarded loop trying its attempt at most `budget` times. -/
def lower [Lower.Fusion.Fusions] (budget : Dialect.Loops) : Packed → Option Dialect.Module
  | ⟨none, _, code⟩ => Lower.lowerWithin budget code
  | ⟨some _, _, code⟩ => Lower.lowerWithinAt budget code

/-- What evaluation of a run's source yields: its context, which names the
slots its parameters label, and its packed program. -/
structure Evaluated where
  context : Ctx
  packed : Packed

/-- A delivered program's context and packed program. -/
def Delivered.evaluated (delivered : Delivered) : Evaluated := ⟨delivered.context, delivered.packed⟩

end RePPL.Choir.Run.Packed
