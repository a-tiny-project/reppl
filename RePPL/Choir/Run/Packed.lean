module

public import RePPL.Choir.Lower
public import RePPL.Ch.Surface.Reflect

@[expose] public section

/-! The program a run lowers, and the form the kernel compares.

A run declaration names a program in any context, `Γ ⊢ Prob τ`. `Delivered`
holds it with its context and result type as one value. A closed program keeps
its empty context and is lowered as it is. An open context is packed into one
argument, a variable alone or the head paired with the rest, and the code reads
each variable out of it. `Packed` is that closed or one-argument program,
`Delivered.packed` builds it, and `Packed.lower` lowers exactly the code held at
its closed or one-argument entry.

The kernel compares the whole `Packed` value a run lowered, argument and result
types included, with `Delivered.packed` of the source term
(`RePPLRun.Verdict`). Its argument is `Option Ty`, so a closed program
and one taking an explicit `unit` are different values. -/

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
