module

public import Lean.Meta.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Arguments read by binder name.

A metaprogram that reads a constant's arguments by position breaks silently
when a binder is inserted before the one it reads. These read each argument by
the name of its binder instead, so an inserted binder moves no read. The
integral-certificate registry reads `HasRealIntegral`'s measure this way, and
the printer, the finite fold and the bounded-site reader read a scalar
operation's `op` and operands.
-/

set_option autoImplicit false

namespace RePPL.Ch.Registry.Arguments

open Lean Meta

/-- The names of a type's leading binders. -/
def binderNames : Expr → Array Name → Array Name
  | .forallE name _ body _, found => binderNames body (found.push name)
  | _, found => found

/-- How a type's leading binders are bound, explicitly or not. -/
def binderInfos : Expr → Array BinderInfo → Array BinderInfo
  | .forallE _ _ body info, found => binderInfos body (found.push info)
  | _, found => found

/-- The arguments of `constant` in `term`, read by binder name: the argument at
each place is paired with the name `constant`'s signature gives that place, so
an argument inserted before another moves no read. The read is syntactic. It
assigns nothing, so a proof reads as any other term does. A term applied past
`constant`'s own binders, as a plan whose result is a function is, is read on
the part those binders cover. A term with another head, or one too short to
reach every binder, reads as nothing. -/
def argumentsNamed? (constant : Name) (term : Expr) : MetaM (Option (Array (Name × Expr))) := do
  let term := (← instantiateMVars term).consumeMData
  unless term.getAppFn.isConstOf constant do return none
  let binders := binderNames (← getConstInfo constant).type #[]
  let applied := term.getAppArgs
  if applied.size < binders.size then return none
  return some (binders.zip applied)

/-- One argument of `constant` in `term`, by its binder's name. A term with
another head, or one too short to reach the binder, reads as nothing. A binder
that `constant`'s signature does not have means the reader is out of step with
the signature, which is an error naming both. -/
def argumentNamed? (constant binder : Name) (term : Expr) : MetaM (Option Expr) := do
  unless term.consumeMData.getAppFn.isConstOf constant do return none
  unless (binderNames (← getConstInfo constant).type #[]).contains binder do
    throwError "`{MessageData.ofConstName constant}` has no argument named `{binder}`"
  let some arguments ← argumentsNamed? constant term | return none
  return (arguments.find? (·.1 == binder)).map (·.2)

end RePPL.Ch.Registry.Arguments

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
