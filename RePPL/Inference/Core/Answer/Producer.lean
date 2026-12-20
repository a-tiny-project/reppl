module

public meta import Lean.Elab.Term
public meta import Lean.Util.FoldConsts
public meta import RePPL.Ch.Registry.Arguments
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Linter.Deprecated
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Linter.Deprecated
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public meta section

set_option autoImplicit false

namespace RePPL.Inference.Core.Answer.Producer

open Lean Elab

structure Context where
  source : Expr
  used : NameSet
  rewrite? : Option Term
  body? : Option Expr

def Context.argument? (context : Context) (rule binder : Name) : TermElabM (Option Expr) := do
  let some body := context.body? | return none
  let some use := body.find? (·.isAppOf rule) | return none
  let some argument ← Ch.Registry.Arguments.argumentNamed? rule binder use | return none
  return if argument.hasLooseBVars then none else some argument

structure Suggestions where
  preferred : Array Term := #[]
  fallback : Array Term := #[]

abbrev Suggest := Context → TermElabM Suggestions

initialize suggestions : IO.Ref (Array (Name × Suggest)) ← IO.mkRef #[]

def register (request : Name) (suggest : Suggest) : IO Unit :=
  suggestions.modify (·.push (request, suggest))

def spelling (name : Name) : TermElabM Ident := do
  return mkIdent (← unresolveNameGlobalAvoidingLocals name)

def candidates (request : Name) (context : Context) : TermElabM Suggestions := do
  let mut result : Suggestions := {}
  for (key, suggest) in ← suggestions.get do
    if request == key then
      let hints ← suggest context
      result := ⟨result.preferred ++ hints.preferred, result.fallback ++ hints.fallback⟩
  return result

end RePPL.Inference.Core.Answer.Producer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
