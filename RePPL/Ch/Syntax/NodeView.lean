module

public import Lean.Meta.Basic
import RePPL.Ch.Syntax.Core
meta import RePPL.Ch.Syntax.Core
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Syntax.NodeView

open Lean Meta

structure Child where
  position : Nat
  binders : Option Nat
  deriving Inhabited

partial def binderDepth? (outer context : Expr) : Option Nat :=
  if context == outer then some 0
  else if context.isAppOfArity ``List.cons 3 then
    (binderDepth? outer context.appArg!).map (· + 1)
  else none

partial def isClosedContext (context : Expr) : Bool :=
  if context.isAppOfArity ``List.nil 1 then true
  else if context.isAppOfArity ``List.cons 3 then isClosedContext context.appArg!
  else false

def fields (constructor : Name) : MetaM (Array Child) := do
  let info ← getConstInfoCtor constructor
  let found ← forallTelescopeReducing info.type fun arguments result => do
    let some outer := result.getAppArgs[0]? | return #[]
    let mut found := #[]
    for position in [0:arguments.size] do
      let type ← whnfR (← inferType arguments[position]!)
      if type.isAppOfArity ``Ch.Syntax.Core.Phrase 2 then
        let childContext := type.appFn!.appArg!
        if let some binders := binderDepth? outer childContext then
          found := found.push { position, binders := some binders }
        else if isClosedContext childContext then
          found := found.push { position, binders := none }
        else
          throwError "a phrase constructor's child context is neither an extension nor closed"
    return found
  return found

def view (phrase : Expr) : MetaM (Except Expr (Name × Array Expr)) := do
  let phrase := phrase.consumeMData
  let .const name _ := phrase.getAppFn | return .error phrase
  let some (.ctorInfo info) := (← getEnv).find? name | return .error phrase
  unless info.induct == ``Ch.Syntax.Core.Phrase do return .error phrase
  return .ok (name, phrase.getAppArgs)

def context? (phrase : Expr) : MetaM (Option Expr) := do
  let .ok (_, arguments) ← view phrase | return none
  return arguments[0]?

end RePPL.Ch.Syntax.NodeView

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
