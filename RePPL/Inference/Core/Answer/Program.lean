module

public import RePPL.Inference.Core.Answer
public import RePPL.Ch.Syntax.Core
public meta import Lean.Meta.AppBuilder

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Answer

open Lean Meta

meta def singleProgram? (exhibit : Expr) : MetaM (Option Expr) := withDefault do
  let type ← whnf (← inferType exhibit)
  if type.isAppOfArity ``Ch.Syntax.Core.Phrase 2 then return some exhibit
  let some name := type.getAppFn.constName? | return none
  let some info := getStructureInfo? (← getEnv) name | return none
  let mut program := none
  for field in info.fieldNames do
    let value ← mkProjection exhibit field
    let ty ← inferType value
    if ← isProp ty then continue
    if program.isSome || !(← whnf ty).isAppOfArity ``Ch.Syntax.Core.Phrase 2 then return none
    program := some value
  return program

meta def program? (answer : Expr) : MetaM (Option Expr) := withDefault do
  singleProgram? (← mkAppM ``RePPL.Inference.Core.Answer.exhibit #[answer])

end RePPL.Inference.Core.Answer
