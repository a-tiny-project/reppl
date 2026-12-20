module

public import RePPL.Ch.Syntax.Binding.Substitution
public import Lean.Meta.Tactic.Apply
public import Lean.Meta.Tactic.Cases
public import Lean.Meta.Tactic.Refl
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.ProgramEquality

open Lean Meta
open RePPL.Ch.Syntax

partial def closeVariables (goal : MVarId) (boundVar : FVarId) (depth : Nat) : MetaM Unit := goal.withContext do
  try goal.refl; return catch _ => pure ()
  if depth == 0 then throwError "not an identity"
  for alternative in ← goal.cases boundVar do
    alternative.mvarId.withContext do
      try alternative.mvarId.refl catch _ =>
        let some field ← alternative.fields.findM? fun field => do
          return (← whnf (← inferType field)).isAppOf ``Core.Var
          | throwError "not an identity"
        closeVariables alternative.mvarId field.fvarId! (depth - 1)

partial def contextDepth (context : Expr) : MetaM Nat := do
  match (← whnf context).getAppFnArgs with
  | (``List.nil, _) => return 1
  | (``List.cons, #[_, _, rest]) => return 1 + (← contextDepth rest)
  | _ => return 1

def mappingIdentity (context mapping identity : Expr) : MetaM Expr := do
  let goal ← mkFreshExprMVar (← mkEq mapping identity)
  try
    goal.mvarId!.refl
    return ← instantiateMVars goal
  catch _ => pure ()
  let mut current := goal.mvarId!
  let mut boundVar := default
  for _ in [0:2] do
    let goals ← current.apply (← mkConstWithFreshMVarLevels ``funext)
    let (introduced, next) ← goals[0]!.intro1
    boundVar := introduced
    current := next
  closeVariables current boundVar (← contextDepth context)
  instantiateMVars goal

def identityStep? (expression : Expr) : MetaM (Option (Expr × Expr)) := do
  let expression := expression.consumeMData
  let (fn, args) := expression.getAppFnArgs
  if args.size != 5 then return none
  let (identityName, theoremName) ←
    if fn == ``Core.Phrase.subst then pure (``Binding.Substitution.id, ``Core.Phrase.subst_id)
    else if fn == ``Core.Phrase.rename then pure (``Binding.Renaming.id, ``Core.Phrase.rename_id)
    else return none
  let source := args[0]!
  let target := args[3]!
  unless ← isDefEq source target do return none
  let state ← saveState
  try
    let identity ← mkAppOptM identityName #[some source]
    let same ← mappingIdentity source args[4]! identity
    let congr ← mkCongrArg (mkAppN expression.getAppFn (args.extract 0 4)) same
    let removed ← mkAppM theoremName #[args[2]!]
    return some (args[2]!, ← mkEqTrans congr removed)
  catch _ =>
    state.restore
    return none

partial def equal (left right : Expr) : MetaM (Expr × Bool) := withIncRecDepth do
  let left := left.consumeMData
  let right := right.consumeMData
  if left == right then return (← mkEqRefl left, false)
  if let some (reduced, same) ← identityStep? left then
    let (rest, _) ← equal reduced right
    return (← mkEqTrans same rest, true)
  if let some (reduced, same) ← identityStep? right then
    let (rest, _) ← equal left reduced
    return (← mkEqTrans rest (← mkEqSymm same), true)
  if left.getAppFn == right.getAppFn && left.getAppNumArgs == right.getAppNumArgs then
    let mut proof ← mkEqRefl left.getAppFn
    let mut changed := false
    for a in left.getAppArgs, b in right.getAppArgs do
      let (argument, used) ← equal a b
      proof ← mkCongr proof argument
      changed := changed || used
    return (proof, changed)
  let left' ← unfoldDefinition? left
  let right' ← unfoldDefinition? right
  if let some next := left' then
    if next.consumeMData.getAppFn == right.getAppFn then return ← equal next right
  if let some next := right' then
    if next.consumeMData.getAppFn == left.getAppFn then return ← equal left next
  if left'.isSome || right'.isSome then
    return ← equal (left'.getD left) (right'.getD right)
  unless ← isDefEq left right do throwError "different terms"
  return (← mkEqRefl left, false)

def prove (left right : Expr) : MetaM Expr := do
  let left ← instantiateMVars left
  let right ← instantiateMVars right
  if left == right then return ← mkEqRefl left
  let saved ← saveState
  try
    let (proof, changed) ← equal left right
    if changed && (← isDefEq (← inferType proof) (← mkEq left right)) then
      return proof
  catch _ => pure ()
  saved.restore
  mkEqRefl left

end RePPL.Inference.Core.Tactic.ProgramEquality

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
