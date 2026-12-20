module

public import Lean.Elab.Tactic.Basic
public import Lean.Util.OccursCheck
public import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.CollectMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.CollectMVars
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Util
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Util
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Derive.Assign

open Lean Meta Elab Tactic

initialize faultTable : IO.Ref (Std.HashMap Nat (Array String)) ← IO.mkRef {}
initialize faultCount : IO.Ref Nat ← IO.mkRef 0

def faultKey : Name := `reppl.derive.faults

partial def scopedVisit (context : LocalContext) (expression : Expr) :
    StateT ExprSet MetaM Bool := do
  if !expression.hasExprMVar && !expression.hasFVar then return true
  if (← get).contains expression then return true
  modify (·.insert expression)
  match expression with
  | .mdata _ body | .proj _ _ body => scopedVisit context body
  | .app function argument =>
      return (← scopedVisit context function) && (← scopedVisit context argument)
  | .lam _ domain body _ | .forallE _ domain body _ =>
      return (← scopedVisit context domain) && (← scopedVisit context body)
  | .letE _ type value body _ =>
      return (← scopedVisit context type) && (← scopedVisit context value) &&
        (← scopedVisit context body)
  | .fvar id => return context.contains id
  | .mvar id =>
      if (← id.getDecl).lctx.isSubPrefixOf context then return true
      match ← getExprMVarAssignment? id with
      | some assigned => scopedVisit context assigned
      | none => return false
  | _ => return true

def scopedIn (context : LocalContext) (expression : Expr) : MetaM Bool :=
  (scopedVisit context expression).run' {}

def refusal? (goal : MVarId) (value : Expr) : MetaM (Option String) := do
  if ← goal.isAssigned then return some "it already has a value"
  if ← goal.isDelayedAssigned then return some "it already has a delayed value"
  let depth := (← goal.getDecl).depth
  let current := (← getMCtx).depth
  if depth != current then
    return some s!"it belongs to metavariable depth {depth}, and the assignment runs at {current}"
  unless ← occursCheck goal value do return some "its value contains it"
  unless ← scopedIn (← goal.getDecl).lctx value do
    return some "its value mentions a local, or a variable whose context has a local, outside its context"
  return none

def recordFault (text : String) : CoreM Unit := do
  let some key := ((← getOptions).get? faultKey : Option Nat) | return
  (faultTable.modify fun table => table.insert key ((table.getD key #[]).push text) : BaseIO Unit)

def faultText (goal : MVarId) (reason : String) (site : Name) : MetaM String := do
  let tag ← goal.getTag
  let type ← try pure (toString (← ppExpr (← instantiateMVars (← goal.getType)))) catch _ => pure "?"
  return s!"`{site}` did not assign `{if tag.isAnonymous then goal.name else tag}` : {type}: {reason}"

def _root_.Lean.MVarId.assignChecked (goal : MVarId) (value : Expr)
    (site : Name := by exact decl_name%) : MetaM Unit := do
  if let some reason ← refusal? goal value then
    let text ← faultText goal reason site
    recordFault text
    throwError "derive: internal fault: {text}"
  goal.assign value

def _root_.Lean.MVarId.tryAssign (goal : MVarId) (value : Expr) : MetaM Bool := do
  if (← refusal? goal value).isSome then return false
  goal.assign value
  return true

def _root_.Lean.MVarId.reassignChecked (goal : MVarId) (value : Expr)
    (site : Name := by exact decl_name%) : MetaM Unit := do
  unless ← occursCheck goal value do
    let text ← faultText goal "its new value contains it" site
    recordFault text
    throwError "derive: internal fault: {text}"
  goal.assign value

def owners (holders : Array Expr) : MetaM (Std.HashSet MVarId) := do
  let mut owned : Std.HashSet MVarId := {}
  let mut work : Array MVarId := #[]
  for holder in holders do
    work := work ++ (← getMVarsNoDelayed holder)
  while !work.isEmpty do
    let held := work.back!
    work := work.pop
    if owned.contains held then continue
    owned := owned.insert held
    work := work ++ (← getMVarsNoDelayed (← held.getType))
  return owned

def unowned (goal : MVarId) (holders : Array Expr) : MetaM (Array MVarId) := do
  let left ← getMVarsNoDelayed (.mvar goal)
  if left.isEmpty then return #[]
  let owned ← owners holders
  return left.filter (!owned.contains ·)

def _root_.Lean.MVarId.accountFor (goal : MVarId) (type : Expr) (below : List MVarId)
    (site : Name := by exact decl_name%) : MetaM Unit := do
  let left ← unowned goal (below.toArray.map .mvar |>.push type)
  for held in left do
    let shown ← try pure (toString (← ppExpr (← instantiateMVars (← held.getType)))) catch _ => pure "?"
    let text ← faultText goal
      s!"its answer leaves `{held.name}` : {shown} open, and neither the goal nor a premise it returns holds it" site
    recordFault text
  if let some held := left[0]? then
    throwError "derive: internal fault: {← faultText goal s!"its answer leaves `{held.name}` open" site}"

def aliasIn (frame : Array MVarId) : MetaM (Option (MVarId × MVarId)) := do
  let mut roots : Std.HashMap MVarId MVarId := {}
  for held in frame do
    let .mvar root ← instantiateMVars (.mvar held) | continue
    if let some earlier := roots[root]? then return some (earlier, held)
    roots := roots.insert root held
  return none

def _root_.Lean.MVarId.keepsFrame (goal : MVarId) (frame : Array MVarId)
    (site : Name := by exact decl_name%) : MetaM Unit := do
  let some (first, second) ← aliasIn frame | return
  let shown (held : MVarId) : MetaM String := do
    let tag ← held.getTag
    if tag.isAnonymous then return toString (← ppExpr (.mvar held)) else return toString tag
  let tag ← goal.getTag
  let type ← try pure (toString (← ppExpr (← instantiateMVars (← goal.getType)))) catch _ => pure "?"
  let text := s!"`{site}` identified `{← shown first}` and `{← shown second}`, which the goal \
    `{if tag.isAnonymous then goal.name else tag}` : {type} left open"
  recordFault text
  throwError "derive: internal fault: {text}"

def takeFaults (key : Nat) : BaseIO (Array String) :=
  faultTable.modifyGet fun table => (table.getD key #[], table.erase key)

def throwFaults {α : Type} (faults : Array String) : TacticM α :=
  throwError m!"derive: internal fault, a defect in the engine and not a miss:\
    {indentD (MessageData.joinSep (faults.toList.map toMessageData) Format.line)}"

def withFaults {α : Type} (x : TacticM α) : TacticM α := do
  if ((← getOptions).get? faultKey : Option Nat).isSome then return ← x
  let key ← (faultCount.modifyGet fun count => (count + 1, count + 1) : BaseIO Nat)
  let result ← try
      withOptions (·.insert faultKey (.ofNat key)) x
    catch error =>
      let faults ← (takeFaults key : BaseIO _)
      unless faults.isEmpty do throwFaults faults
      throw error
  let faults ← (takeFaults key : BaseIO _)
  unless faults.isEmpty do throwFaults faults
  return result

end RePPL.Inference.Derive.Assign

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
