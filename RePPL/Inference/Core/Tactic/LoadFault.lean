module

public import Lean.Elab.Tactic.Basic
public import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.LoadFault

open Lean Elab Tactic

initialize loadFaultId : InternalExceptionId ← registerInternalExceptionId `RePPL.Inference.loadFault

def isLoadFault : Exception → Bool
  | .internal id _ => id == loadFaultId
  | _ => false

def unloadedProviders (value : Expr) : CoreM (Array (Name × Name)) := do
  let env := (← getEnv).setExporting false
  unless env.header.isModule do return #[]
  let mut found : Array (Name × Name) := #[]
  let mut pending := value.getUsedConstants.toList
  let mut visited : NameSet := {}
  while true do
    let constant :: rest := pending | break
    pending := rest
    if visited.contains constant then
      continue
    visited := visited.insert constant
    unless getOriginalConstKind? env constant matches some .defn | some .opaque do
      continue
    match env.getModuleIdxFor? constant with
    | some index =>
      let module := env.header.modules[index]!.module
      if getIRPhases env constant == .runtime && !found.any (·.2 == module) then
        found := found.push (constant, module)
    | none =>
      if let some body := (env.find? constant).bind (·.value?) then
        pending := body.getUsedConstants.toList ++ pending
  return found

def throwLoadFault {α : Type} (what : String) (providers : Array (Name × Name)) : CoreM α := do
  let mut extra : KVMap := ({} : KVMap).setString `what what |>.setNat `count providers.size
  for h : index in [0:providers.size] do
    let (constant, module) := providers[index]
    extra := extra.setName (.num `constant index) constant |>.setName (.num `module index) module
  throw (.internal loadFaultId extra)

def withLoadedCode {m : Type → Type} {α : Type} [Monad m] [MonadExcept Exception m]
    [MonadLiftT CoreM m] (what : String) (value : Expr) (k : m α) : m α := do
  try
    k
  catch error =>
    let providers ← (unloadedProviders value : CoreM _)
    unless providers.isEmpty do
      (throwLoadFault what providers : CoreM _)
    throw error

def decisionRefusalTag : Name := `reppl.decision.refusal

def isDecisionRefusal : Exception → Bool
  | .error _ message => message.hasTag (· == decisionRefusalTag)
  | _ => false

def answerTieTag : Name := `reppl.answer.tie

def isAnswerTie : Exception → Bool
  | .error _ message => message.hasTag (· == answerTieTag)
  | _ => false

def rethrowLoadFault {m : Type → Type} [Monad m] [MonadExcept Exception m] (error : Exception) :
    m Unit := do
  if isLoadFault error || isDecisionRefusal error || isAnswerTie error then throw error

def loadFaultMessage? : Exception → Option MessageData
  | .internal id extra =>
      if id != loadFaultId then none
      else
        let providers := (List.range (extra.getNat `count)).map fun index =>
          (extra.getName (.num `constant index), extra.getName (.num `module index))
        let needed := MessageData.joinSep
          (providers.map fun (constant, module) =>
            m!"`{MessageData.ofConstName constant}` from `{module}`")
          ", "
        let imports :=
          MessageData.joinSep (providers.map fun (_, module) => m!"`meta import {module}`") ", "
        some m!"derive: {extra.getString `what} needs code that is not loaded at compile time: \
      {needed}; add {imports}"
  | _ => none

def reportLoadFault {α : Type} (k : TacticM α) : TacticM α :=
  try k
  catch error =>
    match loadFaultMessage? error with
    | some message => throwError message
    | none => throw error

def keepWhen {m : Type → Type} {σ : Type} [Monad m] [MonadBacktrack σ m] [MonadExcept Exception m]
    (attempt : m Bool) : m Bool := do
  try
    commitWhen attempt
  catch error =>
    rethrowLoadFault error
    pure false

end RePPL.Inference.Core.Tactic.LoadFault

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
