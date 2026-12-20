module
import Lean.Meta.Basic

public import RePPL.Ch.Syntax.Binding.Materialize
public import RePPL.Meta.Invocation
public meta import RePPL.Ch.Syntax.Binding.Materialize
public meta import RePPL.Meta.Invocation
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Tactic.Simp.SimpCongrTheorems
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Simp.SimpCongrTheorems
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Materialize.Cache

open Lean Meta

structure Key where
  phrase : ExprStructEq
  namespaces : Array Name
  declarations : Array Name
  applied : Bool
  reduction : UInt64
  deriving BEq, Hashable

structure Dependency where
  name : Name
  information : ConstantInfo
  reducibility : ReducibilityStatus
  moduleIndex : ModuleIdx
  moduleName : Name

structure Entry where
  ready : Expr
  proof : Expr
  environment : Environment
  dependencies : Array Dependency

abbrev Ready := Lean.PersistentHashMap Key (List (Array Name))

def Key.coveredBy (key : Key) (ready : Ready) : Bool :=
  match ready.find? { key with namespaces := #[] } with
  | none => false
  | some choices => choices.any fun extra => key.namespaces.all extra.contains

def Key.record (key : Key) (ready : Ready) : Ready :=
  let index := { key with namespaces := #[] }
  let choices := (ready.find? index).getD []
  if choices.any (fun extra => key.namespaces.all extra.contains) then ready
  else ready.insert index (key.namespaces :: choices)

structure ResultState where
  entries : Lean.PersistentHashMap Key Entry := {}
  clean : Ready := {}
  cleanEnv? : Option Environment := none

initialize results : RePPL.Meta.Invocation.Cache (IO.Ref ResultState) ←
  RePPL.Meta.Invocation.Cache.new

def closed (expression : Expr) : Bool :=
  !expression.hasMVar && !expression.hasFVar && !expression.hasLooseBVars &&
    !expression.hasLevelParam

/-- Whether two constants are the same declaration: the same kind, name, universe
parameters, type and value. -/
def sameInformation (left right : ConstantInfo) : Bool :=
  let kind : ConstantInfo → Nat
    | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
    | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7
  kind left == kind right && left.name == right.name && left.levelParams == right.levelParams &&
    left.type == right.type && left.value? (allowOpaque := true) == right.value? (allowOpaque := true)

/-- Whether two reducibility tables give every name the same status. -/
def sameStatuses (left right : Std.TreeMap Name ReducibilityStatus Name.quickCmp) : Bool :=
  left.size == right.size && left.all fun name status => right.get? name == some status

/-- Whether two scoped reducibility tables give every name the same status. -/
def sameScopedStatuses (left right : SMap Name ReducibilityStatus) : Bool :=
  let count (table : SMap Name ReducibilityStatus) := table.fold (fun count _ _ => count + 1) 0
  count left == count right &&
    left.fold (fun same name status => same && right.find? name == some status) true

/-- Whether two environments assign every constant the same reducibility. -/
def sameReductionPolicy (left right : Environment) : Bool :=
  (SubstRule.rules.getState left).toList == (SubstRule.rules.getState right).toList &&
    sameStatuses (reducibilityCoreExt.getState left) (reducibilityCoreExt.getState right) &&
    sameScopedStatuses (reducibilityExtraExt.getState left) (reducibilityExtraExt.getState right)

/-- Whether `entry`, made in its environment, holds in `environment`: the same
reducibility everywhere, and each constant it read is the same declaration from
the same module. -/
def Entry.valid (entry : Entry) (environment : Environment) : Bool := Id.run do
  unless sameReductionPolicy entry.environment environment do return false
  for dependency in entry.dependencies do
    let some information := environment.find? dependency.name | return false
    unless sameInformation dependency.information information do return false
    let some index := environment.getModuleIdxFor? dependency.name | return false
    unless index == dependency.moduleIndex do return false
    unless environment.header.moduleNames[index]? == some dependency.moduleName do return false
    unless getReducibilityStatusCore environment dependency.name == dependency.reducibility do
      return false
  return true

def dependencies (environment : Environment) (raw ready proof : Expr) :
    Option (Array Dependency) := Id.run do
  let mut names : Std.HashSet Name := {}
  for expression in #[raw, ready, proof] do
    for name in expression.getUsedConstants do
      names := names.insert name
  let mut dependencies := #[]
  for name in names.toArray do
    let some moduleIndex := environment.getModuleIdxFor? name | return none
    let some moduleName := environment.header.moduleNames[moduleIndex]? | return none
    let some information := environment.find? name | return none
    dependencies := dependencies.push
      { name, information, reducibility := getReducibilityStatusCore environment name,
        moduleIndex, moduleName }
  return some dependencies

def certified (raw : Expr) (config : Materialize.Config := {}) : MetaM (Expr × Expr) := do
  if (← RePPL.Meta.Invocation.currentId?).isNone then
    return ← Materialize.certified raw config
  unless closed raw do
    return ← Materialize.certified raw config
  let context : Lean.Meta.Context ← read
  if context.customCanUnfoldPredicate?.isSome then
    return ← Materialize.certified raw config
  let key : Key := {
    phrase := ⟨raw⟩
    namespaces := config.unfoldNamespaces
    declarations := config.unfoldDecls
    applied := config.applied
    reduction := (← getConfigWithKey).key }
  let state ← results.current (IO.mkRef {})
  let environment ← getEnv
  let currentState ← state.get
  let (cleanSet, resetClean) :=
    match currentState.cleanEnv? with
    | some prevEnv =>
        if sameReductionPolicy prevEnv environment then (currentState.clean, false)
        else ({}, true)
    | none => (currentState.clean, true)
  if resetClean then
    state.modify fun s => { s with clean := cleanSet, cleanEnv? := some environment }
  if let some entry := (← state.get).entries.find? key then
    if entry.valid environment then
      let entry := { entry with environment }
      state.modify fun state => { state with entries := state.entries.insert key entry }
      return (entry.ready, entry.proof)
  let knownReady (e : Expr) : Bool :=
    closed e && Key.coveredBy { key with phrase := ⟨e⟩ } cleanSet
  let (ready, proof) ← Materialize.certified raw config knownReady
  let ready ← instantiateMVars ready
  let proof ← instantiateMVars proof
  if closed ready && closed proof then
    let deps := dependencies environment raw ready proof
    state.modify fun state =>
      let entries := match deps with
        | some dependencies => state.entries.insert key { ready, proof, environment, dependencies }
        | none => state.entries
      { entries
        clean := Key.record { key with phrase := ⟨ready⟩ } state.clean
        cleanEnv? := some environment }
  return (ready, proof)

end RePPL.Ch.Syntax.Binding.Materialize.Cache

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
