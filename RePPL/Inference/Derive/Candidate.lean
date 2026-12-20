module

public import RePPL.Inference.Derive.Cut
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Derive.Candidate

open Lean Elab Tactic Meta

inductive Strategy where
  | exploit
  | composition
  | bridge
  | template
  deriving BEq, Inhabited

inductive Outcome (α : Type) where
  | inapplicable
  | parameters (names : Array Name)
  | applied (value : α)

structure Descriptor where
  declaration : Name
  strategy : Strategy
  rank : Nat
  source : Expr
  site : Expr
  view : Expr
  correspondence : Option Expr := none
  predicate : Option Name := none
  predicateArguments : Array Expr := #[]
  eligible : MetaM Bool := pure true
  apply : MVarId → Option Core.Decompose.Select.GoalView → TacticM (Option Cut.TemplateApplication)

abbrev Provider := Expr → MetaM (Array Descriptor)

initialize providerExtension : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[]
  }

initialize
  registerBuiltinAttribute {
    name := `candidate_provider
    descr := "register a law candidate provider"
    applicationTime := .afterCompilation
    add := fun declaration _ kind => do
      let type := (← getConstInfo declaration).type
      unless ← (Meta.isDefEq type (mkConst ``Provider)).run' do
        throwError "`{declaration}` is not a candidate provider"
      providerExtension.add declaration kind
      Ch.Registry.Provenance.record `candidate_provider declaration kind
    erase := fun declaration => do
      modifyEnv fun environment => providerExtension.modifyState environment
        (·.filter (· != declaration))
  }

def selectionProviders (environment : Environment) (_ : Name) : Array (Name × Nat) :=
  (providerExtension.getState environment).map (·, 0)

initialize Ch.Registry.Reads.registerReader `candidate.providers selectionProviders

initialize providers : IO.Ref (Array (Name × Provider)) ← IO.mkRef #[]

def registerProvider (name : Name) (provider : Provider) : IO Unit :=
  providers.modify fun registered => (registered.filter (·.1 != name)).push (name, provider)

def allAt (site : Expr) : MetaM (Array Descriptor) := do
  let environment ← getEnv
  Ch.Registry.Reads.record `candidate.providers .anonymous fun _ => selectionProviders environment .anonymous
  let registered ← providers.get
  let mut seen : NameSet := {}
  let mut found := #[]
  for name in providerExtension.getState environment do
    if seen.contains name then continue
    seen := seen.insert name
    let some (_, provider) := registered.find? (·.1 == name)
      | throwError "the candidate provider `{name}` is not installed here"
    found := found ++ (← provider site)
  return found

def candidatesAt (strategy : Strategy) (site : Expr) : MetaM (Array Descriptor) :=
  return (← allAt site).filter (·.strategy == strategy)

def Descriptor.check (candidate : Descriptor) : MetaM Bool :=
  withoutModifyingState do
    match candidate.predicate with
    | some predicate =>
        Core.Decompose.Select.holdsAt predicate candidate.source candidate.predicateArguments
    | none => candidate.eligible

structure EligibilityCache where
  answers : Std.HashMap (Name × Array Expr × Expr) Bool := {}
  checks : Nat := 0

def Descriptor.eligibilityKey (candidate : Descriptor) : Option (Name × Array Expr × Expr) :=
  if candidate.source.hasExprMVar || candidate.source.hasLevelMVar then none
  else candidate.predicate.map (·, candidate.predicateArguments, candidate.source)

def Descriptor.cached (candidate : Descriptor) (cache : IO.Ref EligibilityCache) :
    IO (Option Bool) := do
  let state ← cache.get
  return candidate.eligibilityKey.bind fun key => state.answers[key]?

def Descriptor.remember (candidate : Descriptor) (cache : IO.Ref EligibilityCache)
    (answer : Bool) : IO Unit := do
  if let some key := candidate.eligibilityKey then
    cache.modify fun state => { state with answers := state.answers.insert key answer }

def Descriptor.checkWith (candidate : Descriptor) (cache : IO.Ref EligibilityCache) : MetaM Bool := do
  if let some answer ← candidate.cached cache then return answer
  cache.modify fun state => { state with checks := state.checks + 1 }
  let answer ← candidate.check
  candidate.remember cache answer
  return answer

def templateApplication (declaration : Name) (goal : MVarId)
    (selected : Option Core.Decompose.Select.GoalView := none) :
    TacticM (Option Cut.TemplateApplication) := do
  let saved ← saveState
  try
    let head ← mkConstWithFreshMVarLevels declaration
    some <$> Cut.applyTemplate goal head (← Cut.templateName head) #[] #[] selected
  catch error =>
    saved.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    if error.toMessageData.hasTag (· == Cut.candidateBudgetTag) then throw error
    if error.isRuntime then throw error
    return none

def bridgesAt (strategy : Strategy) (site : Expr) (declarations : Array Name) :
    MetaM (Array Descriptor) := do
  let some (request, source) ← Core.Decompose.Descriptor.answerParts? site | return #[]
  let some key := (← Core.Decompose.Descriptor.describe request).key? | return #[]
  let environment ← getEnv
  let registered := Core.Decompose.Registry.bridgesTo environment key
  Ch.Registry.Reads.record `decompose.bridges .anonymous fun _ =>
    Core.Decompose.Select.selectionBridges environment .anonymous
  let source ← instantiateMVars source
  return declarations.filterMap fun declaration =>
    let found := registered.filter (·.declaration == declaration)
    let selected := found.foldl (init := none) fun best bridge =>
      if best.any (·.rank ≥ bridge.rank) then best else some bridge
    selected.map fun bridge =>
      { declaration, strategy, rank := bridge.rank, source, site, view := site,
        apply := fun goal selected => templateApplication declaration goal selected }

end RePPL.Inference.Derive.Candidate

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
