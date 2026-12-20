module

public import Std.Do.Triple.SpecLemmas
public import Lean.Attributes
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Meta.RuntimeOnly.State

initialize runtimeOnlyAttribute : Lean.TagAttribute ←
  Lean.registerTagAttribute `runtime_only
    "A runtime evaluator whose value may not be used by evidence checking."

inductive RuntimeOnlyDependency where
  | runtime (name : Lean.Name)
  | unavailable (name : Lean.Name)
  deriving Inhabited, BEq

structure RuntimeOnlySummary where
  dependencies : Array (Lean.Name × RuntimeOnlyDependency) := #[]
  deriving Inhabited

structure RuntimeOnlyDependencies where
  imported : Array (Array RuntimeOnlySummary) := #[]
  potential : Array Bool := #[]
  regions : Array Lean.CompactedRegion := #[]
  deriving Inhabited

def RuntimeOnlyDependencies.find? (state : RuntimeOnlyDependencies) (environment : Lean.Environment)
    (name : Lean.Name) : Option RuntimeOnlyDependency := do
  let module_ ← environment.getModuleIdxFor? name
  if let some summary := state.imported[module_.toNat]?.bind (·[0]?) then
    let entry ← summary.dependencies.binSearch (name, default)
      (fun left right => Lean.Name.quickLt left.1 right.1)
    return entry.2
  if state.potential[module_.toNat]?.getD true then return .unavailable name
  none

structure RuntimeOnlyImportState where
  regions : Array Lean.CompactedRegion := #[]
  potential : Lean.NameMap Bool := {}
  deriving Inhabited

partial def runtimeOnlyMayDepend (environment : Lean.Environment) (owner name : Lean.Name) :
    StateRefT RuntimeOnlyImportState IO Bool := do
  if name == owner then return true
  if let some result := (← get).potential.find? name then return result
  modify fun state => { state with potential := state.potential.insert name true }
  let some imports ← if let some module_ := environment.getModuleIdx? name then
      if environment.header.modules[module_.toNat]!.hasData then
        pure (some environment.header.moduleData[module_.toNat]!.imports)
      else load
    else load
    | return true
  let mut result := false
  for dependency in imports do
    if ← runtimeOnlyMayDepend environment owner dependency.module then
      result := true
      break
  modify fun state => { state with potential := state.potential.insert name result }
  return result
where
  load : StateRefT RuntimeOnlyImportState IO (Option (Array Lean.Import)) := do
    try
      let (data, region) ← Lean.readModuleData (← Lean.findOLean name)
      modify fun state => { state with regions := state.regions.push region }
      return some data.imports
    catch _ => return none

def runtimeOnlyImported (environment : Lean.Environment)
    (imported : Array (Array RuntimeOnlySummary)) : IO RuntimeOnlyDependencies := do
  let some owner := environment.getModuleIdxFor? ``runtimeOnlyAttribute
    | return { imported, potential := Array.replicate environment.header.modules.size false }
  let (potential, state) ← (environment.header.modules.mapM fun module_ =>
    runtimeOnlyMayDepend environment environment.header.modules[owner.toNat]!.module module_.module).run {}
  return { imported, potential, regions := state.regions }

def runtimeOnlyExports (environment : Lean.Environment) (state : RuntimeOnlyDependencies) :
    Array (Lean.Name × RuntimeOnlyDependency) := Id.run do
  let environment := environment.setExporting false
  let names :=
    environment.checked.get.constants.foldStage2 (fun names name _ => names.push name) #[]
  let mut callers : Lean.NameMap (Array Lean.Name) := {}
  let mut denied : Lean.NameMap RuntimeOnlyDependency := {}
  let mut pending := #[]
  let record (name : Lean.Name) (dependency : RuntimeOnlyDependency) (denied : Lean.NameMap
    RuntimeOnlyDependency) (pending : Array Lean.Name) := match denied.find? name, dependency with
      | some (.runtime _), _ | some (.unavailable _), .unavailable _ => (denied, pending)
      | _, _ => (denied.insert name dependency, pending.push name)
  for name in names do
    if runtimeOnlyAttribute.hasTag environment name then
      (denied, pending) := record name (.runtime name) denied pending
    if let some declaration := environment.find? name then
      let dependencies := declaration.type.getUsedConstants ++
        ((declaration.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for dependency in dependencies do
        if (environment.getModuleIdxFor? dependency).isNone then
          callers := callers.insert dependency ((callers.find? dependency).getD #[] |>.push name)
        else if let some entrance := state.find? environment dependency then
          (denied, pending) := record name entrance denied pending

  while let some name := pending.back? do
    pending := pending.pop
    let some entrance := denied.find? name | continue
    for caller in (callers.find? name).getD #[] do
      (denied, pending) := record caller entrance denied pending
  return denied.toArray.qsort (fun left right => Lean.Name.quickLt left.1 right.1)

initialize runtimeOnlyDependenciesExtension :
    Lean.PersistentEnvExtension RuntimeOnlySummary Unit RuntimeOnlyDependencies ←
  Lean.registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun imported => do runtimeOnlyImported (← read).env imported
    addEntryFn := fun state _ => state
    exportEntriesFnEx := fun environment state =>
      let all := runtimeOnlyExports environment state
      let exported := all.filter fun entry => (environment.setExporting true).contains entry.1
      { exported := #[{ dependencies := exported }],
        server := #[{ dependencies := all }], «private» := #[{ dependencies := all }] }
  }

def runtimeOnlyDependency (environment : Lean.Environment) (name : Lean.Name) :
    Option RuntimeOnlyDependency :=
  if runtimeOnlyAttribute.hasTag environment name then some (.runtime name)
  else (runtimeOnlyDependenciesExtension.getState environment).find? environment name

end RePPL.Meta.RuntimeOnly.State

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
