import Lake
open Lake DSL
package reppl where
  testDriver := "RePPLExamples"
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- Lake's pool uses LEAN_NUM_THREADS. Module workers are independent, and
  -- weak arguments keep a scheduling change out of the artifact trace.
  -- A build checks a module's `#show` and writes no file beside the package.
  weakLeanArgs := #["-Dweak.reppl.show.write=false"] ++
    match get_config? repplThreads with
    | some threads => #["--threads=" ++ threads]
    | none => #[]
require trust from "proofs/trust"
require probability from "proofs/probability"
/-- Prefixes under `Tests` owned by another library or executable. -/
def testExceptions (pkg : Package) : Array Lean.Name := Id.run do
  let mut prefixes : Array Lean.Name := #[]
  for decl in pkg.targetDecls do
    if decl.name == `RePPLTests then continue
    if let some config := decl.leanLibConfig? then
      for glob in config.globs do
        let name : Lean.Name := match glob with
          | .one name | .submodules name | .andSubmodules name => name
        prefixes := prefixes.push name
    if let some config := decl.leanExeConfig? then
      prefixes := prefixes.push config.root
  return prefixes.filter fun name => (`Tests : Lean.Name).isPrefixOf name
/-- The arguments of `trust-aggregate` from `aggregates.json`: its source directories,
and each library aggregate with its root, which defaults to the aggregate, and its
exceptions, which `"lake"` takes from the package's other targets. -/
def aggregateArguments (pkg : Package) (declared : Lean.Json) : Except String (Array String) := do
  let tests := ",".intercalate ((testExceptions pkg).map fun (name : Lean.Name) => name.toString).toList
  let mut arguments := #["--write"]
  for directory in ← declared.getObjValAs? (Array String) "sources" do
    arguments := arguments ++ #["--source", directory]
  for library in ← declared.getObjValAs? (Array Lean.Json) "libraries" do
    let module ← library.getObjValAs? String "module"
    let root := (library.getObjValAs? String "root").toOption.getD module
    let named := if root == module then module else s!"{module}={root}"
    let spec ← match library.getObjVal? "exceptions" with
      | .error _ => pure named
      | .ok (.str "lake") => pure s!"{named}:{tests}"
      | .ok _ => throw s!"aggregates.json: {module}'s exceptions are \"lake\" or absent"
    arguments := arguments ++ #["--library", spec]
  return arguments
/-- Runs Trust's `trust-aggregate`, which writes `M.Aggregated` for each aggregate `M`
from the modules on disk: the libraries `aggregates.json` declares, and every package
audit. -/
target umbrella pkg : Unit := do
  let some generator ← findLeanExe? `«trust-aggregate»
    | error "the trust package's `trust-aggregate` is missing"
  let declared ← match Lean.Json.parse (← IO.FS.readFile (pkg.dir / "aggregates.json")) with
    | .ok json => pure json
    | .error message => error s!"aggregates.json: {message}"
  let arguments ← match aggregateArguments pkg declared with
    | .ok arguments => pure arguments
    | .error message => error message
  (← generator.exe.fetch).mapM fun file => do
    proc {cmd := file.toString, cwd := pkg.dir, args := arguments}
/-- A library's Lean artifacts, built once its `needs` have run, so its written root is on disk.
Lake keys a library facet by name across the workspace, so its name carries the package. -/
library_facet repplAfterNeeds lib : Unit := do
  discard (← lib.extraDep.fetch).await
  lib.leanArts.fetch
@[default_target]
lean_lib RePPL where
  roots := #[`RePPL]
  needs := #[umbrella]
  defaultFacets := #[LeanLib.facetKind ++ `repplAfterNeeds]
@[default_target]
lean_lib RePPLExamples where
  roots := #[`Examples]
  needs := #[umbrella]
  defaultFacets := #[LeanLib.facetKind ++ `repplAfterNeeds]
@[default_target]
lean_lib RePPLRun
