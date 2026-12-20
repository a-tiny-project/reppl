import Lake
open Lake DSL
package reppl where
  testDriver := "RePPLExamples"
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeanArgs := #["-Dweak.reppl.show.write=false"] ++
    match get_config? repplThreads with
    | some threads => #["--threads=" ++ threads]
    | none => #[]
require trust from "proofs/trust"
require probability from "proofs/probability"
/-- Test modules built by separate Lake targets. Omit these prefixes when
generating the imports for `RePPLTests`. -/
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
/-- Translate `aggregates.json` into arguments for `trust-aggregate`. Each
entry names a library and, optionally, a different root module. Set
`exceptions` to `"lake"` to exclude the test modules built by other targets.
-/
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
/-- Generate the imports for each library listed in `aggregates.json`. For
example, `import RePPL` loads `RePPL.Aggregated`, which lists the modules
under `RePPL/`. `Examples` has its own list. `RePPLRun` imports its modules
explicitly so the evaluator stays separate from the proofs. -/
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
/-- Build a library's Lean artifacts after Lake has generated the files it
imports. Lake identifies a library facet by name across the workspace, so we
include the package name in `repplAfterNeeds`. -/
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
