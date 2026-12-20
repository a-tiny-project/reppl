module

public import Lean.Elab.Import

open Lean System

namespace Trust.Aggregate

/-! # Aggregates

An aggregate is a module whose job is to load every module under some roots: a
package audit (`#audit_package [roots]`), which the trust audit requires to load
every source module of its roots, or a library's aggregate, named on the command
line as `MODULE=ROOT` (or `ROOT` when the library's root is its aggregate), which
loads the library's modules under `ROOT`. `trust-aggregate` writes the imports an
aggregate takes from under its roots, from the modules on disk, in one of two
places.

An aggregate `M` that imports `M.Aggregated` is *split*: a person writes `M`, and
`trust-aggregate` writes the whole of `M.Aggregated`, its imports from under the
roots and nothing else. What a person wrote and what the tool wrote never share
a file, so `M.Aggregated` is an output, kept out of version control, which a
build writes before it builds `M`. Any other aggregate is written *in place*:
`trust-aggregate` writes the imports it takes from under its roots into its own
header, and the rest of its header, and of its file, stay as written; such a file
is kept in version control, and the check names it when it is stale.

The imports it writes are the *leaves* under the roots: the modules there that
no other module there carries to the aggregate. They are the fewest imports that
reach every module, and they are a fact of the imports, so no list is kept by
hand. They take the aggregate's shape: for a split aggregate, the way `M`
imports `M.Aggregated`, which is in the module system exactly when `M` is; in
place, the way the aggregate imports the modules under its roots now. An import
carries its module to an aggregate outside the module system always, since such a
file loads everything its imports load. In a module it carries only when it is
exported and in the aggregate's phase, and never under `import all`, which opens
one module's private level and passes through to nothing; such an aggregate
imports every module, and cannot be split, since `M` would not see through
`M.Aggregated`. An audit that must open every module's private level and be
split is written outside the module system, which loads everything.

The modules considered, the aggregate's *reach*, are those under the roots except

* the aggregate, or for a split one `M.Aggregated`, and every module that imports
  it, which would close a cycle;
* for a library's aggregate, a program, a module that defines `main`, and every
  module that imports one: two programs cannot share an environment, so a
  library builds each program alone, as its own root. An audit takes programs
  too, since it loads every module, and Lean refuses two that collide;
* for a library's aggregate, an `Axioms` module and the `Aggregated` module a
  split one imports: by the trust convention a package's audits and claim
  registries are its `Axioms` modules, which audit the library and are not part
  of it, so loading the library does not load them;
* a module outside the module system, when the aggregate is in it, since such
  a module cannot import it;
* a module under a prefix another library of the package owns, given as an
  exception on the command line.

The modules another aggregate's `M'.Aggregated` writes are modules like any
other, with the imports it would write. An audit under `#guard_msgs` expects its
own failure: it is a test of the audit, and it is not an aggregate. -/

/-- One module on disk, or one `trust-aggregate` writes: its file, whether it is
in the module system, and its header's imports. -/
structure Source where
  file : FilePath
  isModule : Bool
  imports : Array Import
  headerEnd : String.Pos.Raw
  text : String
  isProgram : Bool
  deriving Inhabited

def readText (file : FilePath) (text : String) : IO Source := do
  let context := Parser.mkInputContext text file.toString
  let (header, _, messages) ← Parser.parseHeader context
  if messages.hasErrors then
    throw <| IO.userError s!"trust aggregate: cannot read the header of {file}"
  let header : Elab.HeaderSyntax := header
  return {
    file, text
    isModule := header.isModule
    imports := header.imports (includeInit := false)
    headerEnd := header.raw.getTailPos?.getD 0
    isProgram := (text.splitOn "\n").any fun line =>
      ["def main", "public def main", "unsafe def main", "public unsafe def main"].any fun start =>
        line.startsWith (start ++ " ") || line == start }

def readSource (file : FilePath) : IO Source := do
  readText file (← IO.FS.readFile file)

/-- Every module under the capitalized top-level entries of `directory`, skipping
hidden files and directories. -/
def modulesIn (directory : FilePath) : IO (Array (Name × FilePath)) := do
  let found ← IO.mkRef (#[] : Array (Name × FilePath))
  for entry in ← directory.readDir do
    let name := entry.fileName
    unless name.front.isUpper do continue
    if ← entry.path.isDir then
      forEachModuleInDir entry.path fun suffix => do
        unless suffix.components.any (fun part => part.getString!.startsWith ".") do
          let module := name.toName ++ suffix
          found.modify (·.push (module, modToFilePath directory module "lean"))
    else if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        found.modify (·.push (stem.toName, entry.path))
  found.get

/-- The roots of each `#audit_package` in `text` that is not under `#guard_msgs`. -/
def auditRoots (text : String) : Array Name := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut roots := #[]
  let mut previous := ""
  for index in [0:lines.size] do
    let line := lines[index]!
    if let some rest := line.dropPrefix? "#audit_package [" then
      unless previous.endsWith " in" do
        let mut listed := rest.toString
        let mut next := index + 1
        while !listed.contains ']' && next < lines.size do
          listed := listed ++ "," ++ lines[next]!
          next := next + 1
        for name in ((listed.splitOn "]").headD "").splitOn "," do
          let name := name.trimAscii.toString
          unless name.isEmpty do roots := roots.push name.toName
    unless line.trimAscii.isEmpty do previous := line.trimAscii.toString
  return roots

/-- An aggregate: its module, its roots, and the prefixes it leaves to other
libraries. -/
structure Aggregate where
  module : Name
  roots : Array Name
  exceptions : Array Name := #[]
  isAudit : Bool := false

/-- The module `trust-aggregate` writes for a split aggregate. -/
def Aggregate.written (aggregate : Aggregate) : Name :=
  aggregate.module ++ `Aggregated

/-- Where that module's file is: beside the aggregate's own file, as Lean finds it. -/
def writtenFile (self : Source) : FilePath :=
  self.file.withExtension "" / "Aggregated.lean"

/-- Whether the aggregate is split: whether it imports the module written for it. -/
def isSplit (aggregate : Aggregate) (self : Source) : Bool :=
  self.imports.any (·.module == aggregate.written)

/-- The module whose file `trust-aggregate` writes for the aggregate. -/
def Aggregate.target (aggregate : Aggregate) (self : Source) : Name :=
  if isSplit aggregate self then aggregate.written else aggregate.module

def under (prefixes : Array Name) (module : Name) : Bool :=
  prefixes.any (·.isPrefixOf module)

/-- The modules whose imports reach one of `targets`, the targets included. -/
partial def importers (sources : NameMap Source) (targets : List Name) : NameSet := Id.run do
  let mut reverse : NameMap (Array Name) := {}
  for (module, source) in sources do
    for dependency in source.imports do
      reverse := reverse.insert dependency.module
        ((reverse.getD dependency.module #[]).push module)
  let mut seen : NameSet := {}
  let mut pending := targets
  while true do
    match pending with
    | [] => break
    | module :: rest =>
      pending := rest
      if seen.contains module then continue
      seen := seen.insert module
      pending := (reverse.getD module #[]).toList ++ pending
  return seen

/-- How an aggregate imports the modules under its roots: split, as it imports
the module written for it; in place, as its imports from under its roots are
now, which must all be alike, or publicly when it has none. -/
def shape (aggregate : Aggregate) (self : Source) : Except String Import := do
  if let some found := self.imports.find? (·.module == aggregate.written) then
    if found.importAll then
      throw s!"{aggregate.module} imports {aggregate.written} with `import all`, which passes nothing on; an audit that opens every module is written outside the module system"
    return found
  let inside := self.imports.filter fun dependency => under aggregate.roots dependency.module
  match inside[0]? with
  | none => pure { module := .anonymous }
  | some first =>
    if inside.all fun dependency =>
        dependency.isExported == first.isExported && dependency.isMeta == first.isMeta &&
          dependency.importAll == first.importAll then
      pure first
    else throw s!"{aggregate.module} imports modules under its roots in more than one way"

/-- Whether `dependency`, imported by some module, reaches an aggregate whose
imports have `shape`. -/
def carries (self : Source) (shape : Import) (dependency : Import) : Bool :=
  !self.isModule ||
    (!shape.importAll && dependency.isExported && dependency.isMeta == shape.isMeta)

/-- Whether a module is an `Axioms` module, where a package keeps its audits and claims,
or the `Aggregated` module a split one imports, which is part of it. -/
def isAxioms : Name → Bool
  | .str _ "Axioms" => true
  | .str (.str _ "Axioms") "Aggregated" => true
  | _ => false

/-- The aggregate's reach: the modules under its roots that it loads, in name order. -/
def reach (sources : NameMap Source) (aggregate : Aggregate) (self : Source) : Array Name :=
  let programs := sources.toList.filterMap fun (module, source) =>
    if source.isProgram then some module else none
  let excluded := importers sources
    (aggregate.target self :: if aggregate.isAudit then [] else programs)
  (sources.toArray.filter fun (module, source) =>
    under aggregate.roots module && !under aggregate.exceptions module &&
      !excluded.contains module && (aggregate.isAudit || !isAxioms module) &&
      (source.isModule || !self.isModule)).map (·.1)
    |>.qsort fun left right => left.toString < right.toString

/-- The leaves of the aggregate's reach, in name order. -/
def leaves (sources : NameMap Source) (self : Source) (shape : Import) (reached : Array Name) :
    Array Name :=
  let carried : NameSet := reached.foldl (init := {}) fun set module =>
    (sources.find? module).elim set fun source =>
      source.imports.foldl (init := set) fun set dependency =>
        if carries self shape dependency then set.insert dependency.module else set
  reached.filter fun module => !carried.contains module

def render (isModule : Bool) (dependency : Import) : String :=
  let visibility := if isModule && dependency.isExported then "public " else ""
  let phase := if dependency.isMeta then "meta " else ""
  let all := if dependency.importAll then "all " else ""
  s!"{visibility}{phase}import {all}{dependency.module}"

/-- The text of the file `trust-aggregate` writes for the aggregate: split, the
leaves alone, imported the way the aggregate imports the module written for it;
in place, the aggregate's file with its imports from outside its roots as
written, then the leaves, imported with its shape, then the rest as written. -/
def text (aggregate : Aggregate) (self : Source) (shape : Import) (leaves : Array Name) : String :=
  let opening := if self.isModule then "module\n\n" else ""
  let generated := leaves.map fun module => render self.isModule { shape with module }
  if isSplit aggregate self then
    opening ++ "".intercalate (generated.toList.map (· ++ "\n"))
  else
    let outside := self.imports.filter fun dependency => !under aggregate.roots dependency.module
    let header := opening ++ "\n".intercalate ((outside.map (render self.isModule)) ++ generated).toList
    let rest := String.Pos.Raw.extract self.text self.headerEnd self.text.rawEndPos
    header ++ (if rest.startsWith "\n" || rest.isEmpty then rest else "\n\n" ++ rest)

structure Options where
  write : Bool := false
  reach : Option Name := none
  sources : Array FilePath := #[]
  libraries : Array Aggregate := #[]

def parseOptions : List String → Options → Except String Options
  | [], options => .ok options
  | "--write" :: rest, options => parseOptions rest { options with write := true }
  | "--reach" :: module :: rest, options =>
      parseOptions rest { options with reach := some module.toName }
  | "--source" :: directory :: rest, options =>
      parseOptions rest { options with sources := options.sources.push directory }
  | "--library" :: spec :: rest, options =>
      let (named, exceptions) := match spec.splitOn ":" with
        | [named] => (named, [])
        | named :: listed :: _ => (named, (listed.splitOn ",").filter fun (name : String) => !name.isEmpty)
        | [] => (spec, [])
      let (module, root) := match named.splitOn "=" with
        | module :: root :: _ => (module, root)
        | _ => (named, named)
      let library : Aggregate :=
        { module := module.toName, roots := #[root.toName],
          exceptions := exceptions.toArray.map String.toName }
      parseOptions rest { options with libraries := options.libraries.push library }
  | argument :: _, _ => .error s!"unknown argument {argument}"

def usage : String :=
  "usage: trust-aggregate [--write | --reach MODULE] [--source DIRECTORY]... [--library [MODULE=]ROOT[:EXCEPTION,...]]..."

public def main (arguments : List String) : IO UInt32 := do
  let options ← match parseOptions arguments {} with
    | .ok options => pure options
    | .error message => IO.eprintln s!"{message}\n{usage}"; return 2
  let directories : Array FilePath := if options.sources.isEmpty then #["."] else options.sources
  let mut sources : NameMap Source := {}
  for directory in directories do
    for (module, file) in ← modulesIn directory do
      sources := sources.insert module (← readSource file)
  let mut aggregates := options.libraries
  for (module, source) in sources do
    let roots := auditRoots source.text
    unless roots.isEmpty do aggregates := aggregates.push { module, roots, isAudit := true }
  let mut shapes : NameMap Import := {}
  let mut original : NameMap String := {}
  for aggregate in aggregates do
    let some self := sources.find? aggregate.module
      | IO.eprintln s!"trust aggregate: {aggregate.module} is not a module on disk"; return 2
    match shape aggregate self with
    | .ok found => shapes := shapes.insert aggregate.module found
    | .error message => IO.eprintln s!"trust aggregate: {message}"; return 2
    if isSplit aggregate self then
      let file := writtenFile self
      if ← file.pathExists then
        original := original.insert aggregate.written (← IO.FS.readFile file)
      sources := sources.insert aggregate.written
        (← readText file (original.find? aggregate.written |>.getD (if self.isModule then "module\n" else "")))
    else
      original := original.insert aggregate.module self.text
  let mut changed := true
  let mut rounds := 0
  while changed do
    changed := false
    rounds := rounds + 1
    if rounds > 2 * aggregates.size + 2 then
      IO.eprintln "trust aggregate: the aggregates do not settle"; return 2
    for aggregate in aggregates do
      let self := (sources.find? aggregate.module).get!
      let shape := (shapes.find? aggregate.module).get!
      let target := aggregate.target self
      let file := if isSplit aggregate self then writtenFile self else self.file
      let written := text aggregate self shape (leaves sources self shape (reach sources aggregate self))
      if (sources.find? target).map (·.text) == some written then continue
      sources := sources.insert target (← readText file written)
      changed := true
  if let some module := options.reach then
    let some aggregate := aggregates.find? (·.module == module)
      | IO.eprintln s!"trust aggregate: {module} is not an aggregate"; return 2
    for name in reach sources aggregate (sources.find? module).get! do
      IO.println name
    return 0
  let mut stale := 0
  for aggregate in aggregates do
    let target := aggregate.target (sources.find? aggregate.module).get!
    let after := (sources.find? target).get!
    if original.find? target == some after.text then continue
    let inside (source : Source) : Array Name :=
      (source.imports.filter fun dependency => under aggregate.roots dependency.module).map (·.module)
    let before ← match original.find? target with
      | some text => pure (inside (← readText after.file text))
      | none => pure #[]
    let count := (inside after).size
    if options.write then
      if let some parent := after.file.parent then IO.FS.createDirAll parent
      IO.FS.writeFile after.file after.text
      IO.println s!"trust aggregate: wrote {target}, importing {count} modules under the roots of {aggregate.module}"
    else
      stale := stale + 1
      let adds := (inside after).filter fun module => !before.contains module
      let drops := before.filter fun module => !(inside after).contains module
      IO.println s!"trust aggregate: {target} is stale: import {adds.toList}, drop {drops.toList}"
  if stale == 0 then return 0
  IO.println "trust aggregate: run `trust-aggregate --write` with the same arguments"
  return 1

end Trust.Aggregate

public def main (arguments : List String) : IO UInt32 := Trust.Aggregate.main arguments
