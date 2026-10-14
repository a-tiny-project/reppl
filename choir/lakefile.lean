import Lake

open Lake DSL System

package church where
  leanOptions := #[⟨`autoImplicit, false⟩]

require reppl from ".."

/-- Read the native package's compiler requirement only when a build fails. -/
def churchZigPin (manifest : FilePath) : IO String := do
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    match line.splitOn "=" with
    | [key, value] =>
        if key.trimAscii == ".minimum_zig_version" then
          match value.trimAscii.copy.splitOn "\"" with
          | ["", version, rest] =>
              if !version.isEmpty && rest.trimAscii == "," then return version
          | _ => pure ()
    | _ => pure ()
  throw <| IO.userError s!"church: cannot read .minimum_zig_version from '{manifest}'"

def churchZigRequirement (pin : String) : String :=
  s!"church: Zig {pin} is required to build the native backend. \
    Put it on PATH, or set church's 'zig' option to its path in the \
    require's 'with' clause and run 'lake -R build'. \
    Prebuilt native artifacts are not available."

/-- Keep successful builds to one Zig process. On failure, explain a missing
compiler or a version mismatch before reporting the compiler's diagnostics. -/
def buildChurchArchive (manifest : FilePath) (args : IO.Process.SpawnArgs) : LogIO Unit := do
  withLogErrorPos do
  logVerbose (mkCmdLog args)
  match (← IO.Process.output args |>.toBaseIO) with
  | .error err =>
      let pin ← churchZigPin manifest
      error s!"{churchZigRequirement pin} Could not execute '{args.cmd}': {err}"
  | .ok out =>
      if out.exitCode == 0 then
        logOutput out logVerbose
      else
        let pin ← churchZigPin manifest
        let version? ← captureProc? {args with args := #["version"]}
        match version? with
        | none => logError (churchZigRequirement pin)
        | some version =>
          if version != pin then
            logError s!"church: native build failed with Zig {version}. This package requires Zig {pin}."
        logOutput out logInfo
        error s!"external command '{args.cmd}' exited with code {out.exitCode}"

/-- The archive's content hash, recomputed only when its size or modification
time moves. Zig's install step leaves an unchanged archive untouched, so a
no-op build reads a stamp instead of hashing the native archive. The
stamp sits beside the archive under `.lake`. -/
def archiveHash (archive : FilePath) : IO Hash := do
  let metadata ← archive.metadata
  let key := s!"{metadata.modified.sec}.{metadata.modified.nsec} {metadata.byteSize}"
  let stamp := archive.addExtension "stamp"
  if ← stamp.pathExists then
    match (← IO.FS.readFile stamp).splitOn "\n" with
    | [saved, text] =>
        if saved == key then
          if let some hash := Hash.ofString? text then return hash
    | _ => pure ()
  let hash ← computeBinFileHash archive
  IO.FS.writeFile stamp s!"{key}\n{hash}"
  return hash

/-- The Zig target and CPU of the native archive on this host, or none on a
host church does not support. Linux keeps glibc 2.26 as its floor. On Apple
silicon the floor is macOS 11.4, the first release with the MAP_JIT write
callback through which the engine publishes its code.

The CPU floor is one with a fused multiply-add instruction, which CORE-MATH's
routines call. On x86_64 that is x86-64-v3 (Haswell, 2013): below it every
multiply-add becomes a call to compiler_rt's software `fma`, which the archive
bundles and which misrounds subnormal answers. Every aarch64 CPU has one. -/
def churchZigTarget : Option (String × String) :=
  if Platform.isLinux && Platform.target.startsWith "x86_64-" then
    some ("x86_64-linux-gnu.2.26", "x86_64_v3")
  else if Platform.isOSX && (Platform.target.startsWith "arm64-" ||
      Platform.target.startsWith "aarch64-") then
    some ("aarch64-macos.11.4", "baseline")
  else
    none

/-- One archive holds the native `church` dialect and the Lean shim.

Zig decides whether the archive is current, and this recipe asks it on every
run, both at the workspace root and as a dependency. The archive comes out of
the `lib/research/reppl` build graph, whose `choir` dependency carries its own
packages and theirs, some fifteen in all, and Zig's
cache is keyed by the content of every one of them and of the toolchain. A
trace kept here would have to list that closure by hand. An earlier version
did, and it went stale twice: once for a sibling module under `src`, which left
a crash in code that had already been repaired, and once for a change under
`lib/base/sys` that the list never named. Lake traces only
the archive Zig returns, by content, so what links against it is relinked
exactly when its bytes change.

A no-op costs about a third of a second and one build admission lane. The
child inherits the whole environment, so a compiler setting such as
`ZIG_LIB_DIR` reaches the archive build. The archive uses `ReleaseSafe` to optimize the compiler and runtime while
retaining Zig's safety checks. Developers can choose `Debug` for source
iteration with `lake -R -KchurchOptimize=Debug build`. Lake caches these
configuration options; `lake -R build` restores the `ReleaseSafe` default.
When church is a dependency, Lake reads its options from the require's `with`
clause. A consumer's `-Kzig` option reaches church only if that clause forwards
it. After changing those options, run `lake -R build` to reconfigure the
dependency; putting Zig on PATH needs no extra configuration.

Asking Zig spends an admission lane. The dedicated `choir-lake-test` step in
`lib/research/reppl/build/root.zig` reserves enough memory and jobs for the nested
`church-lib` request; direct Lake runs use their own admission.
`archive-freshness` beside this file checks that the recipe asks Zig on every
run.
-/
extern_lib reppl_church pkg := Job.async do
  let some (zigTarget, zigCpu) := churchZigTarget
    | error s!"church: unsupported host '{Platform.target}'. \
        Supported systems: x86_64-linux and aarch64-darwin."
  let zig := (get_config? zig).getD "zig"
  let optimize := (get_config? churchOptimize).getD "ReleaseSafe"
  let buildFile := pkg.dir.parent.getD pkg.dir / "build.zig"
  let prefixDir := pkg.buildDir / "zig"
  let output := prefixDir / "lib" / nameToStaticLib "reppl_church"
  let lean ← getLeanInstall
  createParentDirs output
  buildChurchArchive (buildFile.addExtension "zon") {
    cmd := zig
    args := #[
      "build", "--build-file", buildFile.toString,
      "church-lib",
      "--prefix", prefixDir.toString,
      s!"-Dlean-include={lean.includeDir}",
      s!"-Doptimize={optimize}",
      s!"-Dtarget={zigTarget}",
      s!"-Dcpu={zigCpu}"]
    inheritEnv := true }
  setTrace {
    caption := output.toString
    hash := ← archiveHash output
    mtime := ← getMTime output }
  return output

/-- The boundary, compiled rather than interpreted.

`precompileModules` makes Lake emit this library's Lean code as a shared object
and load it into whatever elaborates a module that imports it. Without it the
externs below reach machine code only through a linked executable: the Lean
server interprets a module, has no linker, and refuses an `#eval` of a call
with "could not find native implementation of external declaration". The symbol
it asks for is the Lean compiler's own boxed wrapper for the declaration and
not the extern's C name, so the archive alone cannot answer it. This library is
the right place for the setting because it imports nothing. Lake emits one
shared object for the library and one for its module, and no part of `RePPL`
is dragged into them. The typed layer is the separate `Church` library below
for that reason: it imports `RePPL`, and a precompiled library links every
library it imports as a shared object too.

Lake builds the native side for it without help. The `extern_lib` above answers
a `:shared` facet by linking `libreppl_church.a` with `-Wl,--whole-archive`,
and that link is clean because the archive is already position independent.
Nothing in `lib/research/reppl/build/` changes for this.

What it costs. One content edit then `lake build` or `lake test` pays a few
tenths of a second more, for the C compilation of the edited module and two
small links. The change that is not a rounding error is a change of order
rather than of amount: the archive used to be a link-time dependency, needed to
produce an executable and nothing else, and it is now an elaboration-time one.
A bare `lake build` produced oleans without ever touching it; now no module of
this package can be elaborated until the shared object exists. On a host whose
build admission is contended that is the difference between one refused link
and a package that will not compile at all, and this package's builds claim
measured admission lanes rather than the default. The measured figures are kept
out of this comment, where they would go stale. Every `lake build`,
`lake test`, and editor setup of a module that imports this library also asks
Zig about the archive once, as the recipe above describes, so an edit under
`lib/compiler/choir` reaches `#eval` on the next setup.
-/
lean_lib ChurchRuntime where
  roots := #[`ChurchRuntime]
  precompileModules := true

/-- Compiled programs typed by their signature, over `ChurchRuntime`. Its code
is interpreted in the editor, and every extern it reaches is in the shared
object above. -/
@[default_target]
lean_lib Church where
  roots := #[`Church]
  globs := #[.andSubmodules `Church]

/-- The browser notebook's bundle, which `Notebook.Widget` embeds with `include_str`. -/
input_file notebookBundle where
  path := "Notebook/Widget/notebook.js"
  text := true

lean_lib NotebookTests where
  roots := #[]
  globs := #[.submodules `NotebookTests]

/-- The native release self-check: derive a density, lower and compile it,
then check both Boolean arguments. `lake exe churchSmoke` exits nonzero on a
mismatch. It imports only shipped libraries. -/
lean_exe churchSmoke where
  root := `ChurchSmoke
