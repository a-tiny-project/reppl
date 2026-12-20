import Lake

open Lake DSL System

package church where
  testDriver := "churchSmoke"
  moreLinkArgs := if Platform.isLinux then #["-Wl,-z,noexecstack"] else #[]
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeanArgs := match get_config? repplThreads with
    | some threads => #["--threads=" ++ threads]
    | none => #[]

require reppl from "../.."

/-- Read the required Zig version from the native package after a build
failure. -/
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

/-- Build the native archive with a single invocation of Zig. If it fails,
check for a missing compiler or a version mismatch and report Zig's
diagnostics. -/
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

/-- Select a Zig target and CPU for the native archive, or return `none` on an
unsupported host.

CORE-MATH uses fused multiply-add. On x86-64 we target x86-64-v3 because the
software implementation in `compiler_rt` can round subnormal results
incorrectly. AArch64 supports the instruction in the baseline target. On Apple
silicon we target macOS 11.4 for the `MAP_JIT` write callback the runtime uses
to install compiled code. -/
def churchZigTarget : Option (String × String) :=
  if Platform.isLinux && Platform.target.startsWith "x86_64-" then
    some ("x86_64-linux-none", "x86_64_v3")
  else if Platform.isLinux && Platform.target.startsWith "aarch64-" then
    some ("aarch64-linux-none", "baseline")
  else if Platform.isOSX && (Platform.target.startsWith "arm64-" ||
      Platform.target.startsWith "aarch64-") then
    some ("aarch64-macos.11.4", "baseline")
  else
    none

def churchMacSDK : LogIO String := do
  if let some path ← IO.getEnv "SDKROOT" then
    if (FilePath.mk path).isAbsolute then return path
  if let some path ← captureProc? {cmd := "xcrun", args := #["--sdk", "macosx", "--show-sdk-path"]} then
    if (FilePath.mk path).isAbsolute then return path
  error "church: set SDKROOT to the macOS SDK or install the Xcode command line tools"

def churchWithBroker : Bool :=
  match get_config? churchWithBroker with
  | some "true" | some "1" => true
  | _ => false

def stageChurchBroker (prefixDir buildDir : FilePath) (withBroker : Bool) : LogIO Unit := do
  if Platform.isLinux then
    let brokerSrc := prefixDir / "bin" / "tiny-gpu-broker"
    let brokerDst := buildDir / "bin" / "tiny-gpu-broker"
    if withBroker then
      if ← brokerSrc.pathExists then
        createParentDirs brokerDst
        let bytes ← IO.FS.readBinFile brokerSrc
        IO.FS.writeBinFile brokerDst bytes
        IO.setAccessRights brokerDst {
          user := { read := true, write := true, execution := true }
          group := { read := true, execution := true }
          other := { read := true, execution := true }
        }
      else
        error s!"church: expected staged broker at '{brokerSrc}'"
    else
      if ← brokerSrc.pathExists then IO.FS.removeFile brokerSrc
      if ← brokerDst.pathExists then IO.FS.removeFile brokerDst

/-- Build the native Church implementation and its Lean interface into a
single archive.

Zig tracks the sources, transitive dependencies and toolchain that determine
the contents of the archive. We ask Zig to check its cache on each build,
including when another package depends on Church. Lake tracks the resulting
archive by content, so it relinks a consumer when the bytes change.

The default build uses `ReleaseSafe`, which optimizes the runtime and retains
Zig's safety checks. To work on the native code, use `lake -R
-KchurchOptimize=Debug build`. Lake caches the configuration. Run `lake -R
build` to restore the default.

The build inherits the environment, including `PATH` and `ZIG_LIB_DIR`. When
another Lake package requires Church, it can pass options through the
dependency's `with` clause. For example, a consumer that accepts `-Kzig` must
forward the option in that clause. Reconfigure with `lake -R build` after
changing the options. -/
target churchArchive pkg : FilePath := Job.async do
  let some (zigTarget, zigCpu) := churchZigTarget
    | error s!"church: unsupported host '{Platform.target}'. \
        Supported systems: x86_64-linux and aarch64-darwin."
  let zig := (get_config? zig).getD "zig"
  let optimize := (get_config? churchOptimize).getD "ReleaseSafe"
  let withBroker := churchWithBroker
  let brokerArg := if withBroker then "-Dwith-broker=true" else "-Dwith-broker=false"
  let imageSections := (get_config? churchImageSections).map fun value =>
    s!"-Dimage-sections={value}"
  let buildFile := (pkg.dir.parent.bind (·.parent)).getD pkg.dir / "build.zig"
  let prefixDir := pkg.buildDir / "zig"
  let output := prefixDir / "lib" / nameToStaticLib "reppl_church"
  createParentDirs output
  let picArgs := if Platform.isLinux then #["-Dlean-pic=true"] else #[]
  let env ← if Platform.isOSX then do
      let sdk ← churchMacSDK
      pure #[("SDKROOT", some sdk)]
    else pure #[]
  buildChurchArchive (buildFile.addExtension "zon") {
    cmd := zig
    args := #[
      "build", "--build-file", buildFile.toString,
      "church-lib",
      "--prefix", prefixDir.toString,
      "-Dlean-ffi=true",
      brokerArg,
      s!"-Doptimize={optimize}",
      s!"-Dtarget={zigTarget}",
      s!"-Dcpu={zigCpu}"] ++ picArgs ++ imageSections.toArray
    env
    inheritEnv := true }
  stageChurchBroker prefixDir pkg.buildDir withBroker
  setTrace {
    caption := output.toString
    hash := ← computeBinFileHash output
    mtime := ← getMTime output }
  return output

meta if !System.Platform.isOSX then
  extern_lib reppl_church _pkg := churchArchive.fetch

target macChurch _pkg : Dynlib := do
  let root ← churchMacSDK
  let lean ← getLeanInstall
  let args := #[s!"-Wl,-rpath,{lean.leanLibDir}",
    s!"-F{root}/System/Library/Frameworks", s!"-L{root}/usr/lib",
    "-framework", "Metal", "-framework", "Foundation",
    "-framework", "CoreFoundation", "-framework", "IOKit", "-lobjc"]
  let library ← buildLeanSharedLibOfStatic (← churchArchive.fetch) #[] args
  library.mapM fun path => return {path, name := "reppl_church"}

/-- Make native calls available to `#eval` and the Lean language server.

When we evaluate a native call in the editor, Lean looks up a boxed wrapper
that its compiler generates for the external declaration. The archive contains
the native function. We also need the wrapper, so `precompileModules` compiles
these Lean modules to shared libraries and loads them when a file imports
them.

A precompiled library links its dependencies as shared libraries too. We keep
the external declarations in `ChurchRuntime` and the typed interface in
`Church` so that using the runtime in the editor does not require compiling
all of `RePPL` to native code.

The shared library must be available during elaboration. Building, testing or
opening a dependent module in the editor therefore asks Zig to check the
archive. An edit to the native implementation takes effect the next time Lean
loads the module. -/
lean_lib ChurchRuntime where
  moreLinkLibs := if Platform.isOSX then #[macChurch] else #[]
  roots := #[`ChurchRuntime, `ChurchFailure, `PluckRuntime]
  precompileModules := true

/-- The typed interface to a compiled program, indexed by its signature. The
editor interprets the Lean code and resolves its external calls through
`ChurchRuntime`. -/
@[default_target]
lean_lib Church where
  roots := #[`Church]
  globs := #[.andSubmodules `Church]

lean_lib ChurchExamples where
  globs := #[.submodules `ChurchExamples]

/-- Run `lake exe churchSmoke` to derive a density, compile it and check the
results for both Boolean inputs. A mismatch causes the executable to exit with
an error. -/
lean_exe churchSmoke where
  root := `ChurchSmoke
