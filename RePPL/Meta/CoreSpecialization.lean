module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Core's specialization cache

Lean exports a module's specialization cache only at the private level. A
`module` file therefore sees none of the specializations core's modules already
hold, and compiles its own copy of each monad-generic core function it calls
at a monad core specialized it for. A metaprogram runs that copy in the IR
interpreter, where core's own copy would have run natively, so `derive` takes
several times longer as a module than as a non-module file.

`import all` of a core module lets its importer read that module's cache. Each
holder also has a declaration-free facade under `Meta.CoreSpecialization.Runtime`
that imports the holder privately. A member's `public meta import` of that
facade supplies the holder's specialized IR transitively without re-exporting
its ordinary or private names. One facade per holder preserves each member's
exact IR dependencies; the private `import all` exposes its cache locally. Reading the cache also costs each tactic of the importer, through name resolution scanning the
module's names. With Lean 4.34.1 on macOS, tactic execution took
141 against 162 ms in Inference.Weight with its 2 lines, 48 against 60 ms in
Inference.Certificate with its 2, and 223 against 256 ms in Choir.Writer with
its 5. The cover therefore serves only the modules whose code the build runs
in the interpreter (`served`): each that declares `meta` code, and each that
`servedRoots` imports. Each served production module whose code re-specializes
core carries a generated block of these lines, from the fewest core modules
that hold its keys (`dev/tools/importall/run`). The block is meant to leave no served
production module outside `excluded` caching a key held in its public ordinary core
import closure, under the Lean that `generatedFor` names. All generated blocks
are ignored when computing that closure; keys unavailable there remain locally
specialized rather than adding a dependency for a cache entry. Public meta code
can reach an imported specialization through an already-compiled private helper;
Lean requires that specialization's owner to be publicly visible as well as
available in the interpreter. The cover therefore uses only already-public
holders, without changing which ordinary imports the member exports.
No declaration of a covered module
names a private constant of core (`#core_private_check`, at the end of each
covered module). `import all` brings core's private names into scope, and a
private name that wins resolution leaves its constant in the term. -/

set_option autoImplicit false

namespace RePPL.Meta.CoreSpecialization

open Lean

/-- The production modules the cover leaves out, each with its reason and the
measurement behind it. A regeneration that drops a module from this list and
builds again re-tests a reason that rests on cost. -/
def excluded : List (Name × String) := [
  (`RePPL.Ch.Surface.Derived, "the handlers of the frontend `RePPL.Ch.Surface.Core` installs, \
    which run with it and share its cost."),
  (`RePPL.Ch.Surface.Core,
    "the 13 lines from an earlier cover of RePPL.Inference.Derive's closure added \
    7.6 s to this module's elaboration (27.5 against 19.9 s of user CPU with Lean \
    4.34.1 on x86_64 Linux), because name resolution scanned every `import all` module. \
    Without them, Tests.Ch.Surface.Declarations (76 `ch def`s) took 6.2 to 6.5 s and \
    DirectionalDerive's logChain 10 the same 5766 thousand heartbeats."),
  (`RePPL.Meta.CoreSpecialization, "every generated block imports it, so a block of its own would \
    import itself. It re-specializes 20 keys core holds, in the check each covered \
    module runs once at its end."),
  (`RePPL.Inference.Density.Template, "with its 13 lines, `elabTemplate` exceeded 200000 heartbeats \
    twice: at `whnf` and while synthesizing pending metavariables (Lean 4.34.1 on macOS). \
    Without those lines, it elaborates within the default budget."),
  (`RePPL.Inference.MCMC.Auxiliary.Ball, "with its 2 lines, `elementAt_meaning` exceeded 200000 \
    heartbeats at `whnf` (Lean 4.35.0 on aarch64-darwin). Without those lines, it elaborates \
    within the default budget.")]

/-- The Lean version `dev/tools/importall/run` generated the cover for. -/
def generatedFor : String := "4.35.0"

/-- The command that regenerates the cover, from the package directory. -/
def generator : String := "dev/tools/importall/run"

/-- The roots that reach every production module. The generator imports them,
and the check requires them in its environment. -/
def productionRoots : List Name := [`RePPL, `RePPLRun]

/-- The modules whose tactic the cover exists for: they and their imports are
served. -/
def servedRoots : List Name := [`RePPL]

/-- The modules of `env` the cover serves: each that declares `meta` code, and
each that `servedRoots` imports, directly or not. -/
def served (env : Environment) : Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := {}
  for index in [0:env.header.modules.size] do
    if env.header.moduleData[index]!.constNames.any (isMarkedMeta env) then
      found := found.insert env.header.modules[index]!.module
  let mut pending := servedRoots.toArray
  let mut reached : Std.HashSet Name := {}
  -- Each module is expanded once, so the import graph's edges bound the loop.
  while h : pending.size > 0 do
    let module := pending[pending.size - 1]
    pending := pending.pop
    if reached.contains module then continue
    reached := reached.insert module
    if let some index := env.getModuleIdx? module then
      pending := pending ++ env.header.moduleData[index]!.imports.map (·.module)
  return (found.insertMany reached).filter (!(`Probability).isPrefixOf ·)

/-- Whether `module` is one of core's: a module a toolchain ships. -/
def core (module : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains module.getRoot

/-- The module that owns the private name `name`, if it is private: `<Module>` of
the prefix `_private.<Module>.0` nearest the leaf. The walk passes the numeric
components a hygienic name carries after it (`._@.<Module>._hyg.<scope>`), and
it never combines components with `Name.append`, which panics on a component that
reads as a macro scope. -/
def privateOwner? : Name → Option Name
  | .str parent _ => privateOwner? parent
  | name@(.num parent _) =>
      if isPrivatePrefix name then parent.replacePrefix privateHeader .anonymous
      else privateOwner? parent
  | .anonymous => none

/-- Each declaration of `env`'s own module, with a private constant of core its
statement or value names. Proofs count: a leak leaves its constant in the term
wherever it lands. -/
def privateReferences (env : Environment) : Array (Name × Name) := Id.run do
  let mut found := #[]
  for (declaration, info) in env.constants.map₂.toList do
    let named := info.type.getUsedConstants ++
      (info.value? (allowOpaque := true)).elim #[] Expr.getUsedConstants
    for constant in named.toList.eraseDups do
      if (privateOwner? constant).any core then found := found.push (declaration, constant)
  return found

/-- Fail when a declaration of this module names a private constant of core.
`dev/tools/importall/run` writes it at the end of each module it gives `import all` lines. -/
syntax (name := corePrivateCheck) "#core_private_check" : command

open Elab Command in
@[command_elab corePrivateCheck] meta def elabCorePrivateCheck : CommandElab := fun _ => do
  for (declaration, constant) in privateReferences (← getEnv) do
    logError m!"{declaration} names core's private {constant}, in scope through a generated \
      `import all` line. Name the intended declaration in full."

end RePPL.Meta.CoreSpecialization
