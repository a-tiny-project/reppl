module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Reusing Lean's specializations

Lean can compile a function polymorphic in a monad once for each monad at
which it is used. A module exports this specialization cache only at the
private level. If we miss an existing specialization when compiling a
metaprogram, we can end up running a new copy in the interpreter even when
Lean already has native code for it. This can make `derive` several times
slower.

A private `import all` of a core module gives the compiler access to the
cache. The interpreter also needs the specialized code. For each core module
we use a declaration-free module under `RePPL.Meta.CoreSpecialization.Runtime`
that imports it privately. A `public meta import` of this module makes the
code available to the interpreter without exporting the private names.

Importing more names also costs time during name resolution. For example, in
Lean 4.34.1 on macOS, tactic times with and without the extra imports were 141
and 162 ms in `Inference.Weight`, 48 and 60 ms in `Inference.Certificate` and
223 and 256 ms in `Choir.Writer`. `served` selects the modules that declare
metaprograms or that `servedRoots` imports transitively. `excluded` records
exceptions and their measurements.

For the Lean version in `generatedFor` we choose a smallest set of core
modules covering the specializations each selected module needs. We consider
only its existing public, ordinary imports and their public dependencies,
ignoring generated blocks. This matters because public meta code can reach a
specialization through a compiled private helper. Lean needs the defining
module to be publicly visible as well as available in the interpreter. If a
specialization lies outside those imports, we compile it locally.

An `import all` also brings private names into scope. Each generated block has
a corresponding `#core_private_check` at the end of the module to catch an
accidental reference to a private constant. -/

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

/-- The Lean version for which we selected the generated imports. -/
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

/-- Fail if any declaration in this module refers to a private constant from
Lean. This check runs after the last declaration so that it covers the whole
module. -/
syntax (name := corePrivateCheck) "#core_private_check" : command

open Elab Command in
@[command_elab corePrivateCheck] meta def elabCorePrivateCheck : CommandElab := fun _ => do
  for (declaration, constant) in privateReferences (← getEnv) do
    logError m!"{declaration} names core's private {constant}, in scope through a generated \
      `import all` line. Name the intended declaration in full."

end RePPL.Meta.CoreSpecialization
