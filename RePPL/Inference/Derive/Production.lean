module

public import RePPL.Inference.Derive.Cut
public import RePPL.Inference.Derive.Trace
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! With `reppl.derive.production` set, `derive` and `apply_rule` refuse an answer
whose record names a rule, template or proof declared in an example or a test
(`Ch.Provenance.outsideLibrary`). A program is data wherever it is declared: the
check reads the rules, not what they apply to.

A `derive` run is checked where it ends: each declaration its trace names, and
each listed term that fired, which must be a constant. A kept interpretation
declared outside the library passes only if the run that kept it held the
option and passed this check (`keptUnderProduction`), in whichever module; one
the library declares passes as any library declaration does. Under the option,
`derive` reads no other kept interpretation: it derives the site again and keeps
its own. An `apply_rule` template is an identifier naming a
global constant, and that constant is the one applied (`templateConstant?`); any
other term is refused before it is elaborated. The call is checked where the
template applies: the template and the one it lifts through, and each hole the
caller filled with a proof. A hole left to `derive` and a named call are checked
by their own runs.

A fact `derive` proved for a callee in the file is read through its record, the
declarations its trace names with the facts it cited.

This checks the record, not the evidence: an answer a term or tactic block
supplies, lemmas a step reaches through simp sets or instance search, the
instance and default premises a template's application fills, and the body of a
declaration the record names, go unread. The generality gate's guarantee for fresh models also needs the fresh
suite isolated from examples and tests, which this check does not provide. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Production

open Lean Meta Elab Tactic

/-- The module that declares `name`: its import's, or the one being elaborated. -/
def declaringModule (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.modules[index.toNat]!.module
  | none => env.mainModule

/-- Whether `name` is a kept interpretation whose run held the option and passed
this check (`Registry.keptUnderProductionTag`). Its body holds what that run
derived, so it reads what the run's record named: rules of the library, and
interpretations kept the same way. One kept with the option off is read as any
declaration of its module is. -/
def keptUnderProduction (env : Environment) (name : Name) : Bool :=
  Density.Registry.keptUnderProductionTag.isTagged env name

/-- Refuse `name`, for `command`, when an example or a test declares it. A fact
`derive` proved for a callee in this file (`Continuous.calleeFacts`) is read
through its record instead: each declaration its trace named, and so on
through the facts it cited. The record is read whichever way the name reached
the answer. A callee fact with no record here, an imported one, is refused or
passed by its module like any declaration. -/
partial def refuseOutside (command : String) (name : Name) : CoreM Unit := do
  discard <| walk {} name
where
  walk (seen : NameSet) (name : Name) : CoreM NameSet := do
    let env ← getEnv
    if seen.contains name || keptUnderProduction env name then return seen
    if let some record := Density.Registry.calleeRecord? env name then
      return ← record.foldlM walk (seen.insert name)
    let module := declaringModule env name
    if Ch.Registry.Provenance.outsideLibrary module then
      throwError "{command}: `{name}` ({module}) is declared outside the library, and \
        `reppl.derive.production` is set"
    return seen.insert name

/-- Check a `derive` run: each declaration its trace names, and each term it
was given that fired. -/
def checkDerive (trace : Array Trace.TraceEntry) (fired : Array (Option Name)) : CoreM Unit := do
  unless Core.Tactic.Options.Production.reppl.derive.production.get (← getOptions) do return
  for entry in trace do
    if let some name := entry.declaration then refuseOutside "derive" name
  for listed in fired do
    let some name := listed
      | throwError "derive: a listed term that is not a constant is a proof written at the \
          call, and `reppl.derive.production` is set"
    refuseOutside "derive" name

/-- The template `apply_rule` applies under the option: the global constant its
identifier names, applied as that constant. Any other term, a local and a
receiver projection are refused before elaboration, so the constant the check
reads is the one applied. `none` with the option off. -/
def templateConstant? (template : Term) : TacticM (Option Expr) := do
  unless Core.Tactic.Options.Production.reppl.derive.production.get (← getOptions) do return none
  let refusal :=
    m!"apply_rule: the template is not an identifier naming a global constant, and \
    `reppl.derive.production` is set"
  unless template.raw.isIdent do throwErrorAt template refusal
  if ((← getLCtx).findFromUserName? template.raw.getId).isSome then throwErrorAt template refusal
  let constant ← try realizeGlobalConstNoOverload template
    catch _ => throwErrorAt template refusal
  return some (← mkConstWithFreshMVarLevels constant)

/-- Check `apply_rule` applications at `goal`: each template, and each proof filled. -/
def checkApplyRule (goal : MVarId) (applications : List Cut.TemplateApplication) :
    MetaM Unit := do
  unless Core.Tactic.Options.Production.reppl.derive.production.get (← getOptions) do return
  for application in applications do
    let some template := application.declaration
      | throwError "apply_rule: the template `{application.template}` is not a constant, and \
          `reppl.derive.production` is set"
    refuseOutside "apply_rule" template
    for (role, value) in application.filled do
      if ← goal.withContext (isProof value) then
        throwError "apply_rule: `({role} := …)` fills a premise of `{template}` with a proof \
          written at the call, and `reppl.derive.production` is set"
    for (role, hole, _) in application.deferred do
      if application.optional.any (·.2.2 == hole) then continue
      let type ← hole.withContext do instantiateMVars (← hole.getType)
      if (← hole.withContext (isProp type)) && !(← hole.withContext (Cut.requestPremise type)) then
        throwError "apply_rule: `({role} := …)` fills a premise of `{template}` with a proof \
          written at the call, and `reppl.derive.production` is set"

/-- Set while a run of `derive` or `apply_rule` is under way, so a run inside it,
at a hole or in a value, leaves a load fault to the outermost run
(`reportOutermost`). It is not a registered option, so no source sets it. -/
def insideRun : Name := `reppl.derive.insideRun

/-- Run `k`, and report a load fault it raises, unless a run of `derive` or
`apply_rule` is under way: the outermost run reports it. -/
def reportOutermost {α : Type} (k : TacticM α) : TacticM α := do
  if (← getOptions).getBool insideRun then k else Core.Tactic.LoadFault.reportLoadFault k

/-- Run `k` as part of a run of `derive` or `apply_rule`. The outermost run
reports a load fault (`reportOutermost`). -/
def withinRun {α : Type} (k : TacticM α) : TacticM α :=
  reportOutermost <| RePPL.Meta.Invocation.withinRun <|
    withTheReader Core.Context
      (fun context => { context with options := context.options.setBool insideRun true }) k

end RePPL.Inference.Derive.Production

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
