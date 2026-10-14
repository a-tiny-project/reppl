import RePPL.Ag.Derive.Template
import RePPL.Ag.Trace
import RePPL.Ch.Provenance

/-! With `reppl.derive.production` set, `derive` and `cut_with` refuse an answer
whose record names a rule, template or proof declared in an example or a test
(`Ch.Provenance.outsideLibrary`). A program is data wherever it is declared: the
check reads the rules, not what they apply to.

A `derive` run is checked where it ends: each declaration its trace names, and
each listed term that fired, which must be a constant. A kept interpretation
declared outside the library passes only if `derive` tagged it and a module of
`Tests.Fresh` declares it (`builtUnderOption`); one the library declares passes
as any library declaration does. A `cut_with` template is an identifier naming a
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

namespace RePPL.Ag.Production

open Lean Meta Elab Tactic

register_option reppl.derive.production : Bool := {
  defValue := false
  descr := "refuse an answer of `derive` or `cut_with` whose record names a rule, template or \
    proof declared outside the library, in an example or a test; a kept interpretation that \
    `derive` tagged and `Tests.Fresh` declares passes"
}

/-- The module that declares `name`: its import's, or the one being elaborated. -/
def declaringModule (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]!
  | none => env.mainModule

/-- Whether `name` is a kept interpretation the fresh suite declares. The tag is
honoured only there: elsewhere a request may keep one with the option off.
Holding each fresh module to the option is the fresh suite's isolation. -/
def builtUnderOption (env : Environment) (name : Name) : Bool :=
  Continuous.keptInterpretationTag.isTagged env name &&
    Ch.Provenance.freshModule (declaringModule env name)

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
    if seen.contains name || builtUnderOption env name then return seen
    if let some record := Continuous.calleeRecord? env name then
      return ← record.foldlM walk (seen.insert name)
    let module := declaringModule env name
    if Ch.Provenance.outsideLibrary module then
      throwError "{command}: `{name}` ({module}) is declared outside the library, and \
        `reppl.derive.production` is set"
    return seen.insert name

/-- Check a `derive` run: each declaration its trace names, and each term it
was given that fired. -/
def checkDerive (trace : Array TraceEntry) (fired : Array (Option Name)) : CoreM Unit := do
  unless reppl.derive.production.get (← getOptions) do return
  for entry in trace do
    if let some name := entry.declaration then refuseOutside "derive" name
  for listed in fired do
    let some name := listed
      | throwError "derive: a listed term that is not a constant is a proof written at the \
          call, and `reppl.derive.production` is set"
    refuseOutside "derive" name

/-- The template `cut_with` applies under the option: the global constant its
identifier names, applied as that constant. Any other term, a local and a
receiver projection are refused before elaboration, so the constant the check
reads is the one applied. `none` with the option off. -/
def templateConstant? (template : Term) : TacticM (Option Expr) := do
  unless reppl.derive.production.get (← getOptions) do return none
  let refusal := m!"cut_with: the template is not an identifier naming a global constant, and \
    `reppl.derive.production` is set"
  unless template.raw.isIdent do throwErrorAt template refusal
  if ((← getLCtx).findFromUserName? template.raw.getId).isSome then throwErrorAt template refusal
  let constant ← try realizeGlobalConstNoOverload template
    catch _ => throwErrorAt template refusal
  return some (← mkConstWithFreshMVarLevels constant)

/-- Check `cut_with` applications at `goal`: each template, and each proof filled. -/
def checkCut (goal : MVarId) (applications : List TemplateApplication) : MetaM Unit := do
  unless reppl.derive.production.get (← getOptions) do return
  for application in applications do
    let some template := application.declaration
      | throwError "cut_with: the template `{application.template}` is not a constant, and \
          `reppl.derive.production` is set"
    refuseOutside "cut_with" template
    for (role, value) in application.filled do
      if ← goal.withContext (isProof value) then
        throwError "cut_with: `({role} := …)` fills a premise of `{template}` with a proof \
          written at the call, and `reppl.derive.production` is set"

end RePPL.Ag.Production
