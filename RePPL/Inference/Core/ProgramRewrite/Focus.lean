module

public import RePPL.Inference.Core.ProgramRewrite.Inspect
public meta import RePPL.Inference.Core.ProgramRewrite.Inspect
public import RePPL.Ch.Meaning.Rewrite.Closure
public import RePPL.Ch.Surface.Sites
public import RePPL.Ch.Syntax.Site
public meta import RePPL.Ch.Meaning.Rewrite.Closure
public meta import RePPL.Ch.Surface.Sites
public meta import RePPL.Ch.Syntax.Site
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.Apply
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.ProgramRewrite

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Rewrite

variable {Γ : Ctx} {g : Grade} {A : Ty} {source output : Code Γ g A}

@[reducible, macro_inline] def within (proof : Closure (@LawRefines) source output) :
    ProgramRewrite source :=
  ⟨output, proof.lawRefines fun step => step⟩

theorem localStep (step : ProgramRewrite source) :
    Closure (@LawRefines) source step.program :=
  .rule step.refines

namespace Focus

open Lean Meta Elab Term Ch.Surface Ch.Surface.Sites

declare_syntax_cat rewriteBinding
syntax "(" ident " := " term ")" : rewriteBinding
syntax "(" &"draw " ident " := " term ")" : rewriteBinding
syntax "(" &"after " ident " := " term ")" : rewriteBinding

/-- Rewrite a binding and the program that follows it. In `rewrite_at% model
(coin := memoOnDemand _)`, `coin` names a binding in `model`. Use `draw coin`
for the bound computation alone or `after coin` for its continuation.
Each argument is a `ProgramRewrite` for that subprogram. Nested choices run
from the inside out, independent of the order they are written. -/
@[api extending] syntax (name := rewriteAt) "rewrite_at% " term:max (ppSpace rewriteBinding)+ : term

meta structure Choice where
  path : Ch.Syntax.Site
  binder : Ident
  step : Term
  deriving Inhabited

meta def resolve (declaration : Name) (sites : Array Site) (raw : TSyntax `rewriteBinding) :
    TermElabM Choice := do
  let (name, suffix, step) ← match raw with
    | `(rewriteBinding| ($x := $step)) => pure (x, [], step)
    | `(rewriteBinding| (draw $x := $step)) => pure (x, [Ch.Syntax.Site.bindFirst], step)
    | `(rewriteBinding| (after $x := $step)) => pure (x, [Ch.Syntax.Site.bindBody], step)
    | _ => throwUnsupportedSyntax
  let written := name.getId.eraseMacroScopes
  let found := sites.filter fun s => s.name == written && s.kind.declares
  if found.size > 1 then
    throwErrorAt name "`{written}` names {found.size} bindings in `{privateToUserName declaration}`. Give them distinct names."
  let some site := found.find? (·.kind == .bind) | do
    let names := (sites.filter (·.kind == .bind)).toList.map fun s => m!"`{s.name}`"
    let hint := if names.isEmpty then m!"It has no named bindings." else
      m!"Choose one of {MessageData.joinSep names ", "}."
    throwErrorAt name "`{written}` names no binding in `{privateToUserName declaration}`. {hint}"
  return ⟨site.path ++ suffix, name, step⟩

meta def choices (declaration : Name) (body : Expr) (args : Array (TSyntax `rewriteBinding)) :
    TermElabM (Array Choice) := do
  let sites := writtenSites declaration body
  let mut chosen : Array Choice := #[]
  for arg in args do
    let choice ← resolve declaration sites arg
    if let some previous := chosen.find? (·.path == choice.path) then
      throwErrorAt choice.binder "this selects the same computation as `{previous.binder}`. Combine the rewrites with `.andThen`."
    chosen := chosen.push choice
  return chosen

meta def connect (source target : Expr) (congruence : Name)
    (steps : Array Expr) : MetaM Expr := do
  let type ← mkAppM ``Closure #[mkConst ``LawRefines, source, target]
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  for goal in ← proof.mvarId!.applyConst congruence do
    let premise ← instantiateMVars (← goal.getType)
    let (``Closure, #[relation, _, _, before, after]) := premise.getAppFnArgs
      | throwError "unexpected premise of `{congruence}`{indentExpr premise}"
    if before == after then
      goal.assign (← mkAppOptM ``Closure.same #[some relation, none, none, some before])
    else
      let some applied ← steps.findM? fun step => do isDefEq (← inferType step) premise
        | throwError "missing rewrite for {premise}"
      goal.assign applied
  instantiateMVars proof

meta partial def visit (source : Expr) (choices : Array Choice) : TermElabM (Expr × Expr) := do
  if let .mdata _ inner := source then
    let (target, proof) ← visit inner choices
    return (source.updateMData! target, proof)
  let children := choices.filter (!·.path.isEmpty)
  let (target, inner) ← if h : 0 < children.size then do
    let head ← whnfD source
    let some congruence := head.getAppFn.constName?.bind (List.lookup · Closure.congruences)
      | throwErrorAt children[0].binder "cannot lift the rewrite through `{source.getAppFn}`"
    let mut args := source.getAppArgs
    let mut changes := #[]
    for index in (children.map (·.path.head!)).toList.eraseDups do
      let selected := (children.filter (·.path.head! == index)).map fun c => {c with path := c.path.tail!}
      if valid : index < args.size then
        let (output, change) ← visit args[index] selected
        args := args.set index output
        changes := changes.push change
      else
        throwErrorAt children[0].binder "the recorded binding no longer matches the source"
    let target := mkAppN source.getAppFn args
    pure (target, some (← connect source target congruence changes))
  else pure (source, none)
  let some here := choices.find? (·.path.isEmpty) | do
    let some proof := inner | throwError "expected a rewrite"
    return (target, proof)
  let expected ← mkAppM ``ProgramRewrite #[target]
  let next ← withRef here.step <| withoutErrToSorry do
    let term ← elabTermEnsuringType here.step expected
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars term
  let step ← match inner with
    | none => pure next
    | some proof => mkAppM ``andThen #[← mkAppM ``within #[proof], next]
  return (← mkAppM ``program #[step], ← mkAppM ``localStep #[step])

@[term_elab rewriteAt] meta def elabRewriteAt : TermElab := fun stx expected? => do
  let `(rewrite_at% $model $args:rewriteBinding*) := stx | throwUnsupportedSyntax
  let source ← elabTerm model none
  synthesizeSyntheticMVarsNoPostponing
  if let some expected := expected? then
    if let some wanted := ProgramRewrite.source? (← whnfR expected) then
      unless ← isDefEq source wanted do
        throwErrorAt model "this rewrite starts at {source}, but the expected source is {wanted}"
  let source ← instantiateMVars source
  let some declaration := source.getAppFn.constName?
    | throwErrorAt model "expected a named program"
  if source.hasMVar then
    throwErrorAt model "supply the parameters of `{privateToUserName declaration}` here or in the expected `ProgramRewrite` type"
  let some body ← unfoldDefinition? source
    | throwErrorAt model "cannot read the bindings of `{privateToUserName declaration}`"
  let selected ← choices declaration body args
  let (_, proof) ← visit body selected
  mkExpectedTypeHint (← mkAppM ``within #[proof]) (← mkAppM ``ProgramRewrite #[source])

end Focus

end RePPL.Inference.Core.ProgramRewrite

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
