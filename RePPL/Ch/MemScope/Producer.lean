module
public meta import Lean.Meta.Tactic.Apply

public import RePPL.Ch.MemScope.Sound
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Syntax.FirstOrderDecision
public meta import Lean.Elab.Tactic.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Producer

open Lean Meta Elab Tactic

declare_syntax_cat memScopeRegion (behavior := both)
syntax &"val " term " => " term : memScopeRegion
syntax &"code " term " => " term : memScopeRegion
syntax &"mem " term " => " term : memScopeRegion

syntax "mem_scope" ("[" memScopeRegion,* "]")? : tactic

private meta def regionTactic : TSyntax `memScopeRegion → MacroM (TSyntax `tactic)
  | `(memScopeRegion| val $select => $source) =>
      `(tactic| exact Fragment.Frag.pureVal $select
        (by simp [Fragment.AllData, Cache.Data]) (by simp [Cache.Data]) $source (by safe))
  | `(memScopeRegion| code $select => $source) =>
      `(tactic| exact Fragment.Frag.pureCode $select
        (by simp [Fragment.AllData, Cache.Data]) (by simp [Cache.Data]) $source (by safe))
  | `(memScopeRegion| mem $select => $source) =>
      `(tactic| exact Fragment.Frag.mem $select (by simp [Fragment.AllData, Cache.Data]) _
        (by first_order) (by simp [Cache.Data]) $source (by safe))
  | _ => Macro.throwUnsupported

private meta def constructor? (head : Name) : Option Name :=
  [(``Syntax.Core.Phrase.var, ``Fragment.Frag.var),
      (``Syntax.Core.Phrase.pair, ``Fragment.Frag.pair),
      (``Syntax.Core.Phrase.projectFirst, ``Fragment.Frag.projectFirst),
      (``Syntax.Core.Phrase.projectSecond, ``Fragment.Frag.projectSecond),
      (``Syntax.Core.Phrase.lam, ``Fragment.Frag.lam),
      (``Syntax.Core.Phrase.app, ``Fragment.Frag.app),
      (``Syntax.Core.Phrase.ite, ``Fragment.Frag.ite),
      (``Syntax.Core.Phrase.listFold, ``Fragment.Frag.listFold),
      (``Syntax.Core.Phrase.thunk, ``Fragment.Frag.thunk),
      (``Syntax.Core.Phrase.force, ``Fragment.Frag.force),
      (``Syntax.Core.Phrase.ret, ``Fragment.Frag.ret),
      (``Syntax.Core.Phrase.lift, ``Fragment.Frag.lift),
      (``Syntax.Core.Phrase.bind, ``Fragment.Frag.bind),
      (``Syntax.Core.Phrase.score, ``Fragment.Frag.score)].lookup
    head

private meta partial def scopedRule? (phrase : Expr) : MetaM (Option Name × Expr) := do
  let phrase ← whnfCore phrase
  if let some rule := constructor? (phrase.getAppFn.constName?.getD .anonymous) then
    return (some rule, phrase)
  match ← withReducible (unfoldDefinition? phrase) with
  | some unfolded => scopedRule? unfolded
  | none => return (none, phrase)

private meta partial def produce (regions : Array (TSyntax `tactic)) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Fragment.Frag 3 do
    evalTactic (← `(tactic| solve | simp [Cache.Data]))
    return
  let phrase := target.getAppArgs[2]!
  for region in regions do
    let saved ← saveState
    try
      evalTactic region
      unless (← getGoals).isEmpty do
        throwError "mem_scope: data region left unresolved premises"
      return
    catch _ => saved.restore
  let (rule?, source) ← scopedRule? phrase
  if let some rule := rule? then
    let children ← withReducible (goal.apply (← mkConstWithFreshMVarLevels rule))
    replaceMainGoal children
    for child in children do
      setGoals [child]
      produce regions
    setGoals []
    return
  throwError "mem_scope: no scoped rule or data region for {source.getAppFn}"

elab_rules : tactic
  | `(tactic| mem_scope $[[$regions,*]]?) => do
      let hints ← (regions.map (·.getElems) |>.getD #[]).mapM fun region =>
        liftMacroM (regionTactic region)
      let remaining := (← getGoals).drop 1
      setGoals [(← getMainGoal)]
      produce hints
      setGoals remaining

end RePPL.Ch.MemScope.Producer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
