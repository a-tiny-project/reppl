module
public meta import Lean.Meta.Tactic.Replace
import RePPL.Ch.Meaning.Safe.Tactic

public meta import RePPL.Inference.Memo.Compile.Output
public import RePPL.Ch.Meaning.Memo.Eager
public import RePPL.Inference.Core.Decompose.Select
import RePPL.Inference.Core.Tactic.SiteFold
public import RePPL.Ch.Surface.Derived
public meta import RePPL.Inference.Core.Decompose.Select
public meta import RePPL.Ch.Surface.Derived
public meta import RePPL.Ch.Surface.Strengthen
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Eager

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Memo.Eager

open Lean Meta Elab Tactic

meta partial def compile (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``Rewrite.Closure 5 do
    throwError "memo_eager: not a compilation goal{indentExpr target}"
  if let .mvar out := target.appArg! then
    if (← out.getKind).isSyntheticOpaque then return ← Compile.withOutput goal target compile
  let source := target.getArg! 3
  if (← Core.Decompose.Select.mentionedConstructs #[``Ch.Syntax.Core.Phrase.mem] source).isEmpty then
    return ← goal.apply (← mkConstWithFreshMVarLevels ``Rewrite.Closure.same)
  let head ← Ch.Surface.Strengthen.evaluate source
  let goal ← goal.replaceTargetDefEq
    (mkAppN target.getAppFn (target.getAppArgs.set! 3 head))
  if head.isAppOf ``Ch.Syntax.Core.Phrase.mem then
    let arguments := head.getAppArgs
    let key := arguments[1]!
    let some finite ← Ch.Surface.Derived.finiteKeyEvidence? key
      | do
        let mut open_ := []
        for premise in ← goal.apply (← mkConstWithFreshMVarLevels ``Rewrite.Closure.mem) do
          unless ← premise.isAssigned do open_ := open_ ++ (← compile premise)
        return open_
    let rule ← mkAppM ``Compiled.tabulate #[finite, arguments.back!]
    let goals ← goal.apply rule
    let mut open_ := []
    for premise in goals do
      unless ← premise.isAssigned do
        if (← whnfR (← instantiateMVars (← premise.getType))).isAppOf ``Rewrite.Closure then
          open_ := open_ ++ (← compile premise)
    for premise in goals do
      unless ← premise.isAssigned do
        open_ := open_ ++ (← Tactic.run premise
          (evalTactic (← `(tactic| first | (safe; done) | (derive; done) | skip))))
    return open_
  let rule := (head.getAppFn.constName?.bind (List.lookup · Rewrite.Closure.congruences)).getD
    ``Rewrite.Closure.same
  let mut open_ := []
  for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
    unless ← premise.isAssigned do open_ := open_ ++ (← compile premise)
  return open_

elab "memo_eager" : tactic => do replaceMainGoal (← compile (← getMainGoal))

def eligible {context : Ctx} {judgment : Judgment} (program : Phrase context judgment) : Bool :=
  Phrase.walk (motive := fun _ _ _ => Bool) algebra program
where
  algebra : Phrase.Algebra (fun _ _ _ => Bool) := by
    constructor
    case mem => exact fun key _ body => (Space.Memo.finiteKey? key).isSome || body
    case bind => exact fun _ _ source body => source || body
    case sumCases => exact fun _ _ _ _ first second => first || second
    case lift => exact fun _ body => body
    case promote => exact fun _ body => body
    case vmap => exact fun _ _ _ body => body
    case foldM => exact fun _ _ _ initial step _ => initial || step
    all_goals intros <;> exact false

attribute [law_rewrite realize (when := eligible) (compiler := memo_eager) (priority := 1)]
  Compiled.lawRefines

end RePPL.Inference.Memo.Eager

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
