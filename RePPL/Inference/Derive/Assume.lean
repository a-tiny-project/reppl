module

public import Lean.Meta.Tactic.Apply
public import Lean.Meta.Tactic.Intro
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Rules
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! # Answers as assumptions

`derive` derives a goal in its local context, and an answer in that context is
an assumption: a hypothesis whose type, under any binders, asks a request.
Where a goal asks an answer that no rule the caller lists answers, `derive`
consults the assumptions, before templates and cells (`assume?`). An assumption under binders is instantiated by
unification with the goal, and the binders unification leaves open become goals.
The proof term `derive` builds is then a function of the assumptions it used.

A rule states a hypothetical premise as an answer under binders that are
themselves answers: the premise holds wherever those answers do. `derive`
introduces the binders (`introHypothetical?`) and derives the conclusion with
them in scope, so the rule receives a function of the assumed answers. A
recursive call's answer is one such premise: a rule at a recursion assumes the
answer at the call and derives its body.

A refusal names the assumptions in scope at the open goal (`scopeLine`). -/

namespace RePPL.Inference.Derive.Assume

open Lean Meta

/-- The request an answer type asks beneath its binders. -/
def answerKey? (type : Expr) : MetaM (Option Name) :=
  Core.Decompose.Registry.headTelescope type fun _ body => Core.Rules.requestKey? body

/-- The assumptions in the local context: hypotheses whose type, beneath its
binders, asks a request. -/
def assumptions : MetaM (Array LocalDecl) := do
  (← getLCtx).foldlM (init := #[]) fun found declaration => do
    if declaration.isImplementationDetail then return found
    let type ← instantiateMVars declaration.type
    if (← answerKey? type).isSome then return found.push declaration
    return found

/-- Close `goal` by an assumption that asks its request: the assumption's
binders are instantiated by unifying its conclusion with the goal, and those
left open are returned as goals. The first assumption in scope, innermost
first, that unifies is used. -/
def assume? (goal : MVarId) : MetaM (Option (LocalDecl × List MVarId)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  match ← Core.Rules.requestKey? target with
  | some key =>
      for declaration in (← assumptions).reverse do
        unless (← answerKey? (← instantiateMVars declaration.type)) == some key do continue
        let saved ← saveState
        try
          let opened ← goal.apply declaration.toExpr { newGoals := .nonDependentFirst }
          return some (declaration, opened)
        catch _ =>
          saved.restore
      return none
  | none =>
      let some (targetRequest, _) ← Core.Decompose.Descriptor.answerParts? target | return none
      let candidates ← (← getLCtx).foldlM (init := #[]) fun found declaration => do
        if declaration.isImplementationDetail then return found
        let type ← instantiateMVars declaration.type
        let matchesRequest ← Core.Decompose.Registry.headTelescope type fun _ body => do
          let some (declRequest, _) ← Core.Decompose.Descriptor.answerParts? body | return false
          return declRequest == targetRequest
        return if matchesRequest then found.push declaration else found
      for declaration in candidates.reverse do
        let saved ← saveState
        try
          let opened ← goal.apply declaration.toExpr { newGoals := .nonDependentFirst }
          return some (declaration, opened)
        catch _ =>
          saved.restore
      return none

/-- The binders of a hypothetical premise: a type asking an answer beneath
binders, one of which is itself an answer. -/
def hypotheticalBinders? (type : Expr) : MetaM (Option Nat) :=
  Core.Decompose.Registry.headTelescope type fun binders body => do
    unless (← Core.Rules.requestKey? body).isSome do return none
    let assumed ← binders.anyM fun binder => do
      return (← answerKey? (← inferType binder)).isSome
    return if assumed then some binders.size else none

/-- A hypothetical premise's binders are introduced, under their own names, and
the goal that remains asks the conclusion. -/
def introHypothetical? (goal : MVarId) : MetaM (Option (Array FVarId × MVarId)) :=
  goal.withContext do
    let some count ← hypotheticalBinders? (← instantiateMVars (← goal.getType)) | return none
    let (introduced, inner) ← goal.introNP count
    return some (introduced, inner)

/-- The assumptions in scope at a goal, as a line a refusal appends; empty when
there are none. -/
def scopeLine (goal : MVarId) : MetaM MessageData := goal.withContext do
  let found ← assumptions
  if found.isEmpty then return m!""
  let lines ← found.mapM fun declaration => do
    addMessageContext
      m!"`{declaration.userName.eraseMacroScopes}` : {← instantiateMVars declaration.type}"
  return m!"\nassumptions in scope:{indentD (MessageData.joinSep lines.toList "\n")}"

end RePPL.Inference.Derive.Assume

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
