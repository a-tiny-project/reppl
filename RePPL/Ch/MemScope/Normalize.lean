module
public meta import Lean.Elab.SyntheticMVars
import RePPL.Ch.Meaning.Safe.Tactic
public meta import Lean.Elab.Tactic.Basic

public import RePPL.Ch.MemScope.StateLoop
public import RePPL.Ch.Syntax.Binding.PartialRenaming
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.SyntheticMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.SyntheticMVars
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Normalize

open Lean Meta Elab Tactic

meta partial def sourceView (source : Expr) : MetaM Expr := do
  let reduced ← withTransparency .all (whnf source)
  if reduced.getAppFn.constName?.any (fun name => name.getPrefix == ``Syntax.Core.Phrase) then
    return reduced
  match ← withTransparency .all (unfoldDefinition? reduced) with
  | some unfolded => sourceView unfolded
  | none => return reduced

meta def proveLocal (type : Expr) (tactic : TSyntax `tactic) : TacticM Expr := do
  let saved ← getGoals
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  setGoals [proof.mvarId!]
  Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic
  Term.synthesizeSyntheticMVarsNoPostponing
  unless (← getGoals).isEmpty do
    throwError "memo_represent: local certificate left unresolved premises for {type}; goals {← (← getGoals).mapM fun goal => goal.getType}"
  let proof ← instantiateMVars proof
  if proof.hasSorry || proof.hasExprMVar then
    throwError "memo_represent: local certificate is incomplete"
  setGoals saved
  return proof

private meta def scopedSafe (source : Expr) : TacticM Expr := do
  let type ← withTransparency .all (whnf (← inferType source))
  let context := type.getAppArgs[0]!
  let env ← mkAppM ``Meaning.Space.Types.environment #[context]
  let carrier ← mkAppM ``Probability.QuasiBorel.Space.Carrier #[env]
  let region := mkLambda `point BinderInfo.default carrier (mkConst ``True)
  proveLocal (← mkAppM ``Meaning.Safe #[source, region]) (← `(tactic| safe))

def dropAgain {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (source : Syntax.Core.Code (state :: Syntax.Core.Code.stateAgain state result :: context) grade
      (.sum state result)) :
    Option (Syntax.Core.Code (state :: context) grade (.sum state result)) :=
  Syntax.Binding.PartialRenaming.renameOption source
    (Syntax.Binding.PartialRenaming.lift Syntax.Binding.PartialRenaming.dropping)

meta partial def normalizeScoped (source : Expr) : TacticM (Expr × Expr) := do
  let source ← sourceView source
  if source.isAppOf ``Syntax.Core.Phrase.promote then
    let child := source.getAppArgs.back!
    let (rewritten, proof) ← normalizeScoped child
    return (← mkAppM ``Syntax.Core.Phrase.promote #[rewritten], ← mkAppM ``Meaning.Rewrite.promote_congr_lawRefines #[proof])
  if source.isAppOf ``Syntax.Core.Phrase.fix then
    let args := source.getAppArgs
    let init := args[args.size - 2]!
    let body ← sourceView args.back!
    unless body.isAppOf ``Syntax.Core.Phrase.bind do
      throwError "mem_scope_refine: fix is not a state loop"
    let bodyArgs := body.getAppArgs
    let sourceStep := bodyArgs[bodyArgs.size - 2]!
    let dropped ← sourceView (← mkAppM ``dropAgain #[sourceStep])
    unless dropped.isAppOf ``Option.some do
      throwError "mem_scope_refine: step captures recursive continuation"
    let step := dropped.getAppArgs.back!
    let reconstructed ← mkAppM ``Syntax.Core.Code.stateFix #[init, step]
    unless ← withTransparency .all (isDefEq reconstructed source) do
      throwError "mem_scope_refine: fix has a non-state-loop continuation"
    let (rewritten, proof) ← normalizeScoped step
    let initSafe ← scopedSafe init
    let stepSafe ← scopedSafe step
    let proof ← mkAppM ``StateLoop.stateFix_congr_lawRefines
      #[init, step, rewritten, initSafe, stepSafe, proof]
    return (← mkAppM ``Syntax.Core.Code.stateFix #[init, rewritten], proof)
  unless source.isAppOf ``Syntax.Core.Phrase.bind do
    return (source, ← mkAppM ``Meaning.Rewrite.LawRefines.refl #[source])
  let args := source.getAppArgs
  let first := args[args.size - 2]!
  let body := args.back!
  let (first', firstProof) ← normalizeScoped first
  let (body', bodyProof) ← normalizeScoped body
  let initialProof ← mkAppM ``Meaning.Rewrite.bind_source_lawRefines #[body, firstProof]
  let suffix ← mkAppM ``Meaning.Rewrite.bind_congr_lawRefines #[first', bodyProof]
  let composed ← mkAppM ``Meaning.Rewrite.LawRefines.trans #[initialProof, suffix]
  if (← sourceView first').isAppOf ``Syntax.Core.Phrase.ret then
    let value := first'.getAppArgs.back!
    let valueProof ← mkAppM ``Meaning.Rewrite.LawRefines.refl #[value]
    let substituted ← mkAppM ``Syntax.Core.Phrase.instantiate #[body', value]
    let localProof ← mkAppM ``Meaning.Rewrite.ret_bind_lawRefines #[valueProof, body']
    let (target, tailProof) ← normalizeScoped substituted
    return (target, ← mkAppM ``Meaning.Rewrite.LawRefines.trans #[composed,
      ← mkAppM ``Meaning.Rewrite.LawRefines.trans #[localProof, tailProof]])
  return (← mkAppM ``Syntax.Core.Phrase.bind #[first', body'], composed)

elab "mem_scope_refine" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``Meaning.Rewrite.LawRefines do
    throwError "mem_scope_refine: expected a source refinement"
  let args := target.getAppArgs
  let (_, proof) ← normalizeScoped args[args.size - 2]!
  unless ← withTransparency .all (isDefEq (← inferType proof) target) do
    throwError "mem_scope_refine: requested normal form differs"
  if proof.hasSorry || proof.hasExprMVar then
    throwError "mem_scope_refine: incomplete certificate"
  goal.assign proof
  replaceMainGoal []

end RePPL.Ch.MemScope.Normalize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
