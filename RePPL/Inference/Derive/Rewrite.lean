module

public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Core.Decompose.Select
public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Exact.Plan.Rewrite
meta import RePPL.Inference.Density.Registry
meta import RePPL.Inference.Core.Decompose.Select
meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Derive

open Lean Elab Tactic Meta

def rewriteDischarger (rewrite : Core.Decompose.Registry.LawRewrite) : TacticM Syntax := do
  if let some written := rewrite.discharger then return written
  match Parser.runParserCategory (← getEnv) `tactic "safe" with
  | .ok tactic => return tactic
  | .error error => throwError "derive: the discharger `safe` does not parse: {error}"

def rewritePremiseNote (premise : MVarId) (reason : MessageData) : MetaM MessageData :=
  premise.withContext do
    let role := match ← premise.getTag with
      | .str _ role => Name.mkSimple role
      | tag => tag
    let type ← addMessageContext m!"{← instantiateMVars (← premise.getType)}"
    return m!"its premise `{role}` is open:{indentD type}\n{reason}"

def refusalNote (evaluated : Expr) : MetaM MessageData := do
  unless evaluated.isAppOfArity ``Except.error 3 do
    return m!"its computation gives{indentExpr evaluated}"
  let whnfK (term : Expr) : MetaM Expr := do
    ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)
  let refusal ← whnfK (evaluated.getArg! 2)
  if let .lit (.strVal text) := refusal then
    return m!"its computation refused: {text}"
  let arguments ← refusal.getAppArgs.mapM whnfK
  return m!"its computation refused:{indentExpr (mkAppN refusal.getAppFn arguments)}"

def closeRewritePremise (premise : MVarId) (tactic : Syntax) (role : String) :
    TacticM (Option MessageData) := do
  let saved ← getGoals
  try
    setGoals [premise]
    try evalTactic tactic
    catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
      if error.isRuntime then throw error
      return some (← rewritePremiseNote premise m!"the {role} `{tactic}` failed: {error.toMessageData}")
    let left ← getUnsolvedGoals
    unless left.isEmpty do
      return some (← rewritePremiseNote premise m!"the {role} `{tactic}` left {left.length} goals")
    return none
  finally setGoals saved

def rewriteProof? (rewrite : Core.Decompose.Registry.LawRewrite) (program : Expr) :
    TacticM (Except (Option MessageData) (Expr × Expr)) := do
  let head ← mkConstWithFreshMVarLevels rewrite.declaration
  let (arguments, _, conclusion) ← forallMetaTelescope (← inferType head)
  let conclusion ← whnfR conclusion
  unless conclusion.isAppOfArity `RePPL.Ch.Meaning.Rewrite.LawRefines 4 do return .error none
  unless ← isDefEq (conclusion.getArg! 2) program do return .error none
  let rewritten := conclusion.getArg! 3
  let some premise := arguments[rewrite.producing]? | return .error none
  match rewrite.compiler with
  | some compiler =>
      if let some note ← closeRewritePremise premise.mvarId! compiler "compiler" then
        return .error (some note)
  | none =>
      let type ← whnfR (← instantiateMVars (← inferType premise))
      let computation ← instantiateMVars (type.getArg! 1)
      if computation.hasExprMVar then
        return .error (some (← rewritePremiseNote premise.mvarId!
          m!"its computation is not determined by the program"))
      let evaluated ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) computation)
      unless evaluated.isAppOfArity ``Except.ok 3 do
        return .error (some (← rewritePremiseNote premise.mvarId! (← refusalNote evaluated)))
      unless ← isDefEq rewritten (← Core.Decompose.Select.phraseForm (evaluated.getArg! 2)) do
        return .error none
      premise.mvarId!.assignChecked (← mkEqRefl computation)
  let discharger ← rewriteDischarger rewrite
  for argument in arguments do
    let side := argument.mvarId!
    if ← side.isAssigned then continue
    unless ← isProp (← side.getType) do
      return .error (some (← rewritePremiseNote side m!"the program does not determine it"))
    if let some note ← closeRewritePremise side discharger "discharger" then
      return .error (some note)
  let proof ← instantiateMVars (mkAppN head arguments)
  if proof.hasExprMVar then return .error none
  return .ok (proof, ← instantiateMVars rewritten)

def deliveryRewriteSource? (site : Expr) : MetaM (Option (Expr × Expr × Name)) := do
  if let some (program, safe) ← Density.Registry.lawDeliverySource? site then
    return some (program, safe, ``Exact.Delivery.ofLawRefines)
  let site ← whnfR (← instantiateMVars site)
  let some head := site.getAppFn.constName? | return none
  let transport ← match head with
    | ``Exact.Plan.Deliverable => pure ``Exact.Plan.Deliverable.ofLawRefines
    | ``Exact.Plan.DeliverableAt => pure ``Exact.Plan.DeliverableAt.ofLawRefines
    | _ => return none
  let some kernel ← Ch.Registry.Arguments.argumentNamed? head `target site | return none
  let some semantic ← Density.Registry.semanticHead? kernel | return none
  let some reading := semantic.interpretation? | return none
  unless semantic.kernel do return none
  return some (semantic.program, reading, transport)

def orderedRewrites (rewrites : Array Core.Decompose.Registry.LawRewrite) :
    Array Core.Decompose.Registry.LawRewrite := Id.run do
  let kinds := rewrites.foldl (init := #[]) fun found rewrite =>
    if found.contains rewrite.kind then found else found.push rewrite.kind
  return kinds.flatMap fun kind =>
    let matching := rewrites.filter (·.kind == kind)
    let priorities := matching.foldl (init := #[]) fun found rewrite =>
      if found.contains rewrite.priority then found else found.push rewrite.priority
    (priorities.qsort (· > ·)).flatMap fun priority => matching.filter (·.priority == priority)

def rewriteProgress? (rewrite : Core.Decompose.Registry.LawRewrite) (program rewritten : Expr) :
    MetaM (Option MessageData) := do
  match rewrite.construct with
  | some construct =>
      unless (← Core.Decompose.Select.mentionedConstructs #[construct] rewritten).isEmpty do
        return some m!"its rewritten program still has `{construct}`"
  | none =>
      let program ← instantiateMVars program
      if rewritten == program || rewritten == (← Core.Decompose.Select.phraseForm program) then
        return some m!"its rewritten program is the program itself"
  return none

end RePPL.Inference.Derive

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
