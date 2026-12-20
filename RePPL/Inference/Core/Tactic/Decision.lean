module

public import RePPL.Inference.Core.Tactic.LoadFault
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.AddDecl
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.AddDecl
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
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

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.Decision

open Lean Elab Tactic Meta

initialize registerTraceClass `reppl.decision

def scalarHeads : Array Name :=
  #[``OfNat.ofNat, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg,
    ``Inv.inv, ``Nat.succ, ``Nat.zero, ``Bool.true, ``Bool.false]

def structuralHeads : Array Name :=
  #[`RePPL.Ch.Meaning.FirstOrder.Buildable.Buildable,
    `RePPL.Ch.Meaning.FirstOrder.Buildable.buildable, `RePPL.Ch.Syntax.FirstOrder,
    `RePPL.Ch.Exact.Check.functional]

def syntaxConstants : Array Name :=
  #[`RePPL.Ch.Syntax.Binding.Renaming.weaken, `RePPL.Ch.Syntax.Binding.Renaming.lift,
    `RePPL.Ch.Syntax.Type.Ty, `RePPL.Ch.Syntax.Core.Ctx, `RePPL.Ch.Syntax.Core.Var,
    `RePPL.Ch.Syntax.Binding.Renaming, `RePPL.Ch.Syntax.Type.Grade, ``List, ``Sigma, ``PSigma, ``Eq]

def syntaxConstant (environment : Environment) (name : Name) : Bool :=
  environment.isConstructor name || syntaxConstants.contains name

def decisionHeartbeats : Nat := 200

def withProofConstructionCap {α : Type} (k : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  withOptions
      (fun options => maxHeartbeats.set (Elab.async.set options false) decisionHeartbeats) <|
    withTheReader Core.Context
      (fun context =>
        { context with initHeartbeats := start, maxHeartbeats := decisionHeartbeats * 1000 })
      k

def withDecisionCap {α : Type} (k : TacticM α) : TacticM α := do
  tryCatchRuntimeEx (withProofConstructionCap k) fun error => do
    let timeout :=
      error.isMaxHeartbeat || (← error.toMessageData.toString).contains "deterministic timeout"
    unless timeout do throw error
    throwError (MessageData.tagged Core.Tactic.LoadFault.decisionRefusalTag m!"derive: deciding this closed proposition \
        ran past {decisionHeartbeats} thousand heartbeats, though its syntax should bound it; \
        supply a proof")

def scalarBound : Nat := 2 ^ 64

def decisionNodes : Nat := 256

partial def boundedScalar (expression : Expr) (budget : Nat) : MetaM (Option Nat) := do
  if budget == 0 then return none
  match expression with
  | .lit (.natVal value) => return if value < scalarBound then some (budget - 1) else none
  | .mdata _ inner => boundedScalar inner budget
  | _ =>
      let some head := expression.getAppFn.constName? | return none
      unless scalarHeads.contains head do
        return none
      let mut left := budget - 1
      let info ← getFunInfo expression.getAppFn
      for argument in expression.getAppArgs, index in [0:expression.getAppNumArgs] do
        let explicit := (info.paramInfo[index]?.map (·.binderInfo.isExplicit)).getD true
        unless explicit do
          continue
        let some rest ← boundedScalar argument left | return none
        left := rest
      return some left

partial def boundedDecision (proposition : Expr) : MetaM Bool := do
  let proposition ← instantiateMVars proposition
  if proposition.hasFVar || proposition.hasExprMVar then return false
  match proposition.getAppFnArgs with
  | (``True, #[]) => return true
  | (``Not, #[inner]) => boundedDecision inner
  | (``And, #[left, right]) => return (← boundedDecision left) && (← boundedDecision right)
  | (``LT.lt, #[_, _, left, right]) | (``LE.le, #[_, _, left, right])
  | (``GT.gt, #[_, _, left, right]) | (``GE.ge, #[_, _, left, right])
  | (``Ne, #[_, left, right]) => scalars left right
  | (``Eq, #[_, left, right]) =>
      if let some head := left.getAppFn.constName? then
        if structuralHeads.contains head then
          return (← boundedScalar right decisionNodes).isSome || right.isConst
      let environment ← getEnv
      let foreign := proposition.getUsedConstants.filter (!syntaxConstant environment ·)
      if foreign.isEmpty then return true
      trace[reppl.decision] "not an equation of syntax: it names {foreign.toList}"
      scalars left right
  | (head, _) => return structuralHeads.contains head
where
  scalars (left right : Expr) : MetaM Bool := do
    let some rest ← boundedScalar left decisionNodes | return false
    return (← boundedScalar right rest).isSome

def decideByKernel (proposition : Expr) : TacticM Expr := do
  let proof ← mkFreshExprSyntheticOpaqueMVar proposition
  let left ← withDecisionCap <|
    Lean.Elab.Tactic.run proof.mvarId! (evalTactic (← `(tactic| decide +kernel)))
  unless left.isEmpty do throwError "derive: kernel reduction leaves{indentExpr proposition}"
  instantiateMVars proof

end RePPL.Inference.Core.Tactic.Decision

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
