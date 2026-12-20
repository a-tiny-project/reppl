module

import RePPL.Inference.ADEV.Plan
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Replace
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Reading a built node's generated program off its record.

A premise `derive` leaves about a bind, such as its integrability, reads the
generated program through `Built.generated` of each node's record, the plan's
reconstruction at the premise `derive` supplied. Elaboration-time reduction of
such a record unfolds the node's plan, and a categorical call's score plan
exhausts the heartbeat budget there, while the kernel reduces it with a small
part of it.

`expose_generated` reads each record's generated program by the kernel's
reduction, so that a bind's generated program reads as the bind of its
source's and its continuation's, and a law about it can match on that shape.
Every node is offered as a cut (`Plan`), so a node whose premise is the cut's
alternative is that alternative, the `Built` a registered summary supplied,
and its plan is never unfolded. The goal changes by unfolding alone, and the
kernel checks each step where it reduces. Premises are never entered.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Expose

open Lean Meta Elab Tactic

/-- A term's weak head normal form by the kernel's reduction. -/
meta def kernelHead (expression : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) expression)

/-- A built node reduced to its record. A node whose premise is the cut's
alternative is that alternative, so its plan is never unfolded. A pair of
plans is projected, and every other node reduces by the kernel. -/
meta partial def builtRecord (record : Expr) : MetaM Expr := do
  let record := record.consumeMData.headBeta
  if record.isAppOfArity ``RePPL.Refinement.reconstruct 3 then
    let plan := (record.getArg! 1).consumeMData.headBeta
    if plan.isAppOfArity ``Plan.adevBuild 7 then
      let premise ← kernelHead (record.getArg! 2)
      if premise.isAppOfArity ``PSum.inl 3 then return (← builtRecord (premise.getArg! 2))
  let projected? : Option (Expr × Nat) := match record with
    | .proj ``PSigma index pair | .proj ``Prod index pair | .proj ``PProd index pair =>
        some (pair, index)
    | _ =>
        if record.isAppOfArity ``PSigma.fst 3 ||
            record.isAppOfArity ``Prod.fst 3 ||
            record.isAppOfArity ``PProd.fst 3 then
          some (record.appArg!, 0)
        else if record.isAppOfArity ``PSigma.snd 3 ||
            record.isAppOfArity ``Prod.snd 3 ||
            record.isAppOfArity ``PProd.snd 3 then
          some (record.appArg!, 1)
        else none
  if let some (pair, index) := projected? then
    let pair ← kernelHead pair
    if pair.isAppOfArity ``PSigma.mk 4 ||
        pair.isAppOfArity ``Prod.mk 4 ||
        pair.isAppOfArity ``PProd.mk 4 then
      return (← builtRecord (pair.getArg! (2 + index)))
  kernelHead record

/-- Read each built node's generated program off its record, so that each
bind's generated program reads as the bind of its source's and its
continuation's. -/
elab "expose_generated" : tactic => liftMetaTactic1 fun goal => do
  let some info ← getProjectionFnInfo? ``Plan.Built.generated
    | throwError "`Built.generated` is not a projection"
  let expose (record original : Expr) : MetaM TransformStep := do
    let reduced ← builtRecord record
    unless reduced.isAppOfArity ``Plan.Built.mk (info.numParams + 3) do
      return .done original
    let generated := reduced.getArg! (info.numParams + info.i)
    if generated.isAppOf ``Code.Generated.bind then
      return .visit generated
    return .done generated
  let target ← instantiateMVars (← goal.getType)
  let exposed ← Meta.transform target (pre := fun expression => do
    match expression with
    | .proj ``Plan.Built index record =>
        if index == info.i then expose record expression else return .continue
    | _ =>
        if expression.isAppOfArity ``RePPL.Refinement.reconstruct 3 then
          return .done expression
        if expression.isAppOfArity ``Plan.Built.generated (info.numParams + 1) then
          expose expression.appArg! expression
        else return .continue)
  return some (← goal.replaceTargetDefEq exposed)

end RePPL.Inference.ADEV.Expose

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
