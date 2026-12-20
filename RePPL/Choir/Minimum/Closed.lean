module

public import RePPL.Api
public import RePPL.Choir.Minimum
public meta import RePPL.Meta.Kernel.Result
public meta import Lean.Meta.Transform
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir

open Lean Meta Elab Tactic RePPL.Meta.Kernel

private meta def resolveResult (action openMessage : String) (read : Expr → MetaM Expr) :
    TacticM Unit :=
  fillEquation fun computation statement => do
    let result ← if computation.hasFVar then zetaReduce computation else pure computation
    if result.hasFVar || result.hasMVar then throwError "{openMessage}"
    let some outer ← kernelWhnf? result | throwError "could not reduce the {action}"
    if let (``Except.error, #[_, _, failure]) := outer.getAppFnArgs then
      let reason := (← kernelWhnf? failure).getD failure
      if let (``Prod.mk, #[_, _, label, message]) := reason.getAppFnArgs then
        let label := (← kernelWhnf? label).getD label
        let message := (← kernelWhnf? message).getD message
        if let .lit (.strVal text) := message then
          throwError "{action} failed for {label}\n{text}"
      if let .lit (.strVal text) := reason then throwError "{action} failed\n{text}"
      throwError "{action} failed{indentExpr reason}"
    let (``Except.ok, #[_, _, data]) := outer.getAppFnArgs
      | throwError "could not reduce the {action}"
    let value ← read data
    let equation := statement value
    let closed ← if equation.hasFVar then zetaReduce equation else pure equation
    return (value, ← kernelEquation closed)

meta def resolveMeasurements (openMessage : String) : TacticM Unit :=
  resolveResult "measurement" openMessage kernelNormal

meta def resolveChoice : TacticM Unit :=
  resolveResult "selection"
    "winner needs a closed selection. Supply the inputs or inspect the result at runtime" fun option => do
    let some inner ← kernelWhnf? option | throwError "could not read the selection"
    if inner.isAppOf ``Option.none then throwError "cannot select from an empty list of candidates"
    let (``Option.some, #[_, entry]) := inner.getAppFnArgs
      | throwError "could not read the selected candidate"
    return (← kernelWhnf? entry).getD entry

variable {ε α : Type}

/-- Take the winner of a closed selection during elaboration. For example,
`(Choir.winner (chooseByMoments plans loss)).2` is the selected answer.
Lean checks the result by reduction. The equation `winner_spec` records
which entry was selected. An empty search or a failed measurement reports
an error at the call. For a search with runtime inputs, handle its result
directly. -/
@[api extending, macro_inline] def winner (result : Except ε (Option α))
    (found : {entry // result = .ok (some entry)} := by run_tac RePPL.Choir.resolveChoice) :
    α := found.val

theorem winner_spec {result : Except ε (Option α)}
    {found : {entry // result = .ok (some entry)}} :
    result = .ok (some (winner result found)) :=
  found.property

end RePPL.Choir

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
