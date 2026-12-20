module

public meta import Lean.Elab.Tactic.Basic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic

meta def withOutput (goal : MVarId) (target : Expr) (build : MVarId → TacticM (List MVarId))
    (finish : Expr → MetaM Expr := pure) : TacticM (List MVarId) := do
  let .app _ out := target | return ← build goal
  unless out.isMVar do return ← build goal
  let built ← mkFreshExprMVar (← inferType out)
  let inner ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! built)
  let open_ ← build inner.mvarId!
  out.mvarId!.assign (← finish (← instantiateMVars built))
  goal.assign inner
  return open_

end RePPL.Inference.Memo.Compile
