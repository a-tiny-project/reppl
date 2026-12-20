module

public meta import RePPL.Meta.Kernel
public meta import Lean.Meta.AppBuilder
public meta import Lean.Elab.Tactic.BuiltinTactic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public meta section

set_option autoImplicit false

namespace RePPL.Meta.Kernel

open Lean Elab Meta Tactic

def fillEquation (build : Expr → (Expr → Expr) → MetaM (Expr × Expr)) : TacticM Unit := do
  liftMetaTactic fun goal => goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let (``Subtype, #[_, predicate]) := type.getAppFnArgs | throwError "expected a checked result"
    let .lam _ _ body _ := predicate | throwError "expected a result equation"
    let some (_, computation, _) := body.eq? | throwError "expected a result equation"
    let (value, proof) ← build computation body.instantiate1
    goal.assign (← mkAppOptM ``Subtype.mk #[none, some predicate, some value, some proof])
    return []

end RePPL.Meta.Kernel

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
