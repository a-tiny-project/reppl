module

public import Lean.Meta.Basic
public import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Registry.Provenance

open Lean Meta

def deliveredBody? (phrase : Expr) : MetaM (Option Expr) := do
  let .const head _ := phrase | return none
  let env ← getEnv
  let entries := match env.getModuleIdxFor? head with
    | some i => deliveredTerms.getModuleEntries env i
    | none => deliveredTerms.getState env
  let some (_, source) := entries.find? (·.1 == head) | return none
  if source.hasMVar || source.hasFVar || source.hasLooseBVars ||
      source.getUsedConstants.contains head then return none
  unless ← ofExceptKernelException (Kernel.isDefEq env (← getLCtx) phrase source) do return none
  return some source

end RePPL.Ch.Registry.Provenance

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
