module

public import Lean.Elab.Tactic.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.CoreM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.CoreM
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The trace nodes of a `derive` run. The modules that run a part of one
import this module as `meta`, so every module that can run `derive` registers
the class. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive

open Lean Elab Tactic

initialize registerTraceClass `RePPL.derive.strategy

/-- Run one part of a `derive` run as a trace node of the class
`RePPL.derive.strategy`: a strategy `deriveGoals` tries at a goal, a branch of
`deriveStep`, or a step inside either, named under its parent
(`select.allowed`, `continuous.safeGoal`). A node states its part's name and
the heartbeats, in thousands, of the part with what it runs beneath it,
premises' derivations included; they repeat exactly. Under `trace.profiler`
the nodes give each part's time as well. -/
def timedStrategy {α : Type} (name : Name) (x : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  withTraceNode `RePPL.derive.strategy
    (fun _ => return m!"{name}: {((← IO.getNumHeartbeats) - start) / 1000}") x

end RePPL.Inference.Derive

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
