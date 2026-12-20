module

public import RePPL.Inference.Derive.Trace.Evidence

@[expose] public section

/-! The refutations of the `derive` runs in progress, which `RePPL.Inference.Derive.Trace`
records outside `saveState`. `RePPL.Inference.Derive.Trace` imports this module as `meta`, so
every module that can run `derive` runs these references' initializers. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Trace.Runs

open Lean

/-- How each `derive` run in progress records a refutation, under the run's
number. The number is carried in the run's options, so a step that runs as a
tactic, out of reach of the run's state, records into the run that took it.
Only the runs in progress are held, a few at most. -/
initialize evidenceRecorders : IO.Ref (Array (Nat × (Evidence.Record → BaseIO Unit))) ←
  IO.mkRef #[]
initialize refutationRunCount : IO.Ref Nat ← IO.mkRef 0

end RePPL.Inference.Derive.Trace.Runs
