module

public import RePPLRun.Candidate

@[expose] public section

/-! # State shared by consecutive runs

`#run_clock` records a starting time and `#run` looks up the executors
registered by imported modules. The meta import in `RePPLRun` initializes both
references before either command runs. -/

set_option autoImplicit false

open Lean Elab Command

namespace RePPLRun.State

initialize runClock : IO.Ref (Option Nat) ← IO.mkRef none

/-- The executor's contribution to the provisional report, e.g. `1000 calls
ran`, and the timing measurements for that run. -/
structure Execution where
  summary : String
  timing : Array String

/-- Compile and execute the candidate's written program. The start time is in
nanoseconds. Report a compilation or execution failure by throwing an error
that names the run. -/
structure Executor where
  execute : Candidate → (clock : Nat) → CommandElabM Execution

initialize executorRegistry : IO.Ref (Array (Name × Executor)) ← IO.mkRef #[]

end RePPLRun.State
