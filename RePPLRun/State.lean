module

public import RePPLRun.Candidate

@[expose] public section

/-! The state `#run` keeps between commands: the clock its timings count from,
and the executors a process's imports register. `RePPLRun` imports this module
as `meta`, so every module that can run `#run` or `#run_clock` runs these
references' initializers. -/

set_option autoImplicit false

open Lean Elab Command

namespace RePPLRun.State

initialize runClock : IO.Ref (Option Nat) ← IO.mkRef none

/-- What an executor reports of a candidate it ran: a clause for the
provisional message, such as `1000 calls ran`, and its timing lines. -/
structure Execution where
  summary : String
  timing : Array String

/-- Something that executes a candidate's written module, given the clock's
start. It throws, with a message naming the run, when the module does not
compile or a call fails. -/
structure Executor where
  execute : Candidate → (clock : Nat) → CommandElabM Execution

/- An executor enters the registry only through `registerExecutor`. -/
initialize executorRegistry : IO.Ref (Array (Name × Executor)) ← IO.mkRef #[]

end RePPLRun.State
