module

public import Lean.LocalContext

@[expose] public section

/-! The timeouts and normalize-readiness records of the `derive` runs in progress,
which `RePPL.Inference.Derive.Bracket` keeps outside `saveState`.
`RePPL.Inference.Derive.Bracket` imports this module as `meta`, so every module
that can run its commands or `derive` runs these references' initializers. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Bracket.Runs

open Lean

/-- A candidate that ran past its budget at a goal. The goal's type and context
are kept as they read then, because a branch that is later undone takes the
goal with it. -/
structure Timeout where
  goal : MVarId
  declaration : Name
  limit : Option Nat
  site : Expr
  context : LocalContext

/-- The timeouts of each `derive` run in progress. A run's number is carried in
its options, and its records in a reference, and neither is part of what
`saveState` saves, so a timeout inside a branch the run abandons is still
reported. -/
initialize timeoutRuns : IO.Ref (Std.HashMap Nat (IO.Ref (Array Timeout))) ← IO.mkRef {}
initialize timeoutRunCount : IO.Ref Nat ← IO.mkRef 0

initialize resourceTally : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}

/-- One `derive` run's normalize-readiness counts at the law, by counter, with
the declaration it ran in and the goals each route closed. -/
structure ReadinessRecord where
  declaration : Option Name := none
  counts : Std.HashMap Name Nat := {}
  closed : Array (MVarId × Name) := #[]
  deriving Inhabited

/-- The normalize-readiness record of each `derive` run in progress, under the
run's number, and the records of the runs that ended, in the order they ended.
Neither is part of what `saveState` saves, so a candidate that is undone, here
or by an enclosing branch, is still counted, and two runs never share a
record. -/
initialize readinessRuns : IO.Ref (Std.HashMap Nat ReadinessRecord) ← IO.mkRef {}
initialize readinessEnded : IO.Ref (Array ReadinessRecord) ← IO.mkRef #[]

end RePPL.Inference.Derive.Bracket.Runs
