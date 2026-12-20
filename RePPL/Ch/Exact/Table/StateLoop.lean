module

public import RePPL.Ch.Exact.Table.Bind
public import RePPL.Ch.Exact.Table.Retry
meta import Trust.Claim

@[expose] public section

/-! # The table of a bounded state loop

A state loop runs a step from its current state to a table of outcomes: a left
outcome is the next state and a right outcome is the answer. `stateWithin?`
runs it for at most `bound` steps and keeps the answers, so the missing mass is
the mass still looping when the bound runs out. An inner loop's exhaustion is a
sub-probability step, and it stays one: weights keep their terms and are never
normalized. The step is partial, and a refused step at any state the walk
reaches refuses the whole table. As `bindTable?` does, the walk reads only rows
of nonnull weight.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

namespace Table

/-- At most `bound` steps of a state loop from `current`: each left outcome
continues from its state and each right outcome answers, and the walk carries
no mass once the bound runs out. -/
def _root_.RePPL.Ch.Exact.Table.stateWithin? {state result : Type}
    (step : state → Option (Exact.Table (Sum state result))) :
    Nat → state → Option (Exact.Table result)
  | 0, _ => some 0
  | bound + 1, current =>
      (step current).bind fun table => Exact.Table.Bind.bindTable? table fun
        | .inl next => stateWithin? step bound next
        | .inr answer => some (Exact.Table.dirac answer)

end Table

end RePPL.Ch.Finite
