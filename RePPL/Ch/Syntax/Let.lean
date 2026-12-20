module

public import RePPL.Ch.Syntax.Core

@[expose] public section

/-! # The copy budget of a let

A let is a bind of a returned value, `bind (ret v) k`, and substituting it puts
`v` for every use of `k`'s binder. `letBudgetFits` decides whether that copying
stays within `letCopyBudget` nodes beyond one copy of the value: a value of at
most one node, a binder used at most once, or `size v * (uses - 1)` within the
budget. It is the one decision every substitution of a let reads, at the counts
its reader takes: `derive`'s reports and ADEV's fold at `Trace.letCost`, and the
precheck of a rule at a let (`Decompose.Precheck.letFits`) on syntax. It is a
policy on the cost of a plan, and no law asks it. -/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Let

/-- Whether the statement consists entirely of returns, lifts and binds. -/
def onlyReturns {context : Core.Ctx} {judgment : Core.Judgment} : Core.Phrase context judgment → Bool
  | .ret _ => true
  | .lift inner => onlyReturns inner
  | .bind first second => onlyReturns first && onlyReturns second
  | _ => false

/-- The nodes a let's substitution may add beyond one copy of its value. -/
def letCopyBudget : Nat := 32

/-- Whether a value of `size` nodes, put for a binder used `uses` times, stays
within the budget. -/
def letBudgetFits (size uses : Nat) : Bool :=
  size ≤ 1 || uses ≤ 1 || size * (uses - 1) ≤ letCopyBudget

end RePPL.Ch.Syntax.Let
