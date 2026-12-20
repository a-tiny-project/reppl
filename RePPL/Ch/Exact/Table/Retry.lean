module

public import RePPL.Ch.Exact.Table.IntegralBind
meta import Trust.Claim

@[expose] public section

/-! # The table of a bounded retry

`count` independent attempts, each drawn from one table of outcomes, end at the
first acceptance or reject `count` times in a row. `retryWithin` answers the
first acceptance or a left unit for exhaustion. `acceptedWithin` keeps only the
accepted part, a sub-probability over the payload whose missing mass is the
mass of the exhausted outcome, and `integral_retryWithin` says the two agree on
everything that vanishes on exhaustion. Both are functions of the outcome table
alone, so any reader of a bounded retry with tabular outcomes reads them here.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Probability.Real

namespace Table

/-- The accepted part of `count` independent attempts, each drawn from
`outcomes`: a rejection gives way to the next attempt, an acceptance ends with
its payload, and `count` rejections in a row carry no mass at all. -/
def _root_.RePPL.Ch.Exact.Table.acceptedWithin {rejected accepted : Type}
    (outcomes : Exact.Table (Sum rejected accepted)) : Nat → Exact.Table accepted
  | 0 => 0
  | count + 1 =>
      outcomes.bind fun
        | .inl _ => acceptedWithin outcomes count
        | .inr value => Exact.Table.dirac value

/-- `count` independent attempts drawn from `outcomes`, answering the first
acceptance, or a left unit when all of them reject. -/
def _root_.RePPL.Ch.Exact.Table.retryWithin {accepted : Type}
    (outcomes : Exact.Table (Sum Unit accepted)) : Nat → Exact.Table (Sum Unit accepted)
  | 0 => Exact.Table.dirac (.inl ())
  | count + 1 =>
      outcomes.bind fun
        | .inl _ => retryWithin outcomes count
        | .inr value => Exact.Table.dirac (.inr value)

/-- The accepted part of a retry is `acceptedWithin`: integrating anything that
vanishes on the exhausted outcome against the retry integrates its payload
against the accepted part. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.integral_retryWithin {accepted : Type}
    (outcomes : Exact.Table (Sum Unit accepted)) (integrand : accepted → Exact.Term.NNTerm)
    (count : Nat) :
    ((Exact.Table.retryWithin outcomes count).integral
        (Sum.elim (fun _ => Exact.Term.NNTerm.zero) integrand)).denote =
      ((Exact.Table.acceptedWithin outcomes count).integral integrand).denote := by
  induction count with
  | zero =>
      rw [Exact.Table.retryWithin, Exact.Table.acceptedWithin, Exact.Table.integral_dirac,
        Exact.Table.integral_zero]
      exact Exact.Term.NNTerm.denote_zero
  | succ count induction =>
      rw [Exact.Table.retryWithin, Exact.Table.acceptedWithin, Exact.Table.integral_bind,
        Exact.Table.integral_bind]
      refine Exact.Table.integral_congr _ fun row _ => ?_
      cases row.1 with
      | inl _ => exact induction
      | inr value => rw [Exact.Table.integral_dirac, Exact.Table.integral_dirac]; rfl

end Table

end RePPL.Ch.Finite
