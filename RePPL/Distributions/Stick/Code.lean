module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Meaning.Safe.Build
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Fix.StateLoop
open Probability

ch def outcome (sticks : ℕ → ℝ>0) (i : ℕ) (u : 𝕀) ⊢ ℕ ⊕ ℕ :=
  if toReal u < toReal (sticks i) then inr i else inl (i + 1)

ch def step (sticks : ℕ → ℝ>0) (i : ℕ) ⊢ Prob (ℕ ⊕ ℕ) := do
  let u ← uniform
  return outcome

/-- Samples a cluster index `0, 1, 2, ...` from a stick-breaking process
(such as a Dirichlet Process or Pitman-Yor Process) given a stream of
stick-breaking proportions `sticks : ℕ → ℝ>0`.

Recursively flips a coin at each index `i` with stopping probability `sticks i`
until stopping and returning that index, forming an s-finite measure program
(`Code [.arrow .nat (.real .positive)] .sfin .nat`). -/
def search : Code [.arrow .nat (.real .positive)] .sfin .nat :=
  ch% sticks ⊢ fix (0 : ℕ) fun index again => do
    let result ← step sticks index
    match result with
    | inl next => force (again next)
    | inr answer => lift (pure answer)

@[trust_claim] theorem outcome_safe : Safe outcome Measure.Set.univ :=
  Safe.build outcome trivial rfl

@[trust_claim] theorem step_safe : Safe step Measure.Set.univ :=
  Safe.build step (Syntax.FirstOrder.sum .nat .nat) rfl

@[trust_claim] theorem search_safe : Safe search Measure.Set.univ :=
  stateFix_safe (.nat 0) step (Safe.nat 0) (Invariant.anyState .nat Measure.Set.univ)
    Invariant.anyState_measurable (fun _ => trivial)
    (safe_restrict step (fun _ _ => trivial) step_safe)
    (Invariant.anyState_stays (safe_restrict step (fun _ _ => trivial) step_safe))

end RePPL.Distributions.Stick.Code
