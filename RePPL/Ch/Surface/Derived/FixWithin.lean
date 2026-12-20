module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Code

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}

@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.unrolled
    (body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin
      result) : Nat → Syntax.Core.Val context (.arrow state (.thunk .sfin result))
  | 0 => ch% fun state => thunk fail
  | fuel + 1 =>
      ch% (fun (recurse : state → Thunk (Measure result)) (current : state) => thunk body) (unrolled body fuel)

/-- Unroll a stateful recursive model (`fix`) for at most `fuel` steps,
terminating with zero mass (`fail`) if the recursion does not finish within the
step budget.

Used as a finite approximant to `Code.fix` in proofs and bounded executions,
returning `Code context .sfin result`. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.fixWithin (fuel : Nat)
    (init : Syntax.Core.Val context state)
    (body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin
      result) : Syntax.Core.Code context .sfin result :=
  ch% force ((Syntax.Core.Code.unrolled body fuel) init)

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Code.fixWithin_size (fuel : Nat)
    (init : Syntax.Core.Val context state)
    (body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin
      result) :
    (Syntax.Core.Code.fixWithin fuel init body).size = fuel * (body.size + 4) + init.size + 5 := by
  suffices unrolledSize : ∀ fuel, (Syntax.Core.Code.unrolled body fuel).size = fuel * (body.size + 4) + 3 by
    simp only [Syntax.Core.Code.fixWithin, Syntax.Core.Phrase.size, unrolledSize]
    omega
  intro fuel
  induction fuel with
  | zero => simp [Syntax.Core.Code.unrolled, Syntax.Core.Phrase.size]
  | succ fuel induction =>
      simp only [Syntax.Core.Code.unrolled, Syntax.Core.Phrase.size, induction, Nat.succ_mul]
      omega

end RePPL.Ch.Code
