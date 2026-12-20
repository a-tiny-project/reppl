module

public import Probability.QuasiBorel.Domain.Powerdomain.Operations

/-!
# Fixed points of the statistical powerdomain

`State ⇒ T Result` is pointed by the constant zero functional
(`pointedExponential State (powerdomain Result) (pointed Result)`), so every
continuous body on it has a least fixed point, `Predomain.fix`, with the general
unfolding, least-prefixed-point and induction laws of `Predomain`. Read through
a test, the fixed point is the supremum of the iterates from zero.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)

universe v w

variable {State : Predomain.{0, v} realSource} {Result : Predomain.{0, w} realSource}

/-- Read through a test, the least fixed point on `State ⇒ T Result` is the
supremum of the iterates from zero. -/
theorem functional_fix
    (body : Hom (Predomain.exponential State (Predomain.powerdomain Result))
      (Predomain.exponential State (Predomain.powerdomain Result)))
    (state : State.space.Carrier) (test : Hom Result Predomain.weight) :
    functional ((Predomain.fix (Predomain.exponential State (Predomain.powerdomain Result))
        (Predomain.pointedExponential State (Predomain.powerdomain Result) (pointed Result))
        body).val.toFun state) test =
      ENNReal.iSup (fun stage => functional
        ((Nat.repeat (fun candidate => body candidate) stage
          (Hom.constant State (Predomain.powerdomain Result) (zero Result))).val.toFun state) test) := by
  have same : ∀ stage,
      (Predomain.pointedExponential State (Predomain.powerdomain Result) (pointed Result)).iterate
        body.val.toFun stage =
      Nat.repeat (fun candidate => body candidate) stage
        (Hom.constant State (Predomain.powerdomain Result) (zero Result)) := by
    intro stage
    induction stage with
    | zero => rfl
    | succ stage previous =>
        show body _ = body _
        rw [previous]
  rw [Predomain.fix_apply]
  exact congrArg ENNReal.iSup (funext (fun stage =>
    congrArg (fun candidate : (Predomain.exponential State (Predomain.powerdomain Result)).space.Carrier =>
      functional (candidate.val.toFun state) test) (same stage)))

end

end Probability.QuasiBorel.Domain.Powerdomain
