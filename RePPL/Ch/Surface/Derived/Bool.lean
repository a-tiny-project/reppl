module
meta import Trust.Claim

public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface.Core
public import RePPL.Ch.Syntax

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

/-- A transparent threshold program. Uniform remains the only random primitive. -/
def Syntax.Core.Code.flip {context : Ctx} (threshold : Type.Domain.RatIn .unitInterval) :
    Code context .prob .bool :=
  ch% do
    let value ← uniform
    return value < threshold

@[trust_claim] theorem Syntax.Core.Code.flip_expands {context : Ctx}
    (threshold : Type.Domain.RatIn .unitInterval) :
    Syntax.Core.Code.flip (context := context) threshold =
      Syntax.Core.Code.bind Uniform
        (Syntax.Core.Code.ret (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head)
          (Syntax.Core.Val.rat .unitInterval threshold))) :=
  rfl

@[trust_claim] theorem Syntax.Core.Runnable.flip (context : Ctx)
    (threshold : Type.Domain.RatIn .unitInterval) :
    Runnable (Syntax.Core.Code.flip (context := context) threshold) :=
  rfl

/-- Boolean control uses the value conditional and the canonical sum eliminator. -/
def Syntax.Core.Code.ite {context : Ctx} {grade : Type.Grade} {result : Type.Ty}
    (condition : Val context .bool) (onTrue onFalse : Code context grade result) :
    Code context grade result :=
  ch% if condition then onTrue else onFalse

open Syntax.Core

@[trust_claim] theorem Syntax.Core.Val.admitted_boolCases {context : Ctx} {result : Type.Ty}
    (condition : Val context .bool) (onTrue onFalse : Val context result) :
    (ch% match condition with | true => onTrue | false => onFalse : Val context result).admitted =
      (Val.ite condition onTrue onFalse).admitted := by
  simp only [Phrase.admitted, Type.Ty.total, Bool.and_true, Phrase.weaken, Phrase.admitted_rename]

@[trust_claim] theorem Syntax.Core.Val.eval_boolCases (base : Base) {context : Ctx} {result : Type.Ty}
    (condition : Val context .bool) (onTrue onFalse : Val context result)
    (pure : Pure (Val.ite condition onTrue onFalse)) (environment : Env base context) :
    (ch% match condition with | true => onTrue | false => onFalse : Val context result).eval
      base ((Val.admitted_boolCases condition onTrue onFalse).trans pure) environment =
      (Val.ite condition onTrue onFalse).eval base pure environment := by
  simp only [phrase_eval]
  cases condition.eval base (Pure.left pure) environment <;> exact Phrase.weaken_read _ _ _

end RePPL.Ch

namespace RePPL

ch def require (event : 𝔹) ⊢ Measure Unit :=
  score (if event then 1 else 0)

open Ch.Syntax.Core in
@[trust_claim] theorem require_call {context : Ctx} (event : Val context .bool) :
    (ch% require event : Code context .sfin .unit) =
      (ch% score (if event then 1 else 0)) := rfl

end RePPL
