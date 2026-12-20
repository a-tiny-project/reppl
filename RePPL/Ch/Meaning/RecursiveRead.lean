module

public import RePPL.Ch.Syntax.Decrease
public import RePPL.Ch.Meaning.Space.Rank
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Core

@[simp] theorem RankType.order_lt (base : Base) :
    {ty : Type.Ty} → (order : RankType ty) → (first second : ty.denote base) →
    (order.order base).lt first second = order.lt base first second
  | _, .nat, _, _ => rfl
  | _, .product left right, first, second => by
      change ((left.order base).lt first.1 second.1 ∨
        (first.1 = second.1 ∧ (right.order base).lt first.2 second.2)) = _
      rw [left.order_lt base, right.order_lt base]
      rfl

/-- A certified direct read returns the entry; its fallback cannot be reached. -/
theorem checkedRead_eval {context : Ctx} {key result rankTy : Type.Ty}
    (order : RankType rankTy) (rank : Val [key] rankTy) (current requested : Val context key)
    (facts : PathFacts context) (decreases : Decreases order rank current requested facts)
    (handle : Val context (.arrow key (.sum .unit result))) (fallback : Val context result)
    (base : Base) (environment : Env base context)
    (table : key.denote base → result.denote base) (holds : facts base environment)
    (masked : handle.evalV base environment =
      Probability.Measure.Kernel.lowerTable (order.order base)
        (fun key => rank.evalV base (key, ()))
        (rank.evalV base (current.evalV base environment, ())) table) :
    (checkedRead order rank current requested facts decreases handle fallback).evalV base environment =
      table (requested.evalV base environment) := by
  have below : (order.order base).lt
      (rank.evalV base (requested.evalV base environment, ()))
      (rank.evalV base (current.evalV base environment, ())) := by
    rw [RankType.order_lt]
    exact decreases base environment holds
  simp only [checkedRead, phrase_eval, masked,
    Probability.Measure.Kernel.lowerTable, ite_eq_left below, Var.get]

end RePPL.Ch.Syntax.Core
