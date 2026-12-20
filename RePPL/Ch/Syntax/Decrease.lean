module

public import RePPL.Ch.Syntax.Binding.Substitution
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Core

/-- Facts about a value environment, independent of the scalar carrier. -/
abbrev PathFacts (context : Ctx) := (base : Base) → Env base context → Prop

namespace PathFacts

def all {context : Ctx} : PathFacts context := fun _ _ => True

def and {context : Ctx} (left right : PathFacts context) : PathFacts context :=
  fun base environment => left base environment ∧ right base environment

def extend {context : Ctx} {bound : Type.Ty} (facts : PathFacts context) :
    PathFacts (bound :: context) := fun base environment => facts base environment.2

def assigned {context : Ctx} {bound : Type.Ty} (value : Val context bound) :
    PathFacts (bound :: context) :=
  fun base environment => environment.1 = value.evalV base environment.2

def left {context : Ctx} {first second : Type.Ty} (scrutinee : Val context (.sum first second)) :
    PathFacts (first :: context) :=
  fun base environment => scrutinee.evalV base environment.2 = Sum.inl environment.1

def right {context : Ctx} {first second : Type.Ty} (scrutinee : Val context (.sum first second)) :
    PathFacts (second :: context) :=
  fun base environment => scrutinee.evalV base environment.2 = Sum.inr environment.1

def condition {context : Ctx} (value : Val context .bool) (holds : Bool) : PathFacts context :=
  fun base environment => value.evalV base environment = holds

def equalTo {context : Ctx} {bound ty : Type.Ty} (left : Val context ty)
    (right : Val (bound :: context) ty) : PathFacts (bound :: context) :=
  fun base environment => left.evalV base environment.2 = right.evalV base environment

@[simp] theorem left_condition {context : Ctx} (condition : Val context .bool)
    (base : Base) (environment : Env base (.unit :: context)) :
    left (.ite condition (.inl .unit) (.inr .unit)) base environment ↔
      condition.evalV base environment.2 = true := by
  simp only [left, phrase_eval]
  cases environment with
  | mk payload rest => cases payload; cases condition.evalV base rest <;> simp

@[simp] theorem right_condition {context : Ctx} (condition : Val context .bool)
    (base : Base) (environment : Env base (.unit :: context)) :
    right (.ite condition (.inl .unit) (.inr .unit)) base environment ↔
      condition.evalV base environment.2 = false := by
  simp only [right, phrase_eval]
  cases environment with
  | mk payload rest => cases payload; cases condition.evalV base rest <;> simp

end PathFacts

/-- Every environment on the current branch makes the requested key smaller. -/
def Decreases {context : Ctx} {key rankTy : Type.Ty} (order : RankType rankTy)
    (rank : Val [key] rankTy) (current requested : Val context key) (facts : PathFacts context) : Prop :=
  ∀ base environment, facts base environment →
    order.lt base (rank.evalV base (requested.evalV base environment, ()))
      (rank.evalV base (current.evalV base environment, ()))

/-- A certified direct read is ordinary masked lookup and sum elimination.
The fallback makes the value term total on arbitrary handle environments. -/
def checkedRead {context : Ctx} {key result rankTy : Type.Ty}
    (order : RankType rankTy) (rank : Val [key] rankTy) (current requested : Val context key)
    (facts : PathFacts context) (_decreases : Decreases order rank current requested facts)
    (handle : Val context (.arrow key (.sum .unit result))) (fallback : Val context result) :
    Val context result :=
  Val.sumCases (.app handle requested) (fallback.weaken .unit) (.var .head)

end RePPL.Ch.Syntax.Core
