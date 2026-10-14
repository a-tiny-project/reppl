import RePPL.Ch.Syntax

set_option autoImplicit false

namespace RePPL.Ch

abbrev Renaming (source target : Ctx) := {ty : Ty} → Var source ty → Var target ty

def liftTraversal {m : Type → Type} [Monad m] {source target : Ctx} {bound : Ty}
    (rename : {ty : Ty} → Var source ty → m (Var target ty)) :
    {ty : Ty} → Var (bound :: source) ty → m (Var (bound :: target) ty)
  | _, .head => pure .head
  | _, .tail boundVar => .tail <$> rename boundVar

def Renaming.lift {source target : Ctx} {bound : Ty} (rename : Renaming source target) :
    Renaming (bound :: source) (bound :: target) :=
  liftTraversal (m := Id) rename

/-- Rename every free variable of a phrase. Each binder lifts the renaming,
including the recursive thunk bound by `recur`. -/
def Phrase.rename : {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
    {target : Ctx} → Renaming source target → Phrase target judgment
  | _, _, .var boundVar, _, rename => .var (rename boundVar)
  | _, _, .unit, _, _ => .unit
  | _, _, .bool value, _, _ => .bool value
  | _, _, .atom value, _, _ => .atom value
  | _, _, .atomEq left right, _, rename => .atomEq (left.rename rename) (right.rename rename)
  | _, _, .indexEq left right, _, rename => .indexEq (left.rename rename) (right.rename rename)
  | _, _, .indexArith op left right, _, rename => .indexArith op (left.rename rename) (right.rename rename)
  | _, _, .nat value, _, _ => .nat value
  | _, _, .real value, _, _ => .real value
  | _, _, .nnrat value, _, _ => .nnrat value
  | _, _, .positive value, _, _ => .positive value
  | _, _, .interval value, _, _ => .interval value
  | _, _, .literal form value, _, _ => .literal form value
  | _, _, .pair left right, _, rename => .pair (left.rename rename) (right.rename rename)
  | _, _, .projectFirst child, _, rename => .projectFirst (child.rename rename)
  | _, _, .projectSecond child, _, rename => .projectSecond (child.rename rename)
  | _, _, .inl child, _, rename => .inl (child.rename rename)
  | _, _, .inr child, _, rename => .inr (child.rename rename)
  | _, _, .valueSumCases scrutinee left right, _, rename =>
      .valueSumCases (scrutinee.rename rename) (left.rename rename.lift)
        (right.rename rename.lift)
  | _, _, .lam body, _, rename => .lam (body.rename rename.lift)
  | _, _, .app function argument, _, rename =>
      .app (function.rename rename) (argument.rename rename)
  | _, _, .ite condition left right, _, rename =>
      .ite (condition.rename rename) (left.rename rename) (right.rename rename)
  | _, _, .binary op left right, _, rename =>
      .binary op (left.rename rename) (right.rename rename)
  | _, _, .nullary op, _, _ => .nullary op
  | _, _, .unary op child, _, rename => .unary op (child.rename rename)
  | _, _, .reduce op numeric child, _, rename => .reduce op numeric (child.rename rename)
  | _, _, .tabulate body, _, rename => .tabulate (body.rename rename.lift)
  | _, _, .tensorIndex tensor index, _, rename =>
      .tensorIndex (tensor.rename rename) (index.rename rename)
  | _, _, .listNil, _, _ => .listNil
  | _, _, .listCons head tail, _, rename =>
      .listCons (head.rename rename) (tail.rename rename)
  | _, _, .listView child, _, rename => .listView (child.rename rename)
  | _, _, .listFold step initial values, _, rename =>
      .listFold (step.rename rename) (initial.rename rename) (values.rename rename)
  | _, _, .argsNil, _, _ => .argsNil
  | _, _, .argsCons first rest, _, rename => .argsCons (first.rename rename) (rest.rename rename)
  | _, _, .ret value, _, rename => .ret (value.rename rename)
  | _, _, .realFn function argument, _, rename => .realFn function (argument.rename rename)
  | _, _, .prim primitive arguments, _, rename => .prim primitive (arguments.rename rename)
  | _, _, .lift body, _, rename => .lift (body.rename rename)
  | _, _, .bind source body, _, rename => .bind (source.rename rename) (body.rename rename.lift)
  | _, _, .score weight, _, rename => .score (weight.rename rename)
  | _, _, .normalize body, _, rename => .normalize (body.rename rename)
  | _, _, .sumCases scrutinee left right, _, rename =>
      .sumCases (scrutinee.rename rename) (left.rename rename.lift) (right.rename rename.lift)
  | _, _, .superpose countable body, _, rename => .superpose countable (body.rename rename.lift)
  | _, _, .mem key body, _, rename => .mem key (body.rename rename.lift)
  | _, _, .vmap values body, _, rename => .vmap (values.rename rename) (body.rename rename.lift)
  | _, _, .thunk body, _, rename => .thunk (body.rename rename)
  | _, _, .force value, _, rename => .force (value.rename rename)
  | _, _, .recur body, _, rename => .recur (body.rename rename.lift)
termination_by structural _ _ phrase => phrase

arm_equations Phrase.rename

/-- Introduce one unused binder at the head of a context. -/
def Renaming.weaken {context : Ctx} (bound : Ty) : Renaming context (bound :: context) :=
  fun boundVar => .tail boundVar

/-- Move a phrase beneath one new, unused binder. -/
@[implicit_reducible] def Phrase.weaken {context : Ctx} {judgment : Judgment} (bound : Ty)
    (phrase : Phrase context judgment) : Phrase (bound :: context) judgment :=
  phrase.rename (Renaming.weaken bound)

/-- Read a renamed phrase beneath one more unused binder. `skip bound id` is
`weaken bound`. -/
def Renaming.skip {source target : Ctx} (bound : Ty) (rename : Renaming source target) :
    Renaming source (bound :: target) :=
  fun boundVar => .tail (rename boundVar)

/-- Send a new head variable to `boundVar` and the rest along `rename`. A call
whose arguments are variables in any order reads its callee through this. -/
def Renaming.extend {source target : Ctx} {bound : Ty} (rename : Renaming source target)
    (boundVar : Var target bound) : Renaming (bound :: source) target
  | _, .head => boundVar
  | _, .tail rest => rename rest

end RePPL.Ch
