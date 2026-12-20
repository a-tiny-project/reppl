module

public import RePPL.Ch.Syntax.Walk

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Walk.AdmittedTotal

theorem _root_.RePPL.Ch.Syntax.Core.LiteralForm.total {place : Core.LiteralPlace} {ty : Type.Ty}
    (form : Core.LiteralForm place ty) : ty.total = true := by
  induction form with
  | bool | nat | real | index | atom => rfl
  | tensor _ _ induction => exact induction
  | product _ _ left right => exact Bool.and_eq_true_iff.mpr ⟨left, right⟩

private def TotalJudgment : Core.Judgment → Prop
  | .val ty => ty.total = true
  | .code _ _ | .args _ => True

private def totalAlgebra :
    Core.Phrase.Algebra (fun _ judgment phrase => Core.Pure phrase → TotalJudgment judgment) where
  var := fun _ pure => pure
  unit := fun _ => rfl
  atomEq := fun _ _ _ _ _ => rfl
  indexEq := fun _ _ _ _ _ => rfl
  indexArith := fun op _ _ _ _ _ => by cases op <;> rfl
  literal := fun form _ _ => form.total
  pair := fun _ _ left right pure =>
    Bool.and_eq_true_iff.mpr ⟨left (Core.Pure.left pure), right (Core.Pure.right pure)⟩
  projectFirst := fun _ _ pure => Core.Pure.left pure
  projectSecond := fun _ _ pure => Core.Pure.left (Core.Pure.right pure)
  inl := fun _ _ pure =>
    Bool.and_eq_true_iff.mpr ⟨Core.Pure.left pure, Core.Pure.left (Core.Pure.right pure)⟩
  inr := fun _ _ pure =>
    Bool.and_eq_true_iff.mpr ⟨Core.Pure.left pure, Core.Pure.left (Core.Pure.right pure)⟩
  valueSumCases := fun _ _ _ _ left _ pure => left (Core.Pure.left (Core.Pure.right pure))
  lam := fun _ _ pure =>
    Bool.and_eq_true_iff.mpr ⟨Core.Pure.left pure, Core.Pure.left (Core.Pure.right pure)⟩
  app := fun _ _ function _ pure => Core.Pure.right (function (Core.Pure.left pure))
  ite := fun _ _ _ _ left _ pure => left (Core.Pure.left (Core.Pure.right pure))
  nullary := fun op _ => by
    cases op with
    | pi => rfl
    | positions shape => exact ((total_reads).2.2.2.2.1 (.index shape)).trans ((total_reads).2.2.2.2.2.1 shape)
  unary := fun op _ _ _ => by cases op <;> rfl
  binary := fun op _ _ _ _ _ => by cases op <;> rfl
  reduce := fun _ numeric _ _ _ => by cases numeric; rfl
  tabulate := fun _ body pure => body pure
  tensorIndex := fun _ _ tensor _ pure => tensor (Core.Pure.left pure)
  dotGeneral := fun _ numeric _ _ _ _ _ _ => by cases numeric; rfl
  scatterAdd := fun numeric _ _ _ _ _ _ _ => by cases numeric; rfl
  roll := fun _ _ pure => Core.Pure.left pure
  unroll := fun _ _ _ pure => Core.Pure.left pure
  fold := fun _ _ _ _ _ pure => Core.Pure.left pure
  argsNil := fun _ => trivial
  argsCons := fun _ _ _ _ _ => trivial
  ret := fun _ _ _ => trivial
  prim := fun _ _ _ _ => trivial
  lift := fun _ _ _ => trivial
  bind := fun _ _ _ _ _ => trivial
  score := fun _ _ _ => trivial
  sumCases := fun _ _ _ _ _ _ _ => trivial
  superpose := fun _ _ _ _ => trivial
  mem := fun _ _ _ _ => trivial
  memRec := fun _ _ _ _ _ _ _ => trivial
  vmap := fun _ _ _ _ _ => trivial
  thunk := fun _ _ pure => False.elim (Bool.false_ne_true pure)
  force := fun _ _ _ => trivial
  promote := fun _ _ _ => trivial
  fail := fun _ => trivial
  fix := fun _ _ _ _ _ => trivial
  rankFix := fun _ _ _ _ _ _ _ _ => trivial
  foldM := fun _ _ _ _ _ _ _ => trivial
  normalizeTotal := fun _ _ _ => trivial

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.admitted_total {context : Core.Ctx} {ty : Type.Ty}
    (phrase : Core.Val context ty) (pure : Core.Pure phrase) : ty.total = true :=
  Core.Phrase.walk totalAlgebra phrase pure

end RePPL.Ch.Syntax.Walk.AdmittedTotal
