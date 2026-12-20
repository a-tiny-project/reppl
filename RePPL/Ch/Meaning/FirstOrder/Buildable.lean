module

public import RePPL.Ch.Syntax.FirstOrderDecision
public import RePPL.Ch.Meaning.Space.Keys
public import RePPL.Ch.Syntax.Walk
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.FirstOrder.Buildable

def reconstructibleAlgebra : Syntax.Core.Phrase.Algebra (fun _ _ _ => Bool × Bool) where
  var := fun _ => (true, true)
  unit := (true, true)
  atomEq := fun _ _ left right => (left.1 && right.1, true)
  indexEq := fun _ _ left right => (left.1 && right.1, true)
  indexArith := fun _ _ _ left right => (left.1 && right.1, true)
  literal := fun _ _ => (true, true)
  pair := fun _ _ left right => (left.1 && right.1, true)
  projectFirst := fun _ child => (child.1, true)
  projectSecond := fun _ child => (child.1, true)
  inl := fun _ child => (child.1, true)
  inr := fun _ child => (child.1, true)
  valueSumCases := fun _ _ _ scrutinee first second => (scrutinee.1 && first.1 && second.1, true)
  lam := fun _ body => (body.1, true)
  app := fun _ _ function value => (function.1 && value.1, true)
  ite := fun _ _ _ condition first second => (condition.1 && first.1 && second.1, true)
  nullary := fun _ => (true, true)
  unary := fun _ _ child => (child.1, true)
  binary := fun _ _ _ left right => (left.1 && right.1, true)
  reduce := fun _ _ _ tensor => (tensor.1, true)
  tabulate := fun _ body => (body.1, true)
  tensorIndex := fun _ _ tensor index => (tensor.1 && index.1, true)
  dotGeneral := fun _ _ _ _ _ lhs rhs => (lhs.1 && rhs.1, true)
  scatterAdd := fun _ _ _ _ baseTensor indices updates =>
    (baseTensor.1 && indices.1 && updates.1, true)
  roll := fun _ child => (child.1, true)
  unroll := fun _ _ child => (child.1, true)
  fold := fun _ _ _ algebra tree => (algebra.1 && tree.1, true)
  argsNil := (true, true)
  argsCons := fun _ _ first rest => (true, rest.2 && first.1)
  ret := fun _ value => (value.1, true)
  prim := fun _ _ arguments => (arguments.2, true)
  lift := fun _ source => (source.1, true)
  bind := fun {_ first _ _ _} _ _ source continuation =>
    ((Syntax.FirstOrderDecision.firstOrder? first).isSome && source.1 && continuation.1, true)
  score := fun _ weight => (weight.1, true)
  sumCases := fun {_ left right _ _} _ _ _ scrutinee first second =>
    ((Syntax.FirstOrderDecision.firstOrder? left).isSome &&
        (Syntax.FirstOrderDecision.firstOrder? right).isSome &&
        scrutinee.1 &&
        first.1 &&
        second.1,
      true)
  superpose := fun _ _ body => (body.1, true)
  mem := fun _ _ body => (body.1, true)
  memRec := fun _ _ rank _ _ body => (rank.admitted && body.1, true)
  vmap := fun {_ _ argument _ _} _ _ values body =>
    ((Syntax.FirstOrderDecision.firstOrder? argument).isSome && values.1 && body.1, true)
  thunk := fun _ _ => (false, true)
  force := fun _ _ => (false, true)
  promote := fun _ _ => (false, true)
  fail := (false, true)
  fix := fun _ _ _ _ => (false, true)
  rankFix := fun _ _ _ _ _ _ _ => (false, true)
  foldM := fun _ _ _ _ _ _ => (false, true)
  normalizeTotal := fun _ _ => (false, true)

@[trust_claim] noncomputable def reconstructible {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Bool :=
  (Syntax.Core.Phrase.walk reconstructibleAlgebra phrase).1

@[trust_claim] noncomputable def buildable :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, .val ty, phrase => reconstructible phrase && (!ty.total || phrase.admitted)
  | _, _, phrase => reconstructible phrase

@[trust_claim] abbrev Buildable {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  buildable phrase = true

def ResultEvidence : Syntax.Core.Judgment → Prop
  | .val _ => True
  | .code _ ty => Syntax.FirstOrder ty
  | .args _ => False

def BuildablePure {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .val ty, phrase => ty.total = true → Syntax.Core.Pure phrase
  | _, _ => True

theorem Buildable.reconstructible {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} (built : Buildable phrase) :
    reconstructible phrase = true := by
  cases judgment with
  | val ty => exact (Bool.and_eq_true_iff.mp built).1
  | code _ _ | args _ => exact built

@[trust_claim] theorem buildable_pure :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Buildable phrase →
      BuildablePure phrase
  | _, .val _, _ =>
      fun built total => by
        have pure := (Bool.and_eq_true_iff.mp built).2
        simpa only [total, Bool.not_true, Bool.false_or] using pure
  | _, .code _ _, _ | _, .args _, _ => fun _ => trivial

@[trust_claim] theorem Buildable.pure {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Val context ty} (result : Syntax.FirstOrder ty) (built : Buildable value) :
    Syntax.Core.Pure value :=
  buildable_pure value built result.total

end RePPL.Ch.Meaning.FirstOrder.Buildable
