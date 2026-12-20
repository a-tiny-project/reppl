module

public import RePPL.Inference.Exact.Integration.Code
public import RePPL.Inference.Exact.Integration.Laws
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Meaning.Space.Renaming
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.Region
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The integrator's fundamental theorem

`integrate_related` says that on every region where an accepted phrase is
safe, its meaning there is related, under `IRel`, to the global meaning of its
integrator code. The proof is by induction on the phrase and does not use
substitution: environments are related, not substituted, as in the first
fundamental lemma of the integrator translation.

The code of an accepted phrase safe on any region is safe everywhere
(`Integrable.target`). A phrase need not be: `promote` is safe only where its
body has mass one, so the theorem is stated on regions (`RelatedOn`). Each
child is related on the region its safety names. A case split's branches are
related on the region where the scrutinee takes their case, a conditional's on
the region where the condition holds or fails, a function's body under its
binder, and a bind's body on the bind's continuation region. That region
carries all of the source's mass, and the relation asks a continuation to
agree with its test only on a support of the law, so the source's relation at
the supports inside it is enough (`integrates_bind`).

Each code form in `Code` denotes the operator its rule names. `retCode` denotes
`cpsReturn`, `bindCode` denotes `cpsBind`, `scoreCode` denotes `cpsScore`,
`blockCode` denotes an `expectation` block, `sumCasesCode` denotes the case
split of its translated branches, and `failCode` denotes the zero law. A
promoted phrase has its body's code, and its probability law is its body's
s-finite law (`promoteOn_apply`). Renaming a child under the continuation
binder leaves its meaning unchanged (`rename_at`).

A bind body that a registered block reads is related to the block's code by
the block's own proof. The registered blocks carry those proofs
(`Blocks.Sound`), so the theorem holds under any sound registration.

The global reading (`integrate_related_everywhere`) is the theorem on the
whole space, and the closed reading (`integrate_closed`) is that at the empty
environment. A closed safe program's code takes every continuation that reads
related values as a test to that test's integral against the program's law. At
a ground type the relation is equality, so the continuation is just the test.
-/

namespace RePPL.Inference.Exact.Integration.Sound

open RePPL.Ch
open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-! ## Children under the continuation binder -/

@[trust_claim] theorem meaning_weaken {bound : Syntax.Type.Ty} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (safe : Meaning.Safe phrase Measure.Set.univ)
    (weakened : Meaning.Safe (phrase.rename (Syntax.Binding.Renaming.weaken bound))
      Measure.Set.univ)
    (head : (Meaning.Space.Types.space bound).Carrier)
    (image : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (phrase.rename (Syntax.Binding.Renaming.weaken bound)) weakened
        (head, image) = Meaning.Safe.Meaning.meaning phrase safe image :=
  Meaning.Safe.Meaning.rename_at phrase safe (Syntax.Binding.Renaming.weaken bound) weakened
    (head, image) image fun _ => rfl

@[trust_claim] theorem meaning_lift_weaken {bound first : Syntax.Type.Ty}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase (first :: context) judgment)
    (safe : Meaning.Safe phrase Measure.Set.univ)
    (weakened : Meaning.Safe
      (phrase.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)))
      Measure.Set.univ)
    (value : (Meaning.Space.Types.space first).Carrier)
    (head : (Meaning.Space.Types.space bound).Carrier)
    (image : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning
        (phrase.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)))
        weakened (value, head, image) = Meaning.Safe.Meaning.meaning phrase safe (value, image) :=
  Meaning.Safe.Meaning.rename_at phrase safe
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)) weakened
    (value, head, image) (value, image)
    (Meaning.Space.Renaming.renamed_agreement (Syntax.Binding.Renaming.weaken bound) (head, image)
      image (fun _ => rfl) value)

/-! ## The code forms are safe -/

@[trust_claim] theorem retCode_safe {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val (Relation.integrator ty))}
    (safe : Meaning.Safe value Measure.Set.univ) :
    Meaning.Safe (Code.retCode value) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.rename _ _ safe))

@[trust_claim] theorem bindCode_safe {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    {source : Syntax.Core.Phrase context (.val (Relation.integrator (.thunk left first)))}
    {body : Syntax.Core.Phrase (Relation.integrator first :: context)
      (.val (Relation.integrator (.thunk right result)))}
    (sourceSafe : Meaning.Safe source Measure.Set.univ)
    (bodySafe : Meaning.Safe body Measure.Set.univ) :
    Meaning.Safe (Code.bindCode source body) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.app (Meaning.Safe.rename _ _ sourceSafe)
    (Meaning.Safe.lam (Meaning.Safe.app (Meaning.Safe.rename _ _ bodySafe) (Meaning.Safe.var _))))

@[trust_claim] theorem blockCode_safe {ty : Syntax.Type.Ty}
    {law : Syntax.Core.Phrase context (.code .prob ty)}
    {read : Syntax.Core.Phrase (ty :: Code.continuationType ty :: context)
      (.val (Relation.integrator ty))}
    (lawSafe : Meaning.Safe law Measure.Set.univ) (readSafe : Meaning.Safe read Measure.Set.univ) :
    Meaning.Safe (Code.blockCode law read) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.thunk (Meaning.Safe.bind
    (Meaning.Safe.lift (Meaning.Safe.rename law _ lawSafe))
    (Meaning.Safe.force (Meaning.Safe.app (Meaning.Safe.var _) readSafe))))

@[trust_claim] theorem scoreCode_safe {weight : Syntax.Core.Phrase context (.val (.real .nonneg))}
    (weightSafe : Meaning.Safe weight Measure.Set.univ) :
    Meaning.Safe (Code.scoreCode weight) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.thunk (Meaning.Safe.bind
    (Meaning.Safe.score (Meaning.Safe.rename weight _ weightSafe))
    (Meaning.Safe.force (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.var _)))))

@[trust_claim] theorem sumCasesCode_safe {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase context
      (.val (.sum (Relation.integrator left) (Relation.integrator right)))}
    {leftBody : Syntax.Core.Phrase (Relation.integrator left :: context)
      (.val (Relation.integrator (.thunk grade result)))}
    {rightBody : Syntax.Core.Phrase (Relation.integrator right :: context)
      (.val (Relation.integrator (.thunk grade result)))}
    (scrutineeSafe : Meaning.Safe scrutinee Measure.Set.univ)
    (leftSafe : Meaning.Safe leftBody Measure.Set.univ)
    (rightSafe : Meaning.Safe rightBody Measure.Set.univ) :
    Meaning.Safe (Code.sumCasesCode scrutinee leftBody rightBody) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.valueSumCases (Meaning.Safe.rename _ _ scrutineeSafe)
    (Meaning.Safe.app (Meaning.Safe.rename _ _ leftSafe) (Meaning.Safe.var _))
    (Meaning.Safe.app (Meaning.Safe.rename _ _ rightSafe) (Meaning.Safe.var _)))

@[trust_claim] theorem nullaryCode_safe {result : Syntax.Type.Ty}
    (op : Syntax.Core.NullaryOp result) :
    Meaning.Safe (Code.nullaryCode (context := context) op) Measure.Set.univ := by
  cases op <;> exact Meaning.Safe.nullary _

/-- A unary operation's code is safe where its operand's is. -/
@[trust_claim] theorem unaryCode_safe {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result)
    {child' : Syntax.Core.Phrase context (.val (Relation.integrator operand))}
    (childSafe : Meaning.Safe child' Measure.Set.univ) :
    Meaning.Safe (Code.unaryCode op child') Measure.Set.univ := by
  cases op <;> exact Meaning.Safe.unary _ childSafe

/-- A binary operation's code is safe where its operands' are. -/
@[trust_claim] theorem binaryCode_safe {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result)
    {first' : Syntax.Core.Phrase context (.val (Relation.integrator left))}
    {second' : Syntax.Core.Phrase context (.val (Relation.integrator right))}
    (firstSafe : Meaning.Safe first' Measure.Set.univ)
    (secondSafe : Meaning.Safe second' Measure.Set.univ) :
    Meaning.Safe (Code.binaryCode op first' second') Measure.Set.univ := by
  cases op <;> exact Meaning.Safe.binary _ firstSafe secondSafe

/-! ## The code forms denote the operators -/

@[trust_claim] theorem retCode_apply {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val (Relation.integrator ty)))
    (safe : Meaning.Safe value Measure.Set.univ)
    (target : Meaning.Safe (Code.retCode value) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations ty).Carrier) :
    Meaning.Safe.Meaning.meaning (Code.retCode value) target image continuation =
      Relation.cpsReturn .prob (Meaning.Safe.Meaning.meaning value safe) image continuation := by
  have weakened : Meaning.Safe
      (value.rename (Syntax.Binding.Renaming.weaken (Code.continuationType ty))) Measure.Set.univ :=
    Meaning.Safe.rename _ _ safe
  have applied : Meaning.Safe
      (Syntax.Core.Phrase.app (Syntax.Core.Phrase.var Syntax.Core.Var.head)
        (value.rename (Syntax.Binding.Renaming.weaken (Code.continuationType ty))))
      Measure.Set.univ := Meaning.Safe.app (Meaning.Safe.var _) weakened
  refine (Meaning.Safe.Values.lam_apply _ target applied image continuation).trans ?_
  rw [Meaning.Safe.Values.app_apply _ _ applied (Meaning.Safe.var _) weakened,
    Meaning.Safe.Values.var_apply]
  exact congrArg
    (fun translated : (Meaning.Space.Types.space (Relation.integrator ty)).Carrier =>
      continuation translated)
    (meaning_weaken value safe weakened continuation image)

@[trust_claim] theorem bindCode_apply {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.val (Relation.integrator (.thunk left first))))
    (body : Syntax.Core.Phrase (Relation.integrator first :: context)
      (.val (Relation.integrator (.thunk right result))))
    (sourceSafe : Meaning.Safe source Measure.Set.univ)
    (bodySafe : Meaning.Safe body Measure.Set.univ)
    (target : Meaning.Safe (Code.bindCode source body) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations result).Carrier) :
    Meaning.Safe.Meaning.meaning (Code.bindCode source body) target image continuation =
      Relation.cpsBind (left := left) (right := right)
        (Meaning.Safe.Meaning.meaning source sourceSafe)
        (Meaning.Safe.Meaning.meaning body bodySafe) image continuation := by
  have sourceWeak : Meaning.Safe
      (source.rename (Syntax.Binding.Renaming.weaken (Code.continuationType result)))
      Measure.Set.univ := Meaning.Safe.rename _ _ sourceSafe
  have bodyWeak : Meaning.Safe
      (body.rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
      Measure.Set.univ := Meaning.Safe.rename _ _ bodySafe
  have applied : Meaning.Safe
      (Syntax.Core.Phrase.app
        (body.rename (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)))
      Measure.Set.univ := Meaning.Safe.app bodyWeak (Meaning.Safe.var _)
  have passed : Meaning.Safe
      (Syntax.Core.Phrase.app
        (source.rename (Syntax.Binding.Renaming.weaken (Code.continuationType result)))
        (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.app
          (body.rename (Syntax.Binding.Renaming.lift
            (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
          (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)))))
      Measure.Set.univ := Meaning.Safe.app sourceWeak (Meaning.Safe.lam applied)
  have inner : Meaning.Safe.Meaning.meaning
        (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.app
          (body.rename (Syntax.Binding.Renaming.lift
            (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
          (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head))))
        (Meaning.Safe.lam applied) (continuation, image) =
      Relation.bindContinuation (grade := right) (Meaning.Safe.Meaning.meaning body bodySafe)
        (image, continuation) := Hom.ext fun value =>
    (Meaning.Safe.Values.lam_apply _ (Meaning.Safe.lam applied) applied (continuation, image)
        value).trans
      ((Meaning.Safe.Values.app_apply _ _ applied bodyWeak (Meaning.Safe.var _) _).trans (by
        rw [Meaning.Safe.Values.var_apply]
        exact congrArg
          (fun operator : (Meaning.Space.Types.space (Relation.integrator (.thunk right result))).Carrier =>
            operator continuation)
          (meaning_lift_weaken (bound := Code.continuationType result) body bodySafe bodyWeak value
            continuation image)))
  refine (Meaning.Safe.Values.lam_apply _ target passed image continuation).trans ?_
  rw [Meaning.Safe.Values.app_apply _ _ passed sourceWeak (Meaning.Safe.lam applied),
    Relation.cpsBind_apply, ← inner,
    ← meaning_weaken source sourceSafe sourceWeak continuation image]

@[trust_claim] theorem scoreCode_apply (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (weightSafe : Meaning.Safe weight Measure.Set.univ)
    (target : Meaning.Safe (Code.scoreCode weight) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations .unit).Carrier) :
    Meaning.Safe.Meaning.meaning (Code.scoreCode weight) target image continuation =
      Relation.cpsScore (Meaning.Safe.Meaning.meaning weight weightSafe) image continuation := by
  have weakened : Meaning.Safe
      (weight.rename (Syntax.Binding.Renaming.weaken (Code.continuationType .unit)))
      Measure.Set.univ := Meaning.Safe.rename _ _ weightSafe
  have scored : Meaning.Safe
      (Syntax.Core.Phrase.score
        (weight.rename (Syntax.Binding.Renaming.weaken (Code.continuationType .unit))))
      Measure.Set.univ := Meaning.Safe.score weakened
  have forced : Meaning.Safe
      (Syntax.Core.Phrase.force (Syntax.Core.Phrase.app
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head))
        (Syntax.Core.Phrase.var Syntax.Core.Var.head)) :
        Syntax.Core.Code (.unit :: Code.continuationType .unit :: context) .sfin .unit)
      Measure.Set.univ :=
    Meaning.Safe.force (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.var _))
  have bound : Meaning.Safe
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Phrase.score
          (weight.rename (Syntax.Binding.Renaming.weaken (Code.continuationType .unit))))
        (Syntax.Core.Phrase.force (Syntax.Core.Phrase.app
          (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head))
          (Syntax.Core.Phrase.var Syntax.Core.Var.head))))
      Measure.Set.univ := Meaning.Safe.bind scored forced
  rw [Relation.cpsScore_apply]
  refine (Meaning.Safe.Values.lam_apply _ target (Meaning.Safe.thunk bound) image
      continuation).trans
    ((Meaning.Safe.Values.thunk_apply _ _ bound _).trans
      ((Meaning.Fold.Laws.bind_sfin_everywhere _ _ bound scored forced (continuation, image)).trans
        (congr (congrArg SFinite.bind ?_) ?_)))
  · exact (Meaning.Safe.Rules.score_apply _ scored weakened _).trans (congrArg
      (fun weight => Meaning.Space.Primitive.scoreValue weight)
      (meaning_weaken weight weightSafe weakened continuation image))
  · exact Hom.ext fun _ => by
      rw [Hom.comp_apply,
        Meaning.Safe.Values.force_apply _ _
          (Meaning.Safe.app (Meaning.Safe.var _) (Meaning.Safe.var _)),
        Meaning.Safe.Values.app_apply _ _ _ (Meaning.Safe.var _) (Meaning.Safe.var _),
        Meaning.Safe.Values.var_apply, Meaning.Safe.Values.var_apply]
      rfl

/-- An expectation block denotes `expectation` when `read` reads each drawn
value as `translate` does. -/
@[trust_claim] theorem blockCode_apply {ty : Syntax.Type.Ty}
    (law : Syntax.Core.Phrase context (.code .prob ty))
    (read : Syntax.Core.Phrase (ty :: Code.continuationType ty :: context)
      (.val (Relation.integrator ty)))
    (lawSafe : Meaning.Safe law Measure.Set.univ) (readSafe : Meaning.Safe read Measure.Set.univ)
    (target : Meaning.Safe (Code.blockCode law read) Measure.Set.univ)
    (translate : Hom (Meaning.Space.Types.space ty)
      (Meaning.Space.Types.space (Relation.integrator ty)))
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations ty).Carrier)
    (reads : ∀ value,
      Meaning.Safe.Meaning.meaning read readSafe (value, continuation, image) = translate value) :
    Meaning.Safe.Meaning.meaning (Code.blockCode law read) target image continuation =
      Hom.comp (Relation.expectation .prob translate) (Meaning.Safe.Meaning.meaning law lawSafe)
        image continuation := by
  have weakened : Meaning.Safe
      (law.rename (Syntax.Binding.Renaming.weaken (Code.continuationType ty))) Measure.Set.univ :=
    Meaning.Safe.rename _ _ lawSafe
  have lifted : Meaning.Safe
      (Syntax.Core.Phrase.lift
        (law.rename (Syntax.Binding.Renaming.weaken (Code.continuationType ty))))
      Measure.Set.univ := Meaning.Safe.lift weakened
  have forced : Meaning.Safe
      (Syntax.Core.Phrase.force (Syntax.Core.Phrase.app
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)) read) :
        Syntax.Core.Code (ty :: Code.continuationType ty :: context) .sfin .unit)
      Measure.Set.univ := Meaning.Safe.force (Meaning.Safe.app (Meaning.Safe.var _) readSafe)
  have bound : Meaning.Safe
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Phrase.lift
          (law.rename (Syntax.Binding.Renaming.weaken (Code.continuationType ty))))
        (Syntax.Core.Phrase.force (Syntax.Core.Phrase.app
          (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)) read)))
      Measure.Set.univ := Meaning.Safe.bind lifted forced
  rw [Hom.comp_apply, Relation.expectation_apply]
  refine (Meaning.Safe.Values.lam_apply _ target (Meaning.Safe.thunk bound) image
      continuation).trans
    ((Meaning.Safe.Values.thunk_apply _ _ bound _).trans
      ((Meaning.Fold.Laws.bind_sfin_everywhere _ _ bound lifted forced (continuation, image)).trans
        (congr (congrArg SFinite.bind ?_) ?_)))
  · exact ((Meaning.Safe.Meaning.meaning_apply _ _ _).trans ((Meaning.Safe.lift_apply _ _ _).trans
        (congrArg (fun law => SFinite.ofProbability law)
          (Meaning.Safe.Meaning.meaningOn_eq_meaning _ weakened _ _)))).trans
      (congrArg (fun law => SFinite.ofProbabilityHom (Meaning.Space.Types.space ty) law)
        (meaning_weaken law lawSafe weakened continuation image))
  · exact Hom.ext fun value => by
      rw [Hom.comp_apply,
        Meaning.Safe.Values.force_apply _ _ (Meaning.Safe.app (Meaning.Safe.var _) readSafe),
        Meaning.Safe.Values.app_apply _ _ _ (Meaning.Safe.var _) readSafe,
        Meaning.Safe.Values.var_apply]
      exact congrArg
        (fun translated : (Meaning.Space.Types.space (Relation.integrator ty)).Carrier =>
          continuation translated)
        (reads value)

@[trust_claim] theorem sumCasesCode_apply {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context
      (.val (.sum (Relation.integrator left) (Relation.integrator right))))
    (leftBody : Syntax.Core.Phrase (Relation.integrator left :: context)
      (.val (Relation.integrator (.thunk grade result))))
    (rightBody : Syntax.Core.Phrase (Relation.integrator right :: context)
      (.val (Relation.integrator (.thunk grade result))))
    (scrutineeSafe : Meaning.Safe scrutinee Measure.Set.univ)
    (leftSafe : Meaning.Safe leftBody Measure.Set.univ)
    (rightSafe : Meaning.Safe rightBody Measure.Set.univ)
    (target : Meaning.Safe (Code.sumCasesCode scrutinee leftBody rightBody) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations result).Carrier) :
    Meaning.Safe.Meaning.meaning (Code.sumCasesCode scrutinee leftBody rightBody) target image
        continuation =
      Meaning.Space.Operations.sumCases (Meaning.Safe.Meaning.meaning scrutinee scrutineeSafe)
        (Meaning.Safe.Meaning.meaning leftBody leftSafe)
        (Meaning.Safe.Meaning.meaning rightBody rightSafe) image continuation := by
  have scrutineeWeak : Meaning.Safe
      (scrutinee.rename (Syntax.Binding.Renaming.weaken (Code.continuationType result)))
      Measure.Set.univ := Meaning.Safe.rename _ _ scrutineeSafe
  have leftWeak : Meaning.Safe
      (leftBody.rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
      Measure.Set.univ := Meaning.Safe.rename _ _ leftSafe
  have rightWeak : Meaning.Safe
      (rightBody.rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
      Measure.Set.univ := Meaning.Safe.rename _ _ rightSafe
  have leftApplied : Meaning.Safe
      (Syntax.Core.Phrase.app
        (leftBody.rename (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)))
      Measure.Set.univ := Meaning.Safe.app leftWeak (Meaning.Safe.var _)
  have rightApplied : Meaning.Safe
      (Syntax.Core.Phrase.app
        (rightBody.rename (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.weaken (Code.continuationType result))))
        (Syntax.Core.Phrase.var (Syntax.Core.Var.tail Syntax.Core.Var.head)))
      Measure.Set.univ := Meaning.Safe.app rightWeak (Meaning.Safe.var _)
  have cased := Meaning.Safe.valueSumCases scrutineeWeak leftApplied rightApplied
  refine (Meaning.Safe.Values.lam_apply _ target cased image continuation).trans ?_
  rw [Meaning.Safe.Values.valueSumCases_apply _ _ _ cased scrutineeWeak leftApplied rightApplied,
    Meaning.Space.Operations.sumCases_apply, Meaning.Space.Operations.sumCases_apply,
    meaning_weaken scrutinee scrutineeSafe scrutineeWeak continuation image]
  cases Meaning.Safe.Meaning.meaning scrutinee scrutineeSafe image with
  | inl value =>
      dsimp only
      rw [Meaning.Safe.Values.app_apply _ _ leftApplied leftWeak (Meaning.Safe.var _),
        Meaning.Safe.Values.var_apply]
      exact congrArg
        (fun operator : (Meaning.Space.Types.space (Relation.integrator (.thunk grade result))).Carrier =>
          operator continuation)
        (meaning_lift_weaken (bound := Code.continuationType result) leftBody leftSafe leftWeak
          value continuation image)
  | inr value =>
      dsimp only
      rw [Meaning.Safe.Values.app_apply _ _ rightApplied rightWeak (Meaning.Safe.var _),
        Meaning.Safe.Values.var_apply]
      exact congrArg
        (fun operator : (Meaning.Space.Types.space (Relation.integrator (.thunk grade result))).Carrier =>
          operator continuation)
        (meaning_lift_weaken (bound := Code.continuationType result) rightBody rightSafe rightWeak
          value continuation image)

@[trust_claim] theorem failCode_safe {ty : Syntax.Type.Ty} :
    Meaning.Safe (Code.failCode (context := context) (ty := ty)) Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.thunk Meaning.Safe.fail)

/-- `failCode` denotes the zero law at every continuation. -/
@[trust_claim] theorem failCode_apply {ty : Syntax.Type.Ty}
    (target : Meaning.Safe (Code.failCode (context := context) (ty := ty)) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier)
    (continuation : (Relation.continuations ty).Carrier) :
    Meaning.Safe.Meaning.meaning (Code.failCode (context := context) (ty := ty)) target image
        continuation = SFinite.zero (Meaning.Space.Types.space .unit) :=
  (Meaning.Safe.Values.lam_apply _ target (Meaning.Safe.thunk Meaning.Safe.fail) image
      continuation).trans
    ((Meaning.Safe.Values.thunk_apply _ _ Meaning.Safe.fail _).trans
      (Meaning.Safe.Promote.fail_apply _ _))

/-! ## Pointwise rules -/

/-- A relation survives replacing its translated side by an equal one. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IJRel.congr_right
    {judgment : Syntax.Core.Judgment}
    {value : (Meaning.Space.Values.judgmentSpace judgment).Carrier}
    {image image' : (Meaning.Space.Values.judgmentSpace
      (Relation.integratorJudgment judgment)).Carrier}
    (related : Relation.IJRel judgment value image) (same : image' = image) :
    Relation.IJRel judgment value image' :=
  same ▸ related

/-- A relation survives replacing its source side by an equal one. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IJRel.congr_left
    {judgment : Syntax.Core.Judgment}
    {value value' : (Meaning.Space.Values.judgmentSpace judgment).Carrier}
    {image : (Meaning.Space.Values.judgmentSpace (Relation.integratorJudgment judgment)).Carrier}
    (related : Relation.IJRel judgment value image) (same : value' = value) :
    Relation.IJRel judgment value' image :=
  same ▸ related

@[trust_claim] theorem atomEq_related
    {left right left' right' : (Meaning.Space.Types.space .atom).Carrier} (leftEqual : left = left')
    (rightEqual : right = right') :
    Relation.IRel .bool (Meaning.Space.Atoms.atomEq (left, right))
      (Meaning.Space.Atoms.atomEq (left', right')) := by
  subst leftEqual
  subst rightEqual
  rfl

@[trust_claim] theorem indexEq_related {shape : Syntax.Type.Shape}
    {left right left' right' : (Meaning.Space.Types.space (.index shape)).Carrier}
    (leftEqual : left = left') (rightEqual : right = right') :
    Relation.IRel .bool (Meaning.Space.Atoms.indexEq shape (left, right))
      (Meaning.Space.Atoms.indexEq shape (left', right')) := by
  subst leftEqual
  subst rightEqual
  rfl

/-- Checked index arithmetic relates equal results. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IRel.checked {extent : Nat}
    {value translated : (Meaning.Space.Types.space (Syntax.Core.Checked extent)).Carrier}
    (equal : value = translated) : Relation.IRel (Syntax.Core.Checked extent) value translated := by
  subst equal
  match value with
  | Sum.inl (Sum.inl _) => exact Sum.LiftRel.inl (Sum.LiftRel.inl rfl)
  | Sum.inl (Sum.inr _) => exact Sum.LiftRel.inl (Sum.LiftRel.inr rfl)
  | Sum.inr _ => exact Sum.LiftRel.inr rfl

/-- A unary operation keeps related operands related: its code keeps the
operation, and its types are ground or a classifier's sum of ground types. -/
@[trust_claim] theorem indexArith_related {n m : Nat} (op : Syntax.Core.IndexArith)
    {left left' : (Meaning.Space.Types.space (.index [n])).Carrier}
    {right right' : (Meaning.Space.Types.space (.index [m])).Carrier} (leftEqual : left = left')
    (rightEqual : right = right') :
    Relation.IRel (Syntax.Core.Checked n) (Meaning.Space.Atoms.indexArith op (left, right))
      (Meaning.Space.Atoms.indexArith op (left', right')) := by
  subst leftEqual
  subst rightEqual
  exact Relation.IRel.checked rfl

@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IRel.unary
    {operand result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp operand result)
    {value : (Meaning.Space.Types.space operand).Carrier}
    {child' : Syntax.Core.Phrase (Relation.integratorContext context)
      (.val (Relation.integrator operand))}
    {childSafe : Meaning.Safe child' Measure.Set.univ}
    (target : Meaning.Safe (Code.unaryCode op child') Measure.Set.univ)
    (image : (Meaning.Space.Types.environment (Relation.integratorContext context)).Carrier)
    (related : Relation.IRel operand value (Meaning.Safe.Meaning.meaning child' childSafe image)) :
    Relation.IRel result (Meaning.Space.Operations.unaryValue op value)
      (Meaning.Safe.Meaning.meaning (Code.unaryCode op child') target image) := by
  have step : ∀ value' : (Meaning.Space.Types.space operand).Carrier,
      value = value' →
        Meaning.Space.Operations.unaryValue op value =
          Meaning.Space.Operations.unaryValue op value' := fun _ equal =>
            congrArg (fun value => Meaning.Space.Operations.unaryValue op value) equal
  cases op
  case classify d =>
    rw [show Meaning.Safe.Meaning.meaning (Code.unaryCode (Syntax.Core.UnaryOp.classify d) child') target image =
      Meaning.Space.Operations.unaryValue (Syntax.Core.UnaryOp.classify d) (Meaning.Safe.Meaning.meaning child' childSafe image) from
        Meaning.Safe.Values.unary_apply _ _ target childSafe image,
      ← step _ related]
    cases Meaning.Space.Operations.unaryValue (Syntax.Core.UnaryOp.classify d) value with
    | inl _ => exact .inl rfl
    | inr _ => exact .inr rfl
  all_goals exact (step _ related).trans (Meaning.Safe.Values.unary_apply _ _ target childSafe image).symm

/-- A binary operation keeps related operands related: its code keeps the
operation, and its types are ground. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IRel.binary
    {left right result : Syntax.Type.Ty} (op : Syntax.Core.BinaryOp left right result)
    {value : (Meaning.Space.Types.space left).Carrier}
    {other : (Meaning.Space.Types.space right).Carrier}
    {first' : Syntax.Core.Phrase (Relation.integratorContext context)
      (.val (Relation.integrator left))}
    {second' : Syntax.Core.Phrase (Relation.integratorContext context)
      (.val (Relation.integrator right))}
    {firstSafe : Meaning.Safe first' Measure.Set.univ}
    {secondSafe : Meaning.Safe second' Measure.Set.univ}
    (target : Meaning.Safe (Code.binaryCode op first' second') Measure.Set.univ)
    (image : (Meaning.Space.Types.environment (Relation.integratorContext context)).Carrier)
    (firstRelated : Relation.IRel left value (Meaning.Safe.Meaning.meaning first' firstSafe image))
    (secondRelated : Relation.IRel right other
      (Meaning.Safe.Meaning.meaning second' secondSafe image)) :
    Relation.IRel result (Meaning.Space.Operations.binaryValue op (value, other))
      (Meaning.Safe.Meaning.meaning (Code.binaryCode op first' second') target image) := by
  have step : ∀ (value' : (Meaning.Space.Types.space left).Carrier)
      (other' : (Meaning.Space.Types.space right).Carrier),
      value = value' →
        other = other' →
        Meaning.Space.Operations.binaryValue op (value, other) =
          Meaning.Space.Operations.binaryValue op (value', other') := fun _ _ equal equal' => by
    subst equal
    subst equal'
    rfl
  cases op <;>
    exact (step _ _ firstRelated secondRelated).trans
      (Meaning.Safe.Values.binary_apply _ _ _ target firstSafe secondSafe image).symm

/-- A law read identically on both sides relates to its expectation block. -/
@[trust_claim] theorem block_related {ty : Syntax.Type.Ty}
    {law : (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ty)).Carrier}
    (law' : Syntax.Core.Phrase (Relation.integratorContext context) (.code .prob ty))
    (read : Syntax.Core.Phrase
      (ty :: Code.continuationType ty :: Relation.integratorContext context)
      (.val (Relation.integrator ty)))
    (lawSafe : Meaning.Safe law' Measure.Set.univ) (readSafe : Meaning.Safe read Measure.Set.univ)
    (target : Meaning.Safe (Code.blockCode law' read) Measure.Set.univ)
    (translate : Hom (Meaning.Space.Types.space ty)
      (Meaning.Space.Types.space (Relation.integrator ty)))
    (translated : ∀ value, Relation.IRel ty value (translate value))
    (reads : ∀ value continuation image,
      Meaning.Safe.Meaning.meaning read readSafe (value, continuation, image) = translate value)
    (image : (Meaning.Space.Types.environment (Relation.integratorContext context)).Carrier)
    (same : law = Meaning.Safe.Meaning.meaning law' lawSafe image) :
    Relation.IRel (.thunk .prob ty) law
      (Meaning.Safe.Meaning.meaning (Code.blockCode law' read) target image) := by
  rw [same,
    show Meaning.Safe.Meaning.meaning (Code.blockCode law' read) target image =
      Relation.expectation .prob translate (Meaning.Safe.Meaning.meaning law' lawSafe image)
      from Hom.ext fun continuation =>
        blockCode_apply law' read lawSafe readSafe target translate image continuation fun value =>
          reads value continuation image]
  exact Laws.integrates_expectation .prob translated _

/-! ## Registered blocks -/

/-- A source meaning on a region and a translated meaning everywhere send each
point of the region and each related environment to related results. -/
@[trust_claim] def RelatedOn {judgment : Syntax.Core.Judgment}
    (region : Meaning.Safe.Region context)
    (source : Hom region.space (Meaning.Space.Values.judgmentSpace judgment))
    (target : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Values.judgmentSpace (Relation.integratorJudgment judgment))) : Prop :=
  ∀ (point : region.space.Carrier) image,
    Relation.IEnvRel context point.val image → Relation.IJRel judgment (source point) (target image)

/-- A block's code is safe everywhere, and on every region where a body it
reads is safe, the body's meaning is related to the code's global meaning. -/
structure _root_.RePPL.Inference.Exact.Integration.Block.Related (block : Block) : Prop where
  safe : ∀ {current : Syntax.Core.Ctx} {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: current) (.code grade result)}
    {code : Syntax.Core.Phrase (Relation.integratorContext (bound :: current)) (.val (Relation.integrator (.thunk grade result)))},
    block.code? body = some code → Meaning.Safe code Measure.Set.univ
  related : ∀ {current : Syntax.Core.Ctx} {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: current) (.code grade result)}
    {code : Syntax.Core.Phrase (Relation.integratorContext (bound :: current)) (.val (Relation.integrator (.thunk grade result)))},
    block.code? body = some code → ∀ (target : Meaning.Safe code Measure.Set.univ)
      (region : Meaning.Safe.Region (bound :: current)) (safe : Meaning.Safe body region),
      RelatedOn region (Meaning.Safe.meaningOn body region safe) (Meaning.Safe.Meaning.meaning code target)

/-- The registered blocks are related to the bodies they read. -/
class _root_.RePPL.Inference.Exact.Integration.Block.Blocks.Sound [Block.Blocks] : Prop where
  related : ∀ block ∈ Block.Blocks.list, block.Related

theorem _root_.RePPL.Inference.Exact.Integration.Block.Blocks.Sound.empty :
    @Block.Blocks.Sound Block.Blocks.empty := by
  refine @Block.Blocks.Sound.mk Block.Blocks.empty ?_
  intro block registered
  cases registered

theorem _root_.RePPL.Inference.Exact.Integration.Block.Blocks.Sound.singleton {block : Block}
    (related : block.Related) : @Block.Blocks.Sound (Block.Blocks.singleton block) := by
  refine @Block.Blocks.Sound.mk (Block.Blocks.singleton block) ?_
  intro candidate registered
  obtain rfl := List.mem_singleton.mp registered
  exact related

theorem _root_.RePPL.Inference.Exact.Integration.Block.Blocks.Sound.append {left right : Block.Blocks}
    (leftSound : @Block.Blocks.Sound left) (rightSound : @Block.Blocks.Sound right) :
    @Block.Blocks.Sound (Block.Blocks.append left right) := by
  refine @Block.Blocks.Sound.mk (Block.Blocks.append left right) ?_
  intro block registered
  rcases List.mem_append.mp registered with registered | registered
  · exact @Block.Blocks.Sound.related left leftSound block registered
  · exact @Block.Blocks.Sound.related right rightSound block registered

theorem _root_.RePPL.Inference.Exact.Integration.Block.Blocks.safe [Block.Blocks] [Block.Blocks.Sound]
    {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: context) (.code grade result)}
    {code : Syntax.Core.Phrase (Relation.integratorContext (bound :: context))
      (.val (Relation.integrator (.thunk grade result)))}
    (found : Block.Blocks.code? body = some code) : Meaning.Safe code Measure.Set.univ := by
  obtain ⟨block, registered, read⟩ := List.exists_of_findSome?_eq_some found
  exact (Block.Blocks.Sound.related block registered).safe read

theorem _root_.RePPL.Inference.Exact.Integration.Block.Blocks.related [Block.Blocks] [Block.Blocks.Sound]
    {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: context) (.code grade result)}
    {code : Syntax.Core.Phrase (Relation.integratorContext (bound :: context))
      (.val (Relation.integrator (.thunk grade result)))}
    (found : Block.Blocks.code? body = some code) (target : Meaning.Safe code Measure.Set.univ)
    (region : Meaning.Safe.Region (bound :: context)) (safe : Meaning.Safe body region) :
    RelatedOn region (Meaning.Safe.meaningOn body region safe)
      (Meaning.Safe.Meaning.meaning code target) := by
  obtain ⟨block, registered, read⟩ := List.exists_of_findSome?_eq_some found
  exact (Block.Blocks.Sound.related block registered).related read target region safe

/-! ## Safety of accepted code -/

/-- The code of an accepted phrase safe on a region is safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Code.Integrable.target [Block.Blocks]
    [Block.Blocks.Sound] :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      {phrase : Syntax.Core.Phrase context judgment} →
      (integrable : Code.Integrable phrase) →
      {region : Meaning.Safe.Region context} →
      Meaning.Safe phrase region →
      Meaning.Safe (Code.integrate phrase integrable) Measure.Set.univ
  | _, _, .var _, _, _, _ => Meaning.Safe.var _
  | _, _, .unit, _, _, _ => Meaning.Safe.unit
  | _, _, .bool _, _, _, _ => Meaning.Safe.bool _
  | _, _, .atom _, _, _, _ => Meaning.Safe.atom _
  | _, _, .atomEq left right, integrable, _, safe =>
      Meaning.Safe.atomEq (Code.Integrable.target (phrase := left) integrable.1 safe.atomEq_left)
        (Code.Integrable.target (phrase := right) integrable.2 safe.atomEq_right)
  | _, _, .indexEq left right, integrable, _, safe =>
      Meaning.Safe.indexEq (Code.Integrable.target (phrase := left) integrable.1 safe.indexEq_left)
        (Code.Integrable.target (phrase := right) integrable.2 safe.indexEq_right)
  | _, _, .indexArith op left right, integrable, _, safe =>
      Meaning.Safe.indexArith op
        (Code.Integrable.target (phrase := left) integrable.1 safe.indexArith_left)
        (Code.Integrable.target (phrase := right) integrable.2 safe.indexArith_right)
  | _, _, .nat _, _, _, _ => Meaning.Safe.nat _
  | _, _, .literal (.real _) _, _, _, _ => Meaning.Safe.literal _ _
  | _, _, .literal (.index _) _, _, _, _ => Meaning.Safe.literal _ _
  | _, _, .literal (.tensor _ _) _, integrable, _, _ => False.elim integrable
  | _, _, .pair left right, integrable, _, safe =>
      Meaning.Safe.pair (Code.Integrable.target (phrase := left) integrable.1 safe.pair_first)
        (Code.Integrable.target (phrase := right) integrable.2 safe.pair_second)
  | _, _, .projectFirst child, integrable, _, safe =>
      Meaning.Safe.projectFirst
        (Code.Integrable.target (phrase := child) integrable safe.projectFirst_child)
  | _, _, .projectSecond child, integrable, _, safe =>
      Meaning.Safe.projectSecond
        (Code.Integrable.target (phrase := child) integrable safe.projectSecond_child)
  | _, _, .inl child, integrable, _, safe =>
      Meaning.Safe.inl (Code.Integrable.target (phrase := child) integrable safe.inl_child)
  | _, _, .inr child, integrable, _, safe =>
      Meaning.Safe.inr (Code.Integrable.target (phrase := child) integrable safe.inr_child)
  | _, _, .valueSumCases scrutinee left right, integrable, _, safe =>
      Meaning.Safe.valueSumCases
        (Code.Integrable.target (phrase := scrutinee) integrable.1 safe.valueSumCases_scrutinee)
        (Code.Integrable.target (phrase := left) integrable.2.1 safe.valueSumCases_first)
        (Code.Integrable.target (phrase := right) integrable.2.2 safe.valueSumCases_second)
  | _, _, .lam body, integrable, region, safe =>
      Meaning.Safe.lam (Code.Integrable.target (phrase := body) integrable
        (region := region.extend _) safe.lam_body)
  | _, _, .app function argument, integrable, _, safe =>
      Meaning.Safe.app (Code.Integrable.target (phrase := function) integrable.1 safe.app_function)
        (Code.Integrable.target (phrase := argument) integrable.2 safe.app_argument)
  | _, _, .ite condition left right, integrable, _, safe =>
      Meaning.Safe.ite
        (Code.Integrable.target (phrase := condition) integrable.1 safe.ite_condition)
        (Code.Integrable.target (phrase := left) integrable.2.1 safe.ite_first)
        (Code.Integrable.target (phrase := right) integrable.2.2 safe.ite_second)
  | _, _, .nullary op, _, _, _ => nullaryCode_safe op
  | _, _, .unary op child, integrable, _, safe =>
      unaryCode_safe op (Code.Integrable.target (phrase := child) integrable safe.unary_operand)
  | _, _, .binary op left right, integrable, _, safe =>
      binaryCode_safe op (Code.Integrable.target (phrase := left) integrable.1 safe.binary_left)
        (Code.Integrable.target (phrase := right) integrable.2 safe.binary_right)
  | _, _, .reduce _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .tabulate _, integrable, _, _ => False.elim integrable
  | _, _, .tensorIndex _ _, integrable, _, _ => False.elim integrable
  | _, _, .dotGeneral _ _ _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .scatterAdd _ _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .argsNil, _, _, _ => Meaning.Safe.argsNil
  | _, _, .argsCons first rest, integrable, _, safe =>
      Meaning.Safe.argsCons
        (Code.Integrable.target (phrase := first) integrable.1 safe.argsCons_first)
        (Code.Integrable.target (phrase := rest) integrable.2 safe.argsCons_rest)
  | _, _, .ret value, integrable, _, safe =>
      retCode_safe (Code.Integrable.target (phrase := value) integrable safe.ret_value)
  | _, _, .prim .uniform arguments, integrable, _, safe =>
      blockCode_safe
        (Meaning.Safe.prim _
          (Code.Integrable.target (phrase := arguments) integrable safe.prim_arguments))
        (Meaning.Safe.var _)
  | _, _, .prim (.require (.positiveTotal _)) arguments, integrable, _, safe =>
      blockCode_safe
        (Meaning.Safe.prim _
          (Code.Integrable.target (phrase := arguments) integrable safe.prim_arguments))
        (Meaning.Safe.var _)
  | _, _, .lift body, integrable, _, safe =>
      Code.Integrable.target (phrase := body) integrable safe.lift_body
  | _, _, .bind source body, integrable, _, safe => by
      obtain ⟨sourceSafe, _, -, bodySafe, -⟩ := Meaning.Safe.bind_safe_witness safe
      exact bindCode_safe (Code.Integrable.target (phrase := source) integrable.1 sourceSafe)
        (match found : Block.Blocks.code? body with
        | some _ =>
            Code.get_of_eq (Code.bodyCode_of_block found _)
              (motive := fun code => Meaning.Safe code Measure.Set.univ) integrable.2 fun _ =>
                Block.Blocks.safe found
        | none =>
            Code.get_of_eq (Code.bodyCode_of_miss found _)
              (motive := fun code => Meaning.Safe code Measure.Set.univ) integrable.2 fun defined =>
                Code.Integrable.target (phrase := body) defined bodySafe)
  | _, _, .score weight, integrable, _, safe =>
      scoreCode_safe (Code.Integrable.target (phrase := weight) integrable safe.score_weight)
  | _, _, .sumCases scrutinee left right, integrable, _, safe =>
      sumCasesCode_safe
        (Code.Integrable.target (phrase := scrutinee) integrable.1 safe.sumCases_scrutinee)
        (Code.Integrable.target (phrase := left) integrable.2.1 safe.sumCases_first)
        (Code.Integrable.target (phrase := right) integrable.2.2 safe.sumCases_second)
  | _, _, .superpose _ _, integrable, _, _ => False.elim integrable
  | _, _, .mem _ _, integrable, _, _ => False.elim integrable
  | _, _, .memRec _ _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .vmap _ _, integrable, _, _ => False.elim integrable
  | _, _, .thunk body, integrable, _, safe =>
      Code.Integrable.target (phrase := body) integrable safe.thunk_body
  | _, _, .force child, integrable, _, safe =>
      Code.Integrable.target (phrase := child) integrable safe.force_child
  | _, _, .promote body, integrable, _, safe =>
      Code.Integrable.target (phrase := body) integrable safe.promote_body
  | _, _, .fail, _, _, _ => failCode_safe
  | _, _, .fix _ _, integrable, _, _ => False.elim integrable
  | _, _, .rankFix _ _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .foldM _ _ _, integrable, _, _ => False.elim integrable
  | _, _, .normalizeTotal _, integrable, _, _ => False.elim integrable
termination_by structural _ _ phrase => phrase

/-! ## The fundamental theorem -/

/-- The fundamental theorem's statement at one accepted phrase: on every
region where the phrase is safe, its meaning is related to its code's global
meaning. -/
abbrev Translated [Block.Blocks] {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (integrable : Code.Integrable phrase) : Prop :=
  ∀ (region : Meaning.Safe.Region context) (safe : Meaning.Safe phrase region)
    (target : Meaning.Safe (Code.integrate phrase integrable) Measure.Set.univ),
    RelatedOn region (Meaning.Safe.meaningOn phrase region safe)
      (Meaning.Safe.Meaning.meaning (Code.integrate phrase integrable) target)

/-! ### One case per construct, each from its children's cases -/

@[trust_claim] theorem translated_lam [Block.Blocks] [Block.Blocks.Sound]
    {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.lam body))
    (bodyCase : Translated body integrable) :
    Translated (Syntax.Core.Phrase.lam body) integrable := by
  intro region safe target point image environment value translated related
  have bodyTarget : Meaning.Safe (Code.integrate body integrable) Measure.Set.univ :=
    Code.Integrable.target (phrase := body) integrable safe.lam_body
  exact Relation.IJRel.congr_left (judgment := .val result)
    (Relation.IJRel.congr_right (judgment := .val result)
      (bodyCase (region.extend argument) safe.lam_body bodyTarget
        ⟨(value, point.val), point.property⟩ (translated, image) ⟨related, environment⟩)
      (Meaning.Safe.Values.lam_apply _ target bodyTarget image translated))
    (Meaning.Safe.lamOn_apply body safe safe.lam_body point value)

@[trust_claim] theorem translated_valueSumCases [Block.Blocks] [Block.Blocks.Sound]
    {left right result : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (leftBody : Syntax.Core.Phrase (left :: context) (.val result))
    (rightBody : Syntax.Core.Phrase (right :: context) (.val result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.valueSumCases scrutinee leftBody rightBody))
    (scrutineeCase : Translated scrutinee integrable.1)
    (leftCase : Translated leftBody integrable.2.1)
    (rightCase : Translated rightBody integrable.2.2) :
    Translated (Syntax.Core.Phrase.valueSumCases scrutinee leftBody rightBody) integrable := by
  intro region safe target point image environment
  have scrutineeSafe := safe.valueSumCases_scrutinee
  have leftSafe := safe.valueSumCases_first
  have rightSafe := safe.valueSumCases_second
  have scrutineeTarget := Code.Integrable.target integrable.1 scrutineeSafe
  have leftTarget := Code.Integrable.target integrable.2.1 leftSafe
  have rightTarget := Code.Integrable.target integrable.2.2 rightSafe
  have related : Relation.IJRel (.val (.sum left right))
      (Meaning.Safe.meaningOn scrutinee region scrutineeSafe point)
      (Meaning.Safe.Meaning.meaning ((Code.integratorCode scrutinee).get integrable.1)
        scrutineeTarget image) :=
    scrutineeCase region scrutineeSafe scrutineeTarget point image environment
  refine Relation.IJRel.congr_right (judgment := .val result) ?_
    (Meaning.Safe.Values.valueSumCases_apply _ _ _ target scrutineeTarget leftTarget rightTarget
      image)
  rw [Meaning.Space.Operations.sumCases_apply]
  cases tagged : Meaning.Safe.meaningOn scrutinee region scrutineeSafe point with
  | inl value =>
      rw [tagged] at related
      split
      next translated code =>
        erw [code] at related
        cases related with
        | inl related =>
            exact Relation.IJRel.congr_left (judgment := .val result)
              (leftCase _ leftSafe leftTarget _ (_, image) ⟨related, environment⟩)
              (Meaning.Safe.Region.valueSumCasesOn_left scrutinee leftBody rightBody safe scrutineeSafe leftSafe point tagged)
      next translated code =>
        erw [code] at related
        cases related
  | inr value =>
      rw [tagged] at related
      split
      next translated code =>
        erw [code] at related
        cases related
      next translated code =>
        erw [code] at related
        cases related with
        | inr related =>
            exact Relation.IJRel.congr_left (judgment := .val result)
              (rightCase _ rightSafe rightTarget _ (_, image) ⟨related, environment⟩)
              (Meaning.Safe.Region.valueSumCasesOn_right scrutinee leftBody rightBody safe scrutineeSafe rightSafe point
                tagged)

@[trust_claim] theorem translated_ite [Block.Blocks] [Block.Blocks.Sound] {result : Syntax.Type.Ty}
    (condition : Syntax.Core.Phrase context (.val .bool))
    (left right : Syntax.Core.Phrase context (.val result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.ite condition left right))
    (conditionCase : Translated condition integrable.1) (leftCase : Translated left integrable.2.1)
    (rightCase : Translated right integrable.2.2) :
    Translated (Syntax.Core.Phrase.ite condition left right) integrable := by
  intro region safe target point image environment
  have conditionSafe := safe.ite_condition
  have leftSafe := safe.ite_first
  have rightSafe := safe.ite_second
  have conditionTarget := Code.Integrable.target integrable.1 conditionSafe
  have leftTarget := Code.Integrable.target integrable.2.1 leftSafe
  have rightTarget := Code.Integrable.target integrable.2.2 rightSafe
  have equal : Meaning.Safe.meaningOn condition region conditionSafe point =
      Meaning.Safe.Meaning.meaning (Code.integrate condition integrable.1) conditionTarget image :=
    conditionCase region conditionSafe conditionTarget point image environment
  refine Relation.IJRel.congr_right (judgment := .val result) ?_
    (Meaning.Safe.Values.ite_apply _ _ _ target conditionTarget leftTarget rightTarget image)
  erw [← equal]
  cases holds : Meaning.Safe.meaningOn condition region conditionSafe point with
  | true =>
      exact Relation.IJRel.congr_left (judgment := .val result)
        (leftCase _ leftSafe leftTarget _ image environment)
        (Meaning.Safe.Region.iteOn_true condition left right safe conditionSafe leftSafe point
          holds)
  | false =>
      exact Relation.IJRel.congr_left (judgment := .val result)
        (rightCase _ rightSafe rightTarget _ image environment)
        (Meaning.Safe.Region.iteOn_false condition left right safe conditionSafe rightSafe point
          holds)

@[trust_claim] theorem translated_uniform [Block.Blocks] [Block.Blocks.Sound]
    (arguments : Syntax.Core.Phrase context (.args []))
    (integrable : Code.Integrable (Syntax.Core.Phrase.prim .uniform arguments)) :
    Translated (Syntax.Core.Phrase.prim .uniform arguments) integrable := by
  intro region safe target point image _
  have argumentsTarget : Meaning.Safe (Code.integrate arguments integrable) Measure.Set.univ :=
    Code.Integrable.target (phrase := arguments) integrable safe.prim_arguments
  have lawSafe := Meaning.Safe.prim .uniform argumentsTarget
  exact block_related (Syntax.Core.Phrase.prim .uniform (Code.integrate arguments integrable))
    (Syntax.Core.Phrase.var Syntax.Core.Var.head) lawSafe (Meaning.Safe.var _) target
    (Hom.identity (Meaning.Space.Types.space (.real .unitInterval))) (fun _ => rfl)
    (fun _ _ _ => Meaning.Safe.Values.var_apply _ _ _) image
    ((Meaning.Safe.primOn_apply _ _ safe safe.prim_arguments point).trans
      (Meaning.Safe.Rules.prim_apply _ _ lawSafe argumentsTarget image).symm)

@[trust_claim] theorem translated_required [Block.Blocks] [Block.Blocks.Sound]
    (shape : Syntax.Type.Shape)
    (arguments : Syntax.Core.Phrase context (.args [.tensor shape (.real .nonneg)]))
    (integrable : Code.Integrable
      (Syntax.Core.Phrase.prim (.require (.positiveTotal shape)) arguments))
    (argumentsCase : Translated arguments integrable) :
    Translated (Syntax.Core.Phrase.prim (.require (.positiveTotal shape)) arguments)
      integrable := by
  intro region safe target point image environment
  have argumentsSafe := safe.prim_arguments
  have argumentsTarget : Meaning.Safe (Code.integrate arguments integrable) Measure.Set.univ :=
    Code.Integrable.target (phrase := arguments) integrable argumentsSafe
  have lawSafe := Meaning.Safe.prim (.require (.positiveTotal shape)) argumentsTarget
  have related := argumentsCase region argumentsSafe argumentsTarget point image environment
  exact block_related
    (Syntax.Core.Phrase.prim (.require (.positiveTotal shape))
      (Code.integrate arguments integrable))
    (Syntax.Core.Phrase.var Syntax.Core.Var.head) lawSafe (Meaning.Safe.var _) target
    (Hom.identity (Meaning.Space.Types.space (.tensor shape (.real .nonneg)))) (fun _ _ => rfl)
    (fun _ _ _ => Meaning.Safe.Values.var_apply _ _ _) image
    ((Meaning.Safe.primOn_apply _ _ safe argumentsSafe point).trans
      ((congrArg (Meaning.Space.Primitive.primitiveValue (.require (.positiveTotal shape)))
          (Prod.ext (Hom.ext related.1) rfl)).trans
        (Meaning.Safe.Rules.prim_apply _ _ lawSafe argumentsTarget image).symm))

/-- The bind case, given its body's case on every region: the source is related
at the point, and the body on the bind's continuation region, which carries all
of the source's mass. -/
@[trust_claim] theorem translated_bind [Block.Blocks] [Block.Blocks.Sound]
    {first result : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.bind source body))
    (sourceCase : Translated source integrable.1)
    (bodyTarget : ∀ {region : Meaning.Safe.Region (first :: context)},
      Meaning.Safe body region →
        Meaning.Safe ((Code.bodyCode body fun _ => Code.integratorCode body).get integrable.2)
          Measure.Set.univ)
    (bodyCase : ∀ (region : Meaning.Safe.Region (first :: context))
      (safe : Meaning.Safe body region)
      (target : Meaning.Safe
        ((Code.bodyCode body fun _ => Code.integratorCode body).get integrable.2) Measure.Set.univ),
      RelatedOn region (Meaning.Safe.meaningOn body region safe)
        (Meaning.Safe.Meaning.meaning
          ((Code.bodyCode body fun _ => Code.integratorCode body).get integrable.2) target)) :
    Translated (Syntax.Core.Phrase.bind source body) integrable := by
  intro region safe target point image environment
  obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ := Meaning.Safe.bind_safe_witness safe
  have sourceTarget := Code.Integrable.target integrable.1 sourceSafe
  have codeTarget := bodyTarget bodySafe
  have bodyRelated := bodyCase continuation bodySafe codeTarget
  refine Relation.IJRel.congr_right (judgment := .code (Syntax.Type.Grade.join left right) result)
    ?_
    (Hom.ext fun continuation =>
      bindCode_apply _ _ sourceTarget codeTarget target image continuation)
  show Relation.Integrates (Relation.IRel result)
    (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join left right)
      (Meaning.Space.Types.space result)
      (Meaning.Safe.meaningOn (Syntax.Core.Phrase.bind source body) region safe point))
    _
  rw [Meaning.Safe.Meaning.bind_glue source body safe sourceSafe measurable bodySafe mass point,
    SFinite.glue, SFinite.bindContext_apply]
  refine Laws.integrates_bind image
    (sourceCase region sourceSafe sourceTarget point image environment)
    (SFinite.regionSection_measurable measurable point) (mass point)
    fun value member translated related => ?_
  rw [Space.curry_apply, SFinite.extendZero_inside measurable _ _ member]
  exact bodyRelated (region.bindMap continuation ⟨(point, value), member⟩) (translated, image)
    ⟨related, environment⟩

@[trust_claim] theorem translated_sumCases [Block.Blocks] [Block.Blocks.Sound]
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (leftBody : Syntax.Core.Phrase (left :: context) (.code grade result))
    (rightBody : Syntax.Core.Phrase (right :: context) (.code grade result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.sumCases scrutinee leftBody rightBody))
    (scrutineeCase : Translated scrutinee integrable.1)
    (leftCase : Translated leftBody integrable.2.1)
    (rightCase : Translated rightBody integrable.2.2) :
    Translated (Syntax.Core.Phrase.sumCases scrutinee leftBody rightBody) integrable := by
  intro region safe target point image environment
  have scrutineeSafe := safe.sumCases_scrutinee
  have leftSafe := safe.sumCases_first
  have rightSafe := safe.sumCases_second
  have scrutineeTarget := Code.Integrable.target integrable.1 scrutineeSafe
  have leftTarget := Code.Integrable.target integrable.2.1 leftSafe
  have rightTarget := Code.Integrable.target integrable.2.2 rightSafe
  have related : Relation.IJRel (.val (.sum left right))
      (Meaning.Safe.meaningOn scrutinee region scrutineeSafe point)
      (Meaning.Safe.Meaning.meaning ((Code.integratorCode scrutinee).get integrable.1)
        scrutineeTarget image) :=
    scrutineeCase region scrutineeSafe scrutineeTarget point image environment
  refine Relation.IJRel.congr_right (judgment := .code grade result) ?_
    (Hom.ext fun continuation =>
      sumCasesCode_apply _ _ _ scrutineeTarget leftTarget rightTarget target image continuation)
  rw [Meaning.Space.Operations.sumCases_apply]
  cases tagged : Meaning.Safe.meaningOn scrutinee region scrutineeSafe point with
  | inl value =>
      rw [tagged] at related
      split
      next translated code =>
        erw [code] at related
        cases related with
        | inl related =>
            exact Relation.IJRel.congr_left (judgment := .code grade result)
              (leftCase _ leftSafe leftTarget _ (_, image) ⟨related, environment⟩)
              (Meaning.Safe.Region.sumCasesOn_left scrutinee leftBody rightBody safe scrutineeSafe leftSafe point tagged)
      next translated code =>
        erw [code] at related
        cases related
  | inr value =>
      rw [tagged] at related
      split
      next translated code =>
        erw [code] at related
        cases related
      next translated code =>
        erw [code] at related
        cases related with
        | inr related =>
            exact Relation.IJRel.congr_left (judgment := .code grade result)
              (rightCase _ rightSafe rightTarget _ (_, image) ⟨related, environment⟩)
              (Meaning.Safe.Region.sumCasesOn_right scrutinee leftBody rightBody safe scrutineeSafe rightSafe point tagged)

@[trust_claim] theorem translated_promote [Block.Blocks] {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .sfin result))
    (integrable : Code.Integrable (Syntax.Core.Phrase.promote body))
    (bodyCase : Translated body integrable) :
    Translated (Syntax.Core.Phrase.promote body) integrable := by
  intro region safe target point image environment
  have bodySafe := safe.promote_body
  show Relation.Integrates (Relation.IRel result)
    (SFinite.ofProbability
      (Meaning.Safe.meaningOn (Syntax.Core.Code.promote body) region safe point))
    _
  rw [Meaning.Safe.promoteOn_apply body safe bodySafe point]
  exact bodyCase region bodySafe target point image environment

theorem lift_refl {Sorts : Type} {signature : Probability.Signature Sorts}
    {Field : ∀ sort, signature.Ctor sort → Type}
    {relation : ∀ sort ctor, Field sort ctor → Field sort ctor → Prop}
    (reflexive : ∀ sort ctor field, relation sort ctor field field) :
    ∀ {sort : Sorts} (tree : Probability.Tree signature Field sort),
      Probability.Tree.Lift relation tree tree := by
  intro sort tree
  induction tree with
  | node ctor field children induction => exact .node ctor (reflexive _ ctor field) induction

theorem indexList_related (shape : Syntax.Type.Shape)
    (value : (Meaning.Space.Types.space (.list (.index shape))).Carrier) :
    Relation.IRel (.list (.index shape)) value value := by
  refine lift_refl (fun sort ctor field => ?_) value
  cases sort with
  | succ sort => exact ctor.elim0
  | zero =>
      rcases ctor with ⟨ctor, bound⟩
      cases ctor with
      | zero => rfl
      | succ ctor =>
          cases ctor with
          | zero => rfl
          | succ ctor =>
              change ctor + 2 < 2 at bound
              omega

/-- The integrator's fundamental theorem: on every region where an accepted
phrase is safe, its meaning and its code's global meaning send each point of
the region and each related environment to related results. At code this says
the code integrates every continuation that agrees with a test on a support of
the law. -/
@[trust_claim] theorem integrate_related [Block.Blocks] [Block.Blocks.Sound] :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      (integrable : Code.Integrable phrase) →
      Translated phrase integrable
  | _, _, .var boundVar, _ =>
      fun _ safe target point image environment =>
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IJRel.congr_right (judgment := .val _)
            (Relation.IRel.lookup boundVar point.val image environment)
            (Meaning.Safe.Values.var_apply _ target image))
          (Meaning.Safe.varOn_apply _ safe point)
  | _, _, .unit, _ => fun _ _ _ _ _ _ => rfl
  | _, _, .bool _, _ =>
      fun _ safe target point _ _ =>
        (Meaning.Safe.boolOn_apply _ safe point).trans
          (Meaning.Safe.Rules.bool_apply _ target _).symm
  | _, _, .atom _, _ =>
      fun _ safe target point _ _ =>
        (Meaning.Safe.atomOn_apply _ safe point).trans
          (Meaning.Safe.Rules.atom_apply _ target _).symm
  | _, _, .atomEq left right, integrable =>
      fun region safe target point image environment =>
        have leftTarget := Code.Integrable.target (phrase := left) integrable.1 safe.atomEq_left
        have rightTarget := Code.Integrable.target (phrase := right) integrable.2 safe.atomEq_right
        Relation.IJRel.congr_left (judgment := .val .bool)
          (Relation.IJRel.congr_right (judgment := .val .bool)
            (atomEq_related
              (integrate_related left integrable.1 region safe.atomEq_left leftTarget point image
                environment)
              (integrate_related right integrable.2 region safe.atomEq_right rightTarget point image
                environment))
            (Meaning.Safe.Rules.atomEq_apply _ _ target leftTarget rightTarget _))
          (Meaning.Safe.atomEqOn_apply _ _ safe safe.atomEq_left safe.atomEq_right point)
  | _, _, .indexEq left right, integrable =>
      fun region safe target point image environment =>
        have leftTarget := Code.Integrable.target (phrase := left) integrable.1 safe.indexEq_left
        have rightTarget := Code.Integrable.target (phrase := right) integrable.2 safe.indexEq_right
        Relation.IJRel.congr_left (judgment := .val .bool)
          (Relation.IJRel.congr_right (judgment := .val .bool)
            (indexEq_related
              (integrate_related left integrable.1 region safe.indexEq_left leftTarget point image
                environment)
              (integrate_related right integrable.2 region safe.indexEq_right rightTarget point
                image environment))
            (Meaning.Safe.Rules.indexEq_apply _ _ target leftTarget rightTarget _))
          (Meaning.Safe.indexEqOn_apply _ _ safe safe.indexEq_left safe.indexEq_right point)
  | _, _, .indexArith op left right, integrable =>
      fun region safe target point image environment =>
        have leftTarget := Code.Integrable.target (phrase := left) integrable.1 safe.indexArith_left
        have rightTarget :=
          Code.Integrable.target (phrase := right) integrable.2 safe.indexArith_right
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IJRel.congr_right (judgment := .val _)
            (indexArith_related op
              (integrate_related left integrable.1 region safe.indexArith_left leftTarget point
                image environment)
              (integrate_related right integrable.2 region safe.indexArith_right rightTarget point
                image environment))
            (Meaning.Safe.Rules.indexArith_apply op _ _ target leftTarget rightTarget _))
          (Meaning.Safe.indexArithOn_apply op _ _ safe safe.indexArith_left safe.indexArith_right
            point)
  | _, _, .nat _, _ =>
      fun _ safe target point _ _ =>
        (Meaning.Safe.natOn_apply _ safe point).trans (Meaning.Safe.Rules.nat_apply _ target _).symm
  | _, _, .literal (.real _) _, _ =>
      fun _ safe target point _ _ =>
        (Meaning.Safe.literalOn_apply _ _ safe point).trans
          (Meaning.Safe.Rules.literal_apply _ _ target _).symm
  | _, _, .literal (.index _) _, _ =>
      fun _ safe target point _ _ =>
        (Meaning.Safe.literalOn_apply _ _ safe point).trans
          (Meaning.Safe.Rules.literal_apply _ _ target _).symm
  | _, _, .literal (.tensor _ _) _, integrable => False.elim integrable
  | _, _, .pair left right, integrable =>
      fun region safe target point image environment =>
        have leftTarget := Code.Integrable.target (phrase := left) integrable.1 safe.pair_first
        have rightTarget := Code.Integrable.target (phrase := right) integrable.2 safe.pair_second
        have leftRelated := integrate_related left integrable.1 region safe.pair_first leftTarget
          point image environment
        have rightRelated := integrate_related right integrable.2 region safe.pair_second
          rightTarget point image environment
        Relation.IJRel.congr_left (judgment := .val (.product _ _))
          (Relation.IJRel.congr_right (judgment := .val (.product _ _))
            (show Relation.IJRel (.val (.product _ _)) (_, _) (_, _)
              from ⟨leftRelated, rightRelated⟩)
            (Meaning.Safe.Rules.pair_apply _ _ target leftTarget rightTarget _))
          (Meaning.Safe.pairOn_apply _ _ safe safe.pair_first safe.pair_second point)
  | _, _, .projectFirst child, integrable =>
      fun region safe target point image environment =>
        have childTarget :=
          Code.Integrable.target (phrase := child) integrable safe.projectFirst_child
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IJRel.congr_right (judgment := .val _)
            ((integrate_related child integrable region safe.projectFirst_child childTarget point
              image environment).1)
            (Meaning.Safe.Rules.projectFirst_apply _ target childTarget _))
          (Meaning.Safe.projectFirstOn_apply _ safe safe.projectFirst_child point)
  | _, _, .projectSecond child, integrable =>
      fun region safe target point image environment =>
        have childTarget :=
          Code.Integrable.target (phrase := child) integrable safe.projectSecond_child
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IJRel.congr_right (judgment := .val _)
            ((integrate_related child integrable region safe.projectSecond_child childTarget point
              image environment).2)
            (Meaning.Safe.Rules.projectSecond_apply _ target childTarget _))
          (Meaning.Safe.projectSecondOn_apply _ safe safe.projectSecond_child point)
  | _, _, .inl child, integrable =>
      fun region safe target point image environment =>
        have childTarget := Code.Integrable.target (phrase := child) integrable safe.inl_child
        Relation.IJRel.congr_left (judgment := .val (.sum _ _))
          (Relation.IJRel.congr_right (judgment := .val (.sum _ _))
            (Sum.LiftRel.inl (integrate_related child integrable region safe.inl_child childTarget
              point image environment))
            (Meaning.Safe.Rules.inl_apply _ target childTarget _))
          (Meaning.Safe.inlOn_apply _ safe safe.inl_child point)
  | _, _, .inr child, integrable =>
      fun region safe target point image environment =>
        have childTarget := Code.Integrable.target (phrase := child) integrable safe.inr_child
        Relation.IJRel.congr_left (judgment := .val (.sum _ _))
          (Relation.IJRel.congr_right (judgment := .val (.sum _ _))
            (Sum.LiftRel.inr (integrate_related child integrable region safe.inr_child childTarget
              point image environment))
            (Meaning.Safe.Rules.inr_apply _ target childTarget _))
          (Meaning.Safe.inrOn_apply _ safe safe.inr_child point)
  | _, _, .valueSumCases scrutinee left right, integrable =>
      translated_valueSumCases scrutinee left right integrable
        (integrate_related scrutinee integrable.1) (integrate_related left integrable.2.1)
        (integrate_related right integrable.2.2)
  | _, _, .lam body, integrable =>
      translated_lam body integrable (integrate_related body integrable)
  | _, _, .app function argument, integrable =>
      fun region safe target point image environment =>
        have functionTarget :=
          Code.Integrable.target (phrase := function) integrable.1 safe.app_function
        have argumentTarget :=
          Code.Integrable.target (phrase := argument) integrable.2 safe.app_argument
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IJRel.congr_right (judgment := .val _)
            (integrate_related function integrable.1 region safe.app_function functionTarget point
              image environment _ _
              (integrate_related argument integrable.2 region safe.app_argument argumentTarget point
                image environment))
            (Meaning.Safe.Values.app_apply _ _ target functionTarget argumentTarget _))
          (Meaning.Safe.appOn_apply _ _ safe safe.app_function safe.app_argument point)
  | _, _, .ite condition left right, integrable =>
      translated_ite condition left right integrable (integrate_related condition integrable.1)
        (integrate_related left integrable.2.1) (integrate_related right integrable.2.2)
  | _, _, .nullary op, _ =>
      fun _ safe target point _ _ => by
        cases op with
        | pi =>
            exact (Meaning.Safe.nullaryOn_apply _ safe point).trans
              (Meaning.Safe.Rules.nullary_apply _ target _).symm
        | positions shape =>
            refine (?_ : ∀ value image, value = image →
                Relation.IRel (.list (.index shape)) value image) _ _
              ((Meaning.Safe.nullaryOn_apply _ safe point).trans
                (Meaning.Safe.Rules.nullary_apply _ target _).symm)
            intro value image equal
            subst equal
            exact indexList_related shape value
  | _, _, .unary op child, integrable =>
      fun region safe target point image environment =>
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IRel.unary op target image
            (integrate_related child integrable region safe.unary_operand
              (Code.Integrable.target (phrase := child) integrable safe.unary_operand) point image
              environment))
          (Meaning.Safe.unaryOn_apply _ _ safe safe.unary_operand point)
  | _, _, .binary op left right, integrable =>
      fun region safe target point image environment =>
        Relation.IJRel.congr_left (judgment := .val _)
          (Relation.IRel.binary op target image
            (integrate_related left integrable.1 region safe.binary_left
              (Code.Integrable.target (phrase := left) integrable.1 safe.binary_left) point image
              environment)
            (integrate_related right integrable.2 region safe.binary_right
              (Code.Integrable.target (phrase := right) integrable.2 safe.binary_right) point image
              environment))
          (Meaning.Safe.binaryOn_apply _ _ _ safe safe.binary_left safe.binary_right point)
  | _, _, .reduce _ _ _, integrable => False.elim integrable
  | _, _, .tabulate _, integrable => False.elim integrable
  | _, _, .tensorIndex _ _, integrable => False.elim integrable
  | _, _, .dotGeneral _ _ _ _ _, integrable => False.elim integrable
  | _, _, .scatterAdd _ _ _ _, integrable => False.elim integrable
  | _, _, .argsNil, _ => fun _ _ _ _ _ _ => trivial
  | _, _, .argsCons first rest, integrable =>
      fun region safe target point image environment =>
        have leftTarget := Code.Integrable.target (phrase := first) integrable.1 safe.argsCons_first
        have rightTarget := Code.Integrable.target (phrase := rest) integrable.2 safe.argsCons_rest
        have leftRelated := integrate_related first integrable.1 region safe.argsCons_first
          leftTarget point image environment
        have rightRelated := integrate_related rest integrable.2 region safe.argsCons_rest
          rightTarget point image environment
        Relation.IJRel.congr_left (judgment := .args (_ :: _))
          (Relation.IJRel.congr_right (judgment := .args (_ :: _))
            (show Relation.IJRel (.args (_ :: _)) (_, _) (_, _) from ⟨leftRelated, rightRelated⟩)
            (Meaning.Safe.Rules.argsCons_apply _ _ target leftTarget rightTarget _))
          (Meaning.Safe.argsConsOn_apply _ _ safe safe.argsCons_first safe.argsCons_rest point)
  | _, _, .ret value, integrable =>
      fun region safe target point image environment =>
        have valueTarget := Code.Integrable.target (phrase := value) integrable safe.ret_value
        Relation.IJRel.congr_left (judgment := .code .prob _)
          (Laws.integrates_ret
            (integrate_related value integrable region safe.ret_value valueTarget point image
              environment)
            fun continuation => retCode_apply _ valueTarget target image continuation)
          (Meaning.Safe.ret_apply _ safe point)
  | _, _, .prim .uniform arguments, integrable => translated_uniform arguments integrable
  | _, _, .prim (.require (.positiveTotal shape)) arguments, integrable =>
      translated_required shape arguments integrable (integrate_related arguments integrable)
  | _, _, .lift body, integrable =>
      fun region safe target point image environment => by
        rw [Meaning.Safe.lift_apply _ safe point]
        exact integrate_related body integrable region safe.lift_body target point image environment
  | _, _, .bind source body, integrable =>
      match found : Block.Blocks.code? body with
      | some _ =>
          translated_bind source body integrable (integrate_related source integrable.1)
            (fun _ =>
              Code.get_of_eq (Code.bodyCode_of_block found _)
                (motive := fun code => Meaning.Safe code Measure.Set.univ) integrable.2 fun _ =>
                  Block.Blocks.safe found)
            (Code.get_of_eq (Code.bodyCode_of_block found _)
              (motive := fun code =>
                ∀ (region : Meaning.Safe.Region _) (safe : Meaning.Safe body region)
                  (codeSafe : Meaning.Safe code Measure.Set.univ),
                  RelatedOn region (Meaning.Safe.meaningOn body region safe)
                    (Meaning.Safe.Meaning.meaning code codeSafe))
              integrable.2 fun _ region safe codeSafe =>
                Block.Blocks.related found codeSafe region safe)
      | none =>
          have bodyIntegrable : Code.Integrable body :=
            (congrArg Meaning.Space.Values.Denotation.Dom (Code.bodyCode_of_miss found _)).mp
              integrable.2
          translated_bind source body integrable (integrate_related source integrable.1)
            (fun bodySafe =>
              Code.get_of_eq (Code.bodyCode_of_miss found _)
                (motive := fun code => Meaning.Safe code Measure.Set.univ) integrable.2
                fun defined => Code.Integrable.target defined bodySafe)
            (Code.get_of_eq (Code.bodyCode_of_miss found _)
              (motive := fun code =>
                ∀ (region : Meaning.Safe.Region _) (safe : Meaning.Safe body region)
                  (codeSafe : Meaning.Safe code Measure.Set.univ),
                  RelatedOn region (Meaning.Safe.meaningOn body region safe)
                    (Meaning.Safe.Meaning.meaning code codeSafe))
              integrable.2 fun defined => integrate_related body defined)
  | _, _, .score weight, integrable =>
      fun region safe target point image environment => by
        have weightTarget := Code.Integrable.target (phrase := weight) integrable safe.score_weight
        have equal : Meaning.Safe.meaningOn weight region safe.score_weight point =
            Meaning.Safe.Meaning.meaning (Code.integrate weight integrable) weightTarget image :=
          integrate_related weight integrable region safe.score_weight weightTarget point image
            environment
        rw [Meaning.Safe.scoreOn_apply _ safe safe.score_weight point, equal]
        exact Laws.integrates_score fun continuation =>
          (scoreCode_apply _ weightTarget target image continuation).trans
            (Relation.cpsScore_apply _ image continuation)
  | _, _, .sumCases scrutinee left right, integrable =>
      translated_sumCases scrutinee left right integrable (integrate_related scrutinee integrable.1)
        (integrate_related left integrable.2.1) (integrate_related right integrable.2.2)
  | _, _, .superpose _ _, integrable => False.elim integrable
  | _, _, .mem _ _, integrable => False.elim integrable
  | _, _, .memRec _ _ _ _, integrable => False.elim integrable
  | _, _, .vmap _ _, integrable => False.elim integrable
  | _, _, .thunk body, integrable =>
      fun region safe target point image environment => by
        rw [Meaning.Safe.thunkOn_apply _ safe safe.thunk_body point]
        exact integrate_related body integrable region safe.thunk_body target point image
          environment
  | _, _, .force child, integrable =>
      fun region safe target point image environment => by
        rw [Meaning.Safe.forceOn_apply _ safe safe.force_child point]
        exact integrate_related child integrable region safe.force_child target point image
          environment
  | _, _, .promote body, integrable =>
      translated_promote body integrable (integrate_related body integrable)
  | _, _, .fail, _ =>
      fun _ safe target point image _ => by
        rw [Meaning.Safe.failOn_apply safe point]
        exact Laws.integrates_zero fun continuation => failCode_apply target image continuation
  | _, _, .fix _ _, integrable => False.elim integrable
  | _, _, .rankFix _ _ _ _, integrable => False.elim integrable
  | _, _, .foldM _ _ _, integrable => False.elim integrable
  | _, _, .normalizeTotal _, integrable => False.elim integrable
termination_by structural _ _ phrase => phrase

/-- The fundamental theorem everywhere: an accepted phrase safe everywhere and
its code send related environments to related global meanings. -/
@[trust_claim] theorem integrate_related_everywhere [Block.Blocks] [Block.Blocks.Sound]
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (integrable : Code.Integrable phrase) (safe : Meaning.Safe phrase Measure.Set.univ)
    (target : Meaning.Safe (Code.integrate phrase integrable) Measure.Set.univ) :
    Relation.Related (Meaning.Safe.Meaning.meaning phrase safe)
      (Meaning.Safe.Meaning.meaning (Code.integrate phrase integrable) target) :=
  fun input image environment =>
    Relation.IJRel.congr_left
      (integrate_related phrase integrable Measure.Set.univ safe target ⟨input, trivial⟩ image
        environment)
      (Meaning.Safe.Meaning.meaning_apply _ _ _)

/-- The closed reading: a closed safe program's code takes each continuation
that reads related values as a test to the test's integral against the
program's law. At a ground result type the relation is equality. -/
@[trust_claim] theorem integrate_closed [Block.Blocks] [Block.Blocks.Sound]
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase [] (.code grade ty)) (integrable : Code.Integrable phrase)
    (safe : Meaning.Safe phrase Measure.Set.univ)
    (test : Hom (Meaning.Space.Types.space ty) SFinite.weightSpace)
    (continuation : (Relation.continuations ty).Carrier)
    (agree : ∀ value translated,
      Relation.IRel ty value translated →
        SFinite.mass (Meaning.Space.Types.space .unit) (continuation translated) = test value) :
    SFinite.mass (Meaning.Space.Types.space .unit)
        (Hom.toFun
          (Meaning.Safe.Meaning.meaning (Code.integrate phrase integrable)
            (Code.Integrable.target integrable safe) ())
          continuation) =
      Measure.lintegral
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning phrase safe ())).val
        test :=
  Relation.Integrates.global
    (integrate_related_everywhere phrase integrable safe (Code.Integrable.target integrable safe) ()
      () trivial)
    test continuation agree

end RePPL.Inference.Exact.Integration.Sound
