import RePPL.Ch.HigherOrder.Integration.Code
import RePPL.Ch.HigherOrder.Integration.Laws
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.Renaming
import Trust.Claim

set_option autoImplicit false

/-!
# The integrator's fundamental theorem

`integrate_related` says that every phrase the translation accepts means
something related, under `IRel`, to the meaning of its integrator code. The
proof is by induction on the phrase and does not use substitution: environments
are related, not substituted, as in the first fundamental lemma of the
integrator translation.

Each code form in `Code` denotes the operator its rule names. `retCode` denotes
`cpsReturn`, `bindCode` denotes `cpsBind`, `scoreCode` denotes `cpsScore`,
`blockCode` denotes an `expectation` block, and `sumCasesCode` denotes the case
split of its translated branches. Renaming a child under the continuation
binder leaves its meaning unchanged (`interpret_rename_at`). Each case of the
induction is a rule after one of these rewrites.

The closed reading is the theorem at the empty environment
(`integrate_closed`). A closed program's code takes every continuation that
reads related values as a test to that test's integral against the program's
law. At a ground type the relation is equality, so the continuation is just
the test.
-/

namespace RePPL.Ch.HigherOrder.Integration

open Problib Problib.QuasiBorel

variable {context : Ctx}

/-! ## Children under the continuation binder -/

@[trust_claim] theorem interpret_weaken {bound : Ty} {judgment : Judgment}
    (phrase : Phrase context judgment) (interpretable : Interpretable phrase)
    (head : (space bound).Carrier) (image : (environment context).Carrier) :
    interpret (phrase.rename (Renaming.weaken bound)) (Interpretable.rename interpretable _)
        (head, image) =
      interpret phrase interpretable image :=
  interpret_rename_at phrase interpretable (target := bound :: context) _ _ (head, image) image
    fun _ => rfl

@[trust_claim] theorem interpret_lift_weaken {bound first : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: context) judgment) (interpretable : Interpretable phrase)
    (value : (space first).Carrier) (head : (space bound).Carrier)
    (image : (environment context).Carrier) :
    interpret (phrase.rename (Renaming.lift (Renaming.weaken bound)))
        (Interpretable.rename interpretable _) (value, head, image) =
      interpret phrase interpretable (value, image) :=
  interpret_rename_at phrase interpretable (target := first :: bound :: context) _ _
    (value, head, image) (value, image)
    (renamed_agreement (Renaming.weaken bound) (head, image) image (fun _ => rfl) value)

/-! ## The code forms have meanings -/

@[trust_claim] theorem retCode_interpretable {ty : Ty} {value : Phrase context (.val (integrator ty))}
    (interpretable : Interpretable value) : Interpretable (retCode value) :=
  ⟨trivial, Interpretable.rename interpretable _⟩

@[trust_claim] theorem bindCode_interpretable {first result : Ty} {left right : Grade}
    {source : Phrase context (.val (integrator (.thunk left first)))}
    {body : Phrase (integrator first :: context) (.val (integrator (.thunk right result)))}
    (sourceReady : Interpretable source) (bodyReady : Interpretable body) :
    Interpretable (bindCode source body) :=
  ⟨Interpretable.rename sourceReady _, Interpretable.rename bodyReady _, trivial⟩

@[trust_claim] theorem blockCode_interpretable {ty : Ty} {law : Phrase context (.code .prob ty)}
    {read : Phrase (ty :: continuationType ty :: context) (.val (integrator ty))}
    (lawReady : Interpretable law) (readReady : Interpretable read) :
    Interpretable (blockCode law read) :=
  ⟨Interpretable.rename lawReady _, trivial, readReady⟩

@[trust_claim] theorem scoreCode_interpretable {weight : Phrase context (.val .nnreal)}
    (weightReady : Interpretable weight) : Interpretable (scoreCode weight) :=
  ⟨Interpretable.rename weightReady _, trivial, trivial⟩

@[trust_claim] theorem sumCasesCode_interpretable {left right result : Ty} {grade : Grade}
    {scrutinee : Phrase context (.val (.sum (integrator left) (integrator right)))}
    {leftBody : Phrase (integrator left :: context) (.val (integrator (.thunk grade result)))}
    {rightBody : Phrase (integrator right :: context) (.val (integrator (.thunk grade result)))}
    (scrutineeReady : Interpretable scrutinee) (leftReady : Interpretable leftBody)
    (rightReady : Interpretable rightBody) :
    Interpretable (sumCasesCode scrutinee leftBody rightBody) :=
  ⟨Interpretable.rename scrutineeReady _, ⟨Interpretable.rename leftReady _, trivial⟩,
    Interpretable.rename rightReady _, trivial⟩

@[trust_claim] theorem nullaryCode_interpretable {result : Ty} (op : NullaryOp result) :
    Interpretable (nullaryCode (context := context) op) := by
  cases op
  exact trivial

@[trust_claim] theorem unaryCode_interpretable {operand result : Ty} (op : UnaryOp operand result)
    {child : Phrase context (.val (integrator operand))} (ready : Interpretable child) :
    Interpretable (unaryCode op child) := by
  cases op <;> exact ready

@[trust_claim] theorem binaryCode_interpretable {left right result : Ty}
    (op : BinaryOp left right result) {first : Phrase context (.val (integrator left))}
    {second : Phrase context (.val (integrator right))} (firstReady : Interpretable first)
    (secondReady : Interpretable second) : Interpretable (binaryCode op first second) := by
  cases op <;> exact ⟨firstReady, secondReady⟩

/-! ## The code forms denote the operators -/

@[trust_claim] theorem retCode_apply {ty : Ty} (value : Phrase context (.val (integrator ty)))
    (interpretable : Interpretable value) (target : Interpretable (retCode value))
    (image : (environment context).Carrier) (continuation : (continuations ty).Carrier) :
    interpret (retCode value) target image continuation =
      cpsReturn .prob (interpret value interpretable) image continuation :=
  congrArg (fun translated : (space (integrator ty)).Carrier => continuation translated)
    (interpret_weaken (bound := continuationType ty) value interpretable continuation image)

@[trust_claim] theorem bindCode_apply {first result : Ty} {left right : Grade}
    (source : Phrase context (.val (integrator (.thunk left first))))
    (body : Phrase (integrator first :: context) (.val (integrator (.thunk right result))))
    (sourceReady : Interpretable source) (bodyReady : Interpretable body)
    (target : Interpretable (bindCode source body))
    (image : (environment context).Carrier) (continuation : (continuations result).Carrier) :
    interpret (bindCode source body) target image continuation =
      cpsBind (left := left) (right := right) (interpret source sourceReady) (interpret body bodyReady)
        image continuation := by
  have inner : abstractValue (context := continuationType result :: context)
      (interpret (Phrase.app (body.rename (Renaming.lift (Renaming.weaken (continuationType result))))
        (Phrase.var (Var.tail Var.head))) ⟨Interpretable.rename bodyReady _, trivial⟩)
        (continuation, image) =
      bindContinuation (grade := right) (interpret body bodyReady) (image, continuation) :=
    Hom.ext fun value =>
      congrArg (fun operator : (space (integrator (.thunk right result))).Carrier => operator continuation)
        (interpret_lift_weaken (bound := continuationType result) body bodyReady value continuation image)
  rw [cpsBind_apply, ← inner,
    ← interpret_weaken (bound := continuationType result) source sourceReady continuation image]
  rfl

@[trust_claim] theorem scoreCode_apply (weight : Phrase context (.val .nnreal))
    (weightReady : Interpretable weight) (target : Interpretable (scoreCode weight))
    (image : (environment context).Carrier) (continuation : (continuations .unit).Carrier) :
    interpret (scoreCode weight) target image continuation =
      cpsScore (interpret weight weightReady) image continuation := by
  rw [cpsScore_apply]
  show interpret (Phrase.bind (Phrase.score (weight.rename (Renaming.weaken (continuationType .unit))))
      (Phrase.force (Phrase.app (Phrase.var (Var.tail Var.head)) (Phrase.var Var.head))))
      ⟨Interpretable.rename weightReady _, trivial, trivial⟩ (continuation, image) = _
  refine (interpret_bind_apply _ _ _ _).trans (congr (congrArg SFinite.bind ?_) ?_)
  · exact congrArg (fun weight => scoreValue weight)
      (interpret_weaken (bound := continuationType .unit) weight weightReady continuation image)
  · exact Hom.ext fun _ => rfl

/-- An expectation block denotes `expectation` when `read` reads each drawn
value as `translate` does. -/
@[trust_claim] theorem blockCode_apply {ty : Ty} (law : Phrase context (.code .prob ty))
    (read : Phrase (ty :: continuationType ty :: context) (.val (integrator ty)))
    (lawReady : Interpretable law) (readReady : Interpretable read)
    (target : Interpretable (blockCode law read))
    (translate : Hom (space ty) (space (integrator ty)))
    (image : (environment context).Carrier) (continuation : (continuations ty).Carrier)
    (reads : ∀ value, interpret read readReady (value, continuation, image) = translate value) :
    interpret (blockCode law read) target image continuation =
      Hom.comp (expectation .prob translate) (interpret law lawReady) image continuation := by
  rw [Hom.comp_apply, expectation_apply]
  show interpret (Phrase.bind (Phrase.lift (law.rename (Renaming.weaken (continuationType ty))))
      (Phrase.force (Phrase.app (Phrase.var (Var.tail Var.head)) read)))
      ⟨Interpretable.rename lawReady _, trivial, readReady⟩ (continuation, image) = _
  refine (interpret_bind_apply _ _ _ _).trans (congr (congrArg SFinite.bind ?_) ?_)
  · exact congrArg (fun law => SFinite.ofProbabilityHom (space ty) law)
      (interpret_weaken (bound := continuationType ty) law lawReady continuation image)
  · exact Hom.ext fun value =>
      congrArg (fun translated : (space (integrator ty)).Carrier => continuation translated)
        (reads value)

@[trust_claim] theorem sumCasesCode_apply {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase context (.val (.sum (integrator left) (integrator right))))
    (leftBody : Phrase (integrator left :: context) (.val (integrator (.thunk grade result))))
    (rightBody : Phrase (integrator right :: context) (.val (integrator (.thunk grade result))))
    (scrutineeReady : Interpretable scrutinee) (leftReady : Interpretable leftBody)
    (rightReady : Interpretable rightBody)
    (target : Interpretable (sumCasesCode scrutinee leftBody rightBody))
    (image : (environment context).Carrier) (continuation : (continuations result).Carrier) :
    interpret (sumCasesCode scrutinee leftBody rightBody) target image continuation =
      sumCases (interpret scrutinee scrutineeReady) (interpret leftBody leftReady)
        (interpret rightBody rightReady) image continuation := by
  show sumCases (context := continuationType result :: context)
      (interpret (scrutinee.rename (Renaming.weaken (continuationType result)))
        (Interpretable.rename scrutineeReady _))
      (interpret (Phrase.app (leftBody.rename (Renaming.lift (Renaming.weaken (continuationType result))))
        (Phrase.var (Var.tail Var.head))) ⟨Interpretable.rename leftReady _, trivial⟩)
      (interpret (Phrase.app (rightBody.rename (Renaming.lift (Renaming.weaken (continuationType result))))
        (Phrase.var (Var.tail Var.head))) ⟨Interpretable.rename rightReady _, trivial⟩)
      (continuation, image) = _
  rw [sumCases_apply, sumCases_apply,
    interpret_weaken (bound := continuationType result) scrutinee scrutineeReady continuation image]
  cases interpret scrutinee scrutineeReady image with
  | inl value =>
      exact congrArg (fun operator : (space (integrator (.thunk grade result))).Carrier => operator continuation)
        (interpret_lift_weaken (bound := continuationType result) leftBody leftReady value continuation image)
  | inr value =>
      exact congrArg (fun operator : (space (integrator (.thunk grade result))).Carrier => operator continuation)
        (interpret_lift_weaken (bound := continuationType result) rightBody rightReady value continuation image)

/-! ## Rules for the remaining forms -/

/-- Code relates through any operator that agrees with a related one at every
continuation. -/
@[trust_claim] theorem Related.congr_code {grade : Grade} {ty : Ty}
    {source : Hom (environment context) (laws grade (space ty))}
    {target target' : Hom (environment (integratorContext context)) (space (integrator (.thunk grade ty)))}
    (related : Related (judgment := .code grade ty) source target)
    (same : ∀ image (continuation : (continuations ty).Carrier),
      target' image continuation = target image continuation) :
    Related (judgment := .code grade ty) source target' :=
  fun input image environment test continuation agree =>
    (congrArg (fun law => SFinite.mass (space .unit) law) (same image continuation)).trans
      (related input image environment test continuation agree)

/-- A probability law read as an s-finite law keeps its operator. -/
@[trust_claim] theorem related_lift {ty : Ty}
    {law : Hom (environment context) (laws .prob (space ty))}
    {operator : Hom (environment (integratorContext context)) (space (integrator (.thunk .prob ty)))}
    (related : Related (judgment := .code .prob ty) law operator) :
    Related (judgment := .code .sfin ty) (Hom.comp (SFinite.ofProbabilityHom _) law) operator :=
  related

/-- Case analysis on related sums takes related branches, at any judgment. -/
@[trust_claim] theorem related_sumCases {left right : Ty} {judgment : Judgment}
    {scrutinee : Hom (environment context) (space (.sum left right))}
    {scrutinee' : Hom (environment (integratorContext context)) (space (integrator (.sum left right)))}
    {leftBody : Hom (environment (left :: context)) (judgmentSpace judgment)}
    {leftBody' : Hom (environment (integratorContext (left :: context)))
      (judgmentSpace (integratorJudgment judgment))}
    {rightBody : Hom (environment (right :: context)) (judgmentSpace judgment)}
    {rightBody' : Hom (environment (integratorContext (right :: context)))
      (judgmentSpace (integratorJudgment judgment))}
    (scrutineeRelated : Related (judgment := .val (.sum left right)) scrutinee scrutinee')
    (leftRelated : Related leftBody leftBody') (rightRelated : Related rightBody rightBody') :
    Related (sumCases scrutinee leftBody rightBody)
      (sumCases (context := integratorContext context) scrutinee' leftBody' rightBody') := by
  intro input image environment
  have related := scrutineeRelated input image environment
  rw [sumCases_apply, sumCases_apply]
  revert related
  generalize scrutinee input = value
  generalize scrutinee' image = translated
  intro related
  cases related with
  | inl related => exact leftRelated (_, input) (_, image) ⟨related, environment⟩
  | inr related => exact rightRelated (_, input) (_, image) ⟨related, environment⟩

@[trust_claim] theorem choose_apply {result : Ty}
    (condition : Hom (environment context) (space .bool))
    (thenBranch elseBranch : Hom (environment context) (space result))
    (input : (environment context).Carrier) :
    choose condition thenBranch elseBranch input =
      cond (condition input) (thenBranch input) (elseBranch input) :=
  rfl

@[trust_claim] theorem related_ite {result : Ty}
    {condition : Hom (environment context) (space .bool)}
    {condition' : Hom (environment (integratorContext context)) (space .bool)}
    {thenBranch elseBranch : Hom (environment context) (space result)}
    {thenBranch' elseBranch' : Hom (environment (integratorContext context)) (space (integrator result))}
    (conditionRelated : Related (judgment := .val .bool) condition condition')
    (thenRelated : Related (judgment := .val result) thenBranch thenBranch')
    (elseRelated : Related (judgment := .val result) elseBranch elseBranch') :
    Related (judgment := .val result) (choose condition thenBranch elseBranch)
      (choose (context := integratorContext context) condition' thenBranch' elseBranch') := by
  intro input image environment
  have equal : condition input = condition' image := conditionRelated input image environment
  show IRel result (choose condition thenBranch elseBranch input)
    (choose (context := integratorContext context) condition' thenBranch' elseBranch' image)
  rw [choose_apply, choose_apply, equal]
  cases condition' image
  · exact elseRelated input image environment
  · exact thenRelated input image environment

@[trust_claim] theorem related_atomEq {left right : Hom (environment context) (space .atom)}
    {left' right' : Hom (environment (integratorContext context)) (space .atom)}
    (leftRelated : Related (judgment := .val .atom) left left')
    (rightRelated : Related (judgment := .val .atom) right right') :
    Related (judgment := .val .bool) (Hom.comp atomEq (Space.pair left right))
      (Hom.comp atomEq (Space.pair left' right')) :=
  fun input image environment =>
    congr (congrArg (fun first second => atomEq (first, second)) (leftRelated input image environment))
      (rightRelated input image environment)

@[trust_claim] theorem related_indexEq {shape : Shape}
    {left right : Hom (environment context) (space (.index shape))}
    {left' right' : Hom (environment (integratorContext context)) (space (.index shape))}
    (leftRelated : Related (judgment := .val (.index shape)) left left')
    (rightRelated : Related (judgment := .val (.index shape)) right right') :
    Related (judgment := .val .bool) (Hom.comp (indexEq shape) (Space.pair left right))
      (Hom.comp (indexEq shape) (Space.pair left' right')) :=
  fun input image environment =>
    congr (congrArg (fun first second => indexEq shape (first, second))
      (leftRelated input image environment)) (rightRelated input image environment)

/-- Checked index arithmetic relates equal results. -/
@[trust_claim] theorem IRel.checked {extent : Nat} {value translated : (space (Checked extent)).Carrier}
    (equal : value = translated) : IRel (Checked extent) value translated := by
  subst equal
  match value with
  | Sum.inl (Sum.inl _) => exact Sum.LiftRel.inl (Sum.LiftRel.inl rfl)
  | Sum.inl (Sum.inr _) => exact Sum.LiftRel.inl (Sum.LiftRel.inr rfl)
  | Sum.inr _ => exact Sum.LiftRel.inr rfl

@[trust_claim] theorem related_indexArith {n m : Nat} (op : IndexArith)
    {left : Hom (environment context) (space (.index [n]))}
    {right : Hom (environment context) (space (.index [m]))}
    {left' : Hom (environment (integratorContext context)) (space (.index [n]))}
    {right' : Hom (environment (integratorContext context)) (space (.index [m]))}
    (leftRelated : Related (judgment := .val (.index [n])) left left')
    (rightRelated : Related (judgment := .val (.index [m])) right right') :
    Related (judgment := .val (Checked n)) (Hom.comp (indexArith op) (Space.pair left right))
      (Hom.comp (indexArith op) (Space.pair left' right')) :=
  fun input image environment =>
    IRel.checked (congr (congrArg (fun first second => indexArith op (first, second))
      (leftRelated input image environment)) (rightRelated input image environment))

@[trust_claim] theorem related_nullary {result : Ty} (op : NullaryOp result)
    (target : Interpretable (nullaryCode (context := integratorContext context) op)) :
    Related (judgment := .val result) (Hom.constant (environment context) (space result) (nullaryValue op))
      (interpret (nullaryCode op) target) := by
  cases op
  exact fun _ _ _ => rfl

@[trust_claim] theorem related_unary {operand result : Ty} (op : UnaryOp operand result)
    {child : Hom (environment context) (space operand)}
    {child' : Phrase (integratorContext context) (.val (integrator operand))}
    {ready : Interpretable child'} (target : Interpretable (unaryCode op child'))
    (related : Related (judgment := .val operand) child (interpret child' ready)) :
    Related (judgment := .val result) (Hom.comp (unaryValue op) child)
      (interpret (unaryCode op child') target) := by
  have step : ∀ value value' : (space operand).Carrier, value = value' →
      unaryValue op value = unaryValue op value' :=
    fun _ _ equal => congrArg (fun value => unaryValue op value) equal
  cases op
  case toPositive =>
    intro input image environment
    show IRel (ty% Unit ⊕ ℝ>0) ((unaryValue UnaryOp.toPositive).toFun (child.toFun input))
      ((unaryValue UnaryOp.toPositive).toFun ((interpret child' ready).toFun image))
    have equal : (unaryValue UnaryOp.toPositive).toFun (child.toFun input) =
        (unaryValue UnaryOp.toPositive).toFun ((interpret child' ready).toFun image) :=
      step _ _ (related input image environment)
    rw [← equal]
    cases (unaryValue UnaryOp.toPositive).toFun (child.toFun input) with
    | inl _ => exact .inl rfl
    | inr _ => exact .inr rfl
  all_goals exact fun input image environment => step _ _ (related input image environment)

@[trust_claim] theorem related_binary {left right result : Ty} (op : BinaryOp left right result)
    {first : Hom (environment context) (space left)} {second : Hom (environment context) (space right)}
    {first' : Phrase (integratorContext context) (.val (integrator left))}
    {second' : Phrase (integratorContext context) (.val (integrator right))}
    {firstReady : Interpretable first'} {secondReady : Interpretable second'}
    (target : Interpretable (binaryCode op first' second'))
    (firstRelated : Related (judgment := .val left) first (interpret first' firstReady))
    (secondRelated : Related (judgment := .val right) second (interpret second' secondReady)) :
    Related (judgment := .val result) (Hom.comp (binaryValue op) (Space.pair first second))
      (interpret (binaryCode op first' second') target) := by
  have step : ∀ (value value' : (space left).Carrier) (other other' : (space right).Carrier),
      value = value' → other = other' → binaryValue op (value, other) = binaryValue op (value', other') :=
    fun _ _ _ _ equal equal' => by
      subst equal
      subst equal'
      rfl
  cases op <;> exact fun input image environment =>
    step _ _ _ _ (firstRelated input image environment) (secondRelated input image environment)

/-! ## The categorical code beneath its weights -/

section Tail

open Distributions.Categorical

variable {bound : Ty} {grade : Grade} {result : Ty}
  {body : Phrase (bound :: context) (.code grade result)}

theorem tail_interpretable (tail : Tail body) : Interpretable body := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  exact ⟨trivial, decoder_interpretable⟩

theorem tailCode_interpretable (tail : Tail body) : Interpretable (tailCode tail) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  exact blockCode_interpretable (law := @beneath count nonzero _)
    ⟨trivial, decoder_interpretable⟩ trivial

theorem interpret_of_eq {judgment : Judgment} {left right : Phrase context judgment}
    (same : left = right) (leftReady : Interpretable left) (rightReady : Interpretable right) :
    interpret left leftReady = interpret right rightReady := by
  subst same
  rfl

/-- The code beneath its weights draws the categorical law of the weights at
the head of the environment. -/
theorem beneath_law {count : Nat} [NeZero count]
    (ready : Interpretable (beneath (count := count) (context := context)))
    (weights : (space (.tensor [count] .nnreal)).Carrier) (rest : (environment context).Carrier) :
    interpret beneath ready (weights, rest) = categoricalValue count weights := by
  have whole : Interpretable
      (code count (.var .head : Val (.tensor [count] .nnreal :: context) _)) :=
    code_interpretable trivial
  have lifted := interpret_lift_weaken (bound := .tensor [count] .nnreal) beneath ready weights
    weights rest
  rw [interpret_of_eq (beneath_rename (Renaming.weaken _)) _ whole.2] at lifted
  have opened := interpret_ret_bind (.var .head) (beneath (count := count)) whole (weights, rest)
  exact lifted.symm.trans (opened.symm.trans (code_law (.var .head) whole (weights, rest)))

end Tail

/-! ## The fundamental theorem -/

/-- An accepted phrase has a meaning: the translation accepts no node whose
meaning has a further condition. -/
@[trust_claim] theorem Integrable.interpretable : {context : Ctx} → {judgment : Judgment} →
    {phrase : Phrase context judgment} → Integrable phrase → Interpretable phrase
  | _, _, .var _, _ => trivial
  | _, _, .unit, _ => trivial
  | _, _, .bool _, _ => trivial
  | _, _, .atom _, _ => trivial
  | _, _, .atomEq left right, integrable =>
      ⟨Integrable.interpretable (phrase := left) integrable.1,
        Integrable.interpretable (phrase := right) integrable.2⟩
  | _, _, .indexEq left right, integrable =>
      ⟨Integrable.interpretable (phrase := left) integrable.1,
        Integrable.interpretable (phrase := right) integrable.2⟩
  | _, _, .indexArith _ left right, integrable =>
      ⟨Integrable.interpretable (phrase := left) integrable.1,
        Integrable.interpretable (phrase := right) integrable.2⟩
  | _, _, .nat _, _ => trivial
  | _, _, .real _, _ => trivial
  | _, _, .nnrat _, _ => trivial
  | _, _, .positive _, _ => trivial
  | _, _, .interval _, _ => trivial
  | _, _, .literal (.index _) _, _ => trivial
  | _, _, .literal (.tensor _ _) _, integrable => False.elim integrable
  | _, _, .pair left right, integrable =>
      ⟨Integrable.interpretable (phrase := left) integrable.1,
        Integrable.interpretable (phrase := right) integrable.2⟩
  | _, _, .projectFirst child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .projectSecond child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .inl child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .inr child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .valueSumCases scrutinee left right, integrable =>
      ⟨Integrable.interpretable (phrase := scrutinee) integrable.1,
        Integrable.interpretable (phrase := left) integrable.2.1,
        Integrable.interpretable (phrase := right) integrable.2.2⟩
  | _, _, .lam body, integrable => Integrable.interpretable (phrase := body) integrable
  | _, _, .app function argument, integrable =>
      ⟨Integrable.interpretable (phrase := function) integrable.1,
        Integrable.interpretable (phrase := argument) integrable.2⟩
  | _, _, .ite condition left right, integrable =>
      ⟨Integrable.interpretable (phrase := condition) integrable.1,
        Integrable.interpretable (phrase := left) integrable.2.1,
        Integrable.interpretable (phrase := right) integrable.2.2⟩
  | _, _, .nullary _, _ => trivial
  | _, _, .unary _ child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .binary _ left right, integrable =>
      ⟨Integrable.interpretable (phrase := left) integrable.1,
        Integrable.interpretable (phrase := right) integrable.2⟩
  | _, _, .reduce _ _ _, integrable => False.elim integrable
  | _, _, .tabulate _, integrable => False.elim integrable
  | _, _, .tensorIndex _ _, integrable => False.elim integrable
  | _, _, .listNil, integrable => False.elim integrable
  | _, _, .listCons _ _, integrable => False.elim integrable
  | _, _, .listView _, integrable => False.elim integrable
  | _, _, .listFold _ _ _, integrable => False.elim integrable
  | _, _, .argsNil, _ => trivial
  | _, _, .argsCons first rest, integrable =>
      ⟨Integrable.interpretable (phrase := first) integrable.1,
        Integrable.interpretable (phrase := rest) integrable.2⟩
  | _, _, .ret value, integrable => Integrable.interpretable (phrase := value) integrable
  | _, _, .realFn _ argument, integrable => Integrable.interpretable (phrase := argument) integrable
  | _, _, .prim .uniform arguments, integrable =>
      Integrable.interpretable (phrase := arguments) integrable
  | _, _, .prim (.categorical _ _ _) arguments, integrable =>
      Integrable.interpretable (phrase := arguments) integrable
  | _, _, .lift body, integrable => Integrable.interpretable (phrase := body) integrable
  | _, _, .bind source body, integrable =>
      ⟨Integrable.interpretable (phrase := source) integrable.1,
        match found : Distributions.Categorical.tail? body with
        | some tail => tail_interpretable tail
        | none => Integrable.interpretable (phrase := body)
            ((congrArg Denotation.Dom (bodyCode_of_miss found _)).mp integrable.2)⟩
  | _, _, .score weight, integrable => Integrable.interpretable (phrase := weight) integrable
  | _, _, .normalize _, integrable => False.elim integrable
  | _, _, .sumCases scrutinee left right, integrable =>
      ⟨Integrable.interpretable (phrase := scrutinee) integrable.1,
        Integrable.interpretable (phrase := left) integrable.2.1,
        Integrable.interpretable (phrase := right) integrable.2.2⟩
  | _, _, .superpose _ _, integrable => False.elim integrable
  | _, _, .mem _ _, integrable => False.elim integrable
  | _, _, .vmap _ _, integrable => False.elim integrable
  | _, _, .thunk body, integrable => Integrable.interpretable (phrase := body) integrable
  | _, _, .force child, integrable => Integrable.interpretable (phrase := child) integrable
  | _, _, .recur _, integrable => False.elim integrable
termination_by structural _ _ phrase => phrase

/-- The code of an accepted phrase has a meaning. -/
@[trust_claim] theorem Integrable.target : {context : Ctx} → {judgment : Judgment} →
    {phrase : Phrase context judgment} → (integrable : Integrable phrase) →
      Interpretable (integrate phrase integrable)
  | _, _, .var _, _ => trivial
  | _, _, .unit, _ => trivial
  | _, _, .bool _, _ => trivial
  | _, _, .atom _, _ => trivial
  | _, _, .atomEq left right, integrable =>
      ⟨Integrable.target (phrase := left) integrable.1, Integrable.target (phrase := right) integrable.2⟩
  | _, _, .indexEq left right, integrable =>
      ⟨Integrable.target (phrase := left) integrable.1, Integrable.target (phrase := right) integrable.2⟩
  | _, _, .indexArith _ left right, integrable =>
      ⟨Integrable.target (phrase := left) integrable.1, Integrable.target (phrase := right) integrable.2⟩
  | _, _, .nat _, _ => trivial
  | _, _, .real _, _ => trivial
  | _, _, .nnrat _, _ => trivial
  | _, _, .positive _, _ => trivial
  | _, _, .interval _, _ => trivial
  | _, _, .literal (.index _) _, _ => trivial
  | _, _, .literal (.tensor _ _) _, integrable => False.elim integrable
  | _, _, .pair left right, integrable =>
      ⟨Integrable.target (phrase := left) integrable.1, Integrable.target (phrase := right) integrable.2⟩
  | _, _, .projectFirst child, integrable => Integrable.target (phrase := child) integrable
  | _, _, .projectSecond child, integrable => Integrable.target (phrase := child) integrable
  | _, _, .inl child, integrable => Integrable.target (phrase := child) integrable
  | _, _, .inr child, integrable => Integrable.target (phrase := child) integrable
  | _, _, .valueSumCases scrutinee left right, integrable =>
      ⟨Integrable.target (phrase := scrutinee) integrable.1,
        Integrable.target (phrase := left) integrable.2.1,
        Integrable.target (phrase := right) integrable.2.2⟩
  | _, _, .lam body, integrable => Integrable.target (phrase := body) integrable
  | _, _, .app function argument, integrable =>
      ⟨Integrable.target (phrase := function) integrable.1,
        Integrable.target (phrase := argument) integrable.2⟩
  | _, _, .ite condition left right, integrable =>
      ⟨Integrable.target (phrase := condition) integrable.1,
        Integrable.target (phrase := left) integrable.2.1,
        Integrable.target (phrase := right) integrable.2.2⟩
  | _, _, .nullary op, _ => nullaryCode_interpretable op
  | _, _, .unary op child, integrable =>
      unaryCode_interpretable op (Integrable.target (phrase := child) integrable)
  | _, _, .binary op left right, integrable =>
      binaryCode_interpretable op (Integrable.target (phrase := left) integrable.1)
        (Integrable.target (phrase := right) integrable.2)
  | _, _, .reduce _ _ _, integrable => False.elim integrable
  | _, _, .tabulate _, integrable => False.elim integrable
  | _, _, .tensorIndex _ _, integrable => False.elim integrable
  | _, _, .listNil, integrable => False.elim integrable
  | _, _, .listCons _ _, integrable => False.elim integrable
  | _, _, .listView _, integrable => False.elim integrable
  | _, _, .listFold _ _ _, integrable => False.elim integrable
  | _, _, .argsNil, _ => trivial
  | _, _, .argsCons first rest, integrable =>
      ⟨Integrable.target (phrase := first) integrable.1, Integrable.target (phrase := rest) integrable.2⟩
  | _, _, .ret value, integrable =>
      retCode_interpretable (Integrable.target (phrase := value) integrable)
  | _, _, .realFn _ argument, integrable =>
      blockCode_interpretable (Integrable.target (phrase := argument) integrable) trivial
  | _, _, .prim .uniform arguments, integrable =>
      blockCode_interpretable (Integrable.target (phrase := arguments) integrable) trivial
  | _, _, .prim (.categorical _ _ _) arguments, integrable =>
      blockCode_interpretable (Integrable.target (phrase := arguments) integrable) trivial
  | _, _, .lift body, integrable => Integrable.target (phrase := body) integrable
  | _, _, .bind source body, integrable =>
      bindCode_interpretable (Integrable.target (phrase := source) integrable.1)
        (match found : Distributions.Categorical.tail? body with
        | some tail => get_of_eq (bodyCode_of_tail found _) (motive := Interpretable) integrable.2
            fun _ => tailCode_interpretable tail
        | none => get_of_eq (bodyCode_of_miss found _) (motive := Interpretable) integrable.2
            fun defined => Integrable.target (phrase := body) defined)
  | _, _, .score weight, integrable =>
      scoreCode_interpretable (Integrable.target (phrase := weight) integrable)
  | _, _, .normalize _, integrable => False.elim integrable
  | _, _, .sumCases scrutinee left right, integrable =>
      sumCasesCode_interpretable (Integrable.target (phrase := scrutinee) integrable.1)
        (Integrable.target (phrase := left) integrable.2.1)
        (Integrable.target (phrase := right) integrable.2.2)
  | _, _, .superpose _ _, integrable => False.elim integrable
  | _, _, .mem _ _, integrable => False.elim integrable
  | _, _, .vmap _ _, integrable => False.elim integrable
  | _, _, .thunk body, integrable => Integrable.target (phrase := body) integrable
  | _, _, .force child, integrable => Integrable.target (phrase := child) integrable
  | _, _, .recur _, integrable => False.elim integrable
termination_by structural _ _ phrase => phrase

/-- The fundamental theorem's statement at one accepted phrase. -/
abbrev Translated {judgment : Judgment} (phrase : Phrase context judgment)
    (integrable : Integrable phrase) : Prop :=
  Related (interpret phrase integrable.interpretable)
    (interpret (integrate phrase integrable) integrable.target)

/-! ### One case per construct, each from its children's cases -/

@[trust_claim] theorem translated_atomEq (left right : Phrase context (.val .atom))
    (integrable : Integrable (Phrase.atomEq left right)) (leftCase : Translated left integrable.1)
    (rightCase : Translated right integrable.2) : Translated (Phrase.atomEq left right) integrable :=
  related_atomEq leftCase rightCase

@[trust_claim] theorem translated_indexEq {shape : Shape} (left right : Phrase context (.val (.index shape)))
    (integrable : Integrable (Phrase.indexEq left right)) (leftCase : Translated left integrable.1)
    (rightCase : Translated right integrable.2) : Translated (Phrase.indexEq left right) integrable :=
  related_indexEq leftCase rightCase

@[trust_claim] theorem translated_indexArith {n m : Nat} (op : IndexArith)
    (left : Phrase context (.val (.index [n]))) (right : Phrase context (.val (.index [m])))
    (integrable : Integrable (Phrase.indexArith op left right)) (leftCase : Translated left integrable.1)
    (rightCase : Translated right integrable.2) :
    Translated (Phrase.indexArith op left right) integrable :=
  related_indexArith op leftCase rightCase

@[trust_claim] theorem translated_valueSumCases {left right result : Ty}
    (scrutinee : Phrase context (.val (.sum left right))) (leftBody : Phrase (left :: context) (.val result))
    (rightBody : Phrase (right :: context) (.val result))
    (integrable : Integrable (Phrase.valueSumCases scrutinee leftBody rightBody))
    (scrutineeCase : Translated scrutinee integrable.1) (leftCase : Translated leftBody integrable.2.1)
    (rightCase : Translated rightBody integrable.2.2) :
    Translated (Phrase.valueSumCases scrutinee leftBody rightBody) integrable :=
  related_sumCases scrutineeCase leftCase rightCase

@[trust_claim] theorem translated_ite {result : Ty} (condition : Phrase context (.val .bool))
    (left right : Phrase context (.val result)) (integrable : Integrable (Phrase.ite condition left right))
    (conditionCase : Translated condition integrable.1) (leftCase : Translated left integrable.2.1)
    (rightCase : Translated right integrable.2.2) : Translated (Phrase.ite condition left right) integrable :=
  related_ite conditionCase leftCase rightCase

@[trust_claim] theorem translated_unary {operand result : Ty} (op : UnaryOp operand result)
    (child : Phrase context (.val operand)) (integrable : Integrable (Phrase.unary op child))
    (childCase : Translated child integrable) : Translated (Phrase.unary op child) integrable :=
  related_unary op _ childCase

@[trust_claim] theorem translated_binary {left right result : Ty} (op : BinaryOp left right result)
    (first : Phrase context (.val left)) (second : Phrase context (.val right))
    (integrable : Integrable (Phrase.binary op first second)) (firstCase : Translated first integrable.1)
    (secondCase : Translated second integrable.2) : Translated (Phrase.binary op first second) integrable :=
  related_binary op _ firstCase secondCase

@[trust_claim] theorem translated_ret {result : Ty} (value : Phrase context (.val result))
    (integrable : Integrable (Phrase.ret value)) (valueCase : Translated value integrable) :
    Translated (Phrase.ret value) integrable :=
  Related.congr_code (related_ret valueCase) fun image continuation =>
    retCode_apply _ (Integrable.target (phrase := value) integrable) _ image continuation

/-- A law read identically on both sides relates to its expectation block. -/
@[trust_claim] theorem related_block {ty : Ty} {law : Hom (environment context) (laws .prob (space ty))}
    (law' : Phrase (integratorContext context) (.code .prob ty))
    (read : Phrase (ty :: continuationType ty :: integratorContext context) (.val (integrator ty)))
    (lawReady : Interpretable law') (readReady : Interpretable read)
    (target : Interpretable (blockCode law' read)) (translate : Hom (space ty) (space (integrator ty)))
    (translated : ∀ value, IRel ty value (translate value))
    (reads : ∀ value continuation image,
      interpret read readReady (value, continuation, image) = translate value)
    (same : ∀ input image, IEnvRel context input image → law input = interpret law' lawReady image) :
    Related (judgment := .code .prob ty) law (interpret (blockCode law' read) target) :=
  Related.congr_code (related_expectation same translated) fun image continuation =>
    blockCode_apply law' read lawReady readReady target translate image continuation
      fun value => reads value continuation image

@[trust_claim] theorem translated_realFn (function : RealFunction) (argument : Phrase context (.val .real))
    (integrable : Integrable (Phrase.realFn function argument))
    (argumentCase : Translated argument integrable) :
    Translated (Phrase.realFn function argument) integrable :=
  related_block (Phrase.realFn function (integrate argument integrable)) (Phrase.var Var.head)
    (Integrable.target (phrase := argument) integrable) trivial integrable.target
    (Hom.identity (space .real)) (fun _ => rfl) (fun _ _ _ => rfl) fun input image environment => by
      show Laws.unit .prob (space .real)
          (realFunctionValue function (interpret argument integrable.interpretable input)) =
        Laws.unit .prob (space .real) (realFunctionValue function
          (interpret (integrate argument integrable) (Integrable.target (phrase := argument) integrable)
            image))
      rw [show interpret argument integrable.interpretable input =
          interpret (integrate argument integrable) (Integrable.target (phrase := argument) integrable)
            image from argumentCase input image environment]

@[trust_claim] theorem translated_uniform (arguments : Phrase context (.args []))
    (integrable : Integrable (Phrase.prim .uniform arguments)) :
    Translated (Phrase.prim .uniform arguments) integrable :=
  related_block (Phrase.prim .uniform (integrate arguments integrable)) (Phrase.var Var.head)
    (Integrable.target (phrase := arguments) integrable) trivial integrable.target
    (Hom.identity (space .unitInterval)) (fun _ => rfl) (fun _ _ _ => rfl) fun input image _ => by
      show primitiveValue .uniform (interpret arguments integrable.interpretable input) =
        primitiveValue .uniform
          (interpret (integrate arguments integrable) (Integrable.target (phrase := arguments) integrable)
            image)
      rfl

@[trust_claim] theorem translated_categorical (count : Nat) (nonzero : NeZero count) (positive : Bool)
    (arguments : Phrase context (.args [.tensor [count] .nnreal]))
    (integrable : Integrable (Phrase.prim (.categorical count nonzero positive) arguments))
    (argumentsCase : Translated arguments integrable) :
    Translated (Phrase.prim (.categorical count nonzero positive) arguments) integrable :=
  related_block (Phrase.prim (.categorical count nonzero positive) (integrate arguments integrable))
    (Phrase.var Var.head) (Integrable.target (phrase := arguments) integrable) trivial integrable.target
    (Hom.identity (space (.index [count]))) (fun _ => rfl) (fun _ _ _ => rfl)
    fun input image environment => by
      show primitiveValue (.categorical count nonzero positive) (interpret arguments integrable.interpretable input) =
        primitiveValue (.categorical count nonzero positive)
          (interpret (integrate arguments integrable) (Integrable.target (phrase := arguments) integrable)
            image)
      rw [show interpret arguments integrable.interpretable input =
          interpret (integrate arguments integrable) (Integrable.target (phrase := arguments) integrable)
            image from Prod.ext (Hom.ext (argumentsCase input image environment).1) rfl]

open Distributions.Categorical in
theorem tail_related {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)} (tail : Tail body)
    (ready : Interpretable body)
    (target : Interpretable (tailCode tail)) :
    Related (interpret body ready) (interpret (tailCode tail) target) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  exact related_block (context := .tensor [count] .nnreal :: context) beneath (Phrase.var Var.head)
    ⟨trivial, decoder_interpretable⟩ trivial target (Hom.identity (space (.index [count])))
    (fun _ => rfl) (fun _ _ _ => rfl) fun input image environment =>
      (beneath_law _ input.1 input.2).trans ((congrArg (categoricalValue count)
        (Hom.ext environment.1)).trans (beneath_law _ image.1 image.2).symm)

@[trust_claim] theorem translated_bind {first result : Ty} {left right : Grade}
    (source : Phrase context (.code left first)) (body : Phrase (first :: context) (.code right result))
    (integrable : Integrable (Phrase.bind source body)) (sourceCase : Translated source integrable.1)
    (bodyReady : Interpretable body)
    (bodyCase : ∃ target, Related (interpret body bodyReady)
      (interpret ((bodyCode body fun _ => integratorCode body).get integrable.2) target)) :
    Translated (Phrase.bind source body) integrable :=
  let ⟨bodyTarget, related⟩ := bodyCase
  Related.congr_code (related_bind sourceCase related) fun image continuation =>
    bindCode_apply _ _ (Integrable.target (phrase := source) integrable.1) bodyTarget _ image
      continuation

@[trust_claim] theorem translated_score (weight : Phrase context (.val .nnreal))
    (integrable : Integrable (Phrase.score weight)) (weightCase : Translated weight integrable) :
    Translated (Phrase.score weight) integrable :=
  Related.congr_code (related_score weightCase) fun image continuation =>
    scoreCode_apply _ (Integrable.target (phrase := weight) integrable) _ image continuation

@[trust_claim] theorem translated_sumCases {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase context (.val (.sum left right)))
    (leftBody : Phrase (left :: context) (.code grade result))
    (rightBody : Phrase (right :: context) (.code grade result))
    (integrable : Integrable (Phrase.sumCases scrutinee leftBody rightBody))
    (scrutineeCase : Translated scrutinee integrable.1) (leftCase : Translated leftBody integrable.2.1)
    (rightCase : Translated rightBody integrable.2.2) :
    Translated (Phrase.sumCases scrutinee leftBody rightBody) integrable :=
  Related.congr_code (related_sumCases scrutineeCase leftCase rightCase) fun image continuation =>
    sumCasesCode_apply _ _ _ (Integrable.target (phrase := scrutinee) integrable.1)
      (Integrable.target (phrase := leftBody) integrable.2.1)
      (Integrable.target (phrase := rightBody) integrable.2.2) _ image continuation

/-- The integrator's fundamental theorem: an accepted phrase and its code
send related environments to related meanings. At code this says the code
integrates every continuation that reads related values as a test. -/
@[trust_claim] theorem integrate_related : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → (integrable : Integrable phrase) → Translated phrase integrable
  | _, _, .var boundVar, _ => related_var boundVar
  | _, _, .unit, _ => fun _ _ _ => rfl
  | _, _, .bool _, _ => fun _ _ _ => rfl
  | _, _, .atom _, _ => fun _ _ _ => rfl
  | _, _, .atomEq left right, integrable => translated_atomEq left right integrable
      (integrate_related left integrable.1) (integrate_related right integrable.2)
  | _, _, .indexEq left right, integrable => translated_indexEq left right integrable
      (integrate_related left integrable.1) (integrate_related right integrable.2)
  | _, _, .indexArith op left right, integrable => translated_indexArith op left right integrable
      (integrate_related left integrable.1) (integrate_related right integrable.2)
  | _, _, .nat _, _ => fun _ _ _ => rfl
  | _, _, .real _, _ => fun _ _ _ => rfl
  | _, _, .nnrat _, _ => fun _ _ _ => rfl
  | _, _, .positive _, _ => fun _ _ _ => rfl
  | _, _, .interval _, _ => fun _ _ _ => rfl
  | _, _, .literal (.index _) _, _ => fun _ _ _ => rfl
  | _, _, .literal (.tensor _ _) _, integrable => False.elim integrable
  | _, _, .pair left right, integrable =>
      related_pair (integrate_related left integrable.1) (integrate_related right integrable.2)
  | _, _, .projectFirst child, integrable => fun input image environment =>
      (integrate_related child integrable input image environment).1
  | _, _, .projectSecond child, integrable => fun input image environment =>
      (integrate_related child integrable input image environment).2
  | _, _, .inl child, integrable => fun input image environment =>
      Sum.LiftRel.inl (integrate_related child integrable input image environment)
  | _, _, .inr child, integrable => fun input image environment =>
      Sum.LiftRel.inr (integrate_related child integrable input image environment)
  | _, _, .valueSumCases scrutinee left right, integrable =>
      translated_valueSumCases scrutinee left right integrable (integrate_related scrutinee integrable.1)
        (integrate_related left integrable.2.1) (integrate_related right integrable.2.2)
  | _, _, .lam body, integrable => related_lam (integrate_related body integrable)
  | _, _, .app function argument, integrable =>
      related_app (integrate_related function integrable.1) (integrate_related argument integrable.2)
  | _, _, .ite condition left right, integrable =>
      translated_ite condition left right integrable (integrate_related condition integrable.1)
        (integrate_related left integrable.2.1) (integrate_related right integrable.2.2)
  | _, _, .nullary op, _ => related_nullary op _
  | _, _, .unary op child, integrable =>
      translated_unary op child integrable (integrate_related child integrable)
  | _, _, .binary op left right, integrable => translated_binary op left right integrable
      (integrate_related left integrable.1) (integrate_related right integrable.2)
  | _, _, .reduce _ _ _, integrable => False.elim integrable
  | _, _, .tabulate _, integrable => False.elim integrable
  | _, _, .tensorIndex _ _, integrable => False.elim integrable
  | _, _, .listNil, integrable => False.elim integrable
  | _, _, .listCons _ _, integrable => False.elim integrable
  | _, _, .listView _, integrable => False.elim integrable
  | _, _, .listFold _ _ _, integrable => False.elim integrable
  | _, _, .argsNil, _ => fun _ _ _ => trivial
  | _, _, .argsCons first rest, integrable => fun input image environment =>
      ⟨integrate_related first integrable.1 input image environment,
        integrate_related rest integrable.2 input image environment⟩
  | _, _, .ret value, integrable => translated_ret value integrable (integrate_related value integrable)
  | _, _, .realFn function argument, integrable =>
      translated_realFn function argument integrable (integrate_related argument integrable)
  | _, _, .prim .uniform arguments, integrable => translated_uniform arguments integrable
  | _, _, .prim (.categorical count nonzero positive) arguments, integrable =>
      translated_categorical count nonzero positive arguments integrable (integrate_related arguments integrable)
  | _, _, .lift body, integrable => related_lift (integrate_related body integrable)
  | _, _, .bind source body, integrable =>
      match found : Distributions.Categorical.tail? body with
      | some tail => translated_bind source body integrable (integrate_related source integrable.1)
          (tail_interpretable tail) (get_of_eq (bodyCode_of_tail found _)
            (motive := fun code => ∃ target,
              Related (interpret body (tail_interpretable tail)) (interpret code target))
            integrable.2 fun _ => ⟨tailCode_interpretable tail, tail_related tail _ _⟩)
      | none =>
          have bodyReady : Interpretable body := Integrable.interpretable (phrase := body)
            ((congrArg Denotation.Dom (bodyCode_of_miss found _)).mp integrable.2)
          translated_bind source body integrable (integrate_related source integrable.1) bodyReady
            (get_of_eq (bodyCode_of_miss found _)
              (motive := fun code => ∃ target,
                Related (interpret body bodyReady) (interpret code target))
              integrable.2 fun defined =>
                ⟨Integrable.target (phrase := body) defined, integrate_related body defined⟩)
  | _, _, .score weight, integrable =>
      translated_score weight integrable (integrate_related weight integrable)
  | _, _, .normalize _, integrable => False.elim integrable
  | _, _, .sumCases scrutinee left right, integrable =>
      translated_sumCases scrutinee left right integrable (integrate_related scrutinee integrable.1)
        (integrate_related left integrable.2.1) (integrate_related right integrable.2.2)
  | _, _, .superpose _ _, integrable => False.elim integrable
  | _, _, .mem _ _, integrable => False.elim integrable
  | _, _, .vmap _ _, integrable => False.elim integrable
  | _, _, .thunk body, integrable => integrate_related body integrable
  | _, _, .force child, integrable => integrate_related child integrable
  | _, _, .recur _, integrable => False.elim integrable
termination_by structural _ _ phrase => phrase

/-- The closed reading: a closed program's code takes each continuation that
reads related values as a test to the test's integral against the program's
law. At a ground result type the relation is equality. -/
@[trust_claim] theorem integrate_closed {grade : Grade} {ty : Ty} (phrase : Phrase [] (.code grade ty))
    (integrable : Integrable phrase) (test : Hom (space ty) SFinite.weightSpace)
    (continuation : (continuations ty).Carrier)
    (agree : ∀ value translated, IRel ty value translated →
      SFinite.mass (space .unit) (continuation translated) = test value) :
    SFinite.mass (space .unit)
        (Hom.toFun (interpret (integrate phrase integrable) integrable.target ()) continuation) =
      Measure.lintegral (Laws.embed grade (space ty) (interpret phrase integrable.interpretable ())).val
        test :=
  integrate_related phrase integrable () () trivial test continuation agree

end RePPL.Ch.HigherOrder.Integration
