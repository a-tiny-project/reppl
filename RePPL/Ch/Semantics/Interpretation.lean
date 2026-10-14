import RePPL.Ch.Semantics.Recur
import RePPL.Ch.Semantics.Lanes
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-- The result of the continuous semantic graph at each judgment. Code relates
a meaning to its source. Values and argument tuples carry no kernel. -/
def Derivation.Motive (context : Ctx) : Judgment → Type
  | .code grade ty => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Meaning environment result grade → Prop
  | .val _ => PUnit
  | .args _ => PUnit

/-- The inner graph reads closed children of a positive recursive body at
both grades. -/
abbrev Derivation.Inner : Type := RecurInner

/-- The continuous semantic graph over every judgment, parameterized by the
reading of a loop's attempt. It follows the actual typed source constructors
and refuses `force`. At `recur` it accepts the guarded loop pattern, whose
attempt `inner` reads, and every other body the recognizer selects, at either
grade. At `superpose` it sums the body's kernel over the enumeration of the
index. At `mem` it takes the countable product of the body over the keys, at
every countable key and first-order result. -/
def Derivation.graphStep (inner : Derivation.Inner) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Derivation.Motive context judgment
  | _, _, .ret value => fun environment result meaning =>
      ∃ (pure : Pure value) (measurable : ValueMeasurable environment result value pure),
        meaning.kernel = (Meaning.ret value measurable).kernel
  | _, _, .realFn function argument => fun environment _ meaning =>
      ∃ (pure : Pure argument) (measurable : ValueMeasurable environment .real argument pure),
        meaning.kernel = (Meaning.realFn function argument measurable).kernel
  | _, _, .prim .uniform .argsNil => fun environment _ meaning =>
      meaning.kernel = (Meaning.uniform environment).kernel
  | _, _, .prim (.categorical count nonzero _) (.argsCons weights .argsNil) =>
      fun environment _ meaning =>
      ∃ (pure : Pure weights)
        (measurable : ValueMeasurable environment (.tensor [count] .nnreal) weights pure),
        meaning.kernel = (@Meaning.categorical count nonzero _ environment weights _ measurable).kernel
  | _, _, .lift source => fun environment result meaning =>
      ∃ sourceMeaning : Meaning environment result .prob,
        graphStep inner source environment result sourceMeaning ∧ meaning.kernel = sourceMeaning.kernel
  | _, _, .bind (first := first) (left := left) (right := right) source continuation =>
      fun environment result meaning =>
      ∃ (firstType : FirstOrder first) (sourceMeaning : Meaning environment firstType left)
        (continuationMeaning :
          Meaning (FirstOrderContext.cons firstType environment) result right),
        graphStep inner source environment firstType sourceMeaning ∧
          graphStep inner continuation (FirstOrderContext.cons firstType environment) result
            continuationMeaning ∧
          meaning.kernel = (sourceMeaning.bind continuationMeaning).kernel
  | _, _, .score weight => fun environment _ meaning =>
      ∃ (pure : Pure weight) (measurable : ValueMeasurable environment .nnreal weight pure),
        meaning.kernel = (Meaning.score weight measurable).kernel
  | _, _, .normalize source => fun environment result meaning =>
      ∃ (sourceMeaning : Meaning environment result .sfin),
        graphStep inner source environment result sourceMeaning ∧
          ∃ ready : sourceMeaning.NormalizeReady,
            meaning.kernel = (sourceMeaning.normalize ready).kernel
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      fun environment result meaning =>
      ∃ (leftType : FirstOrder left) (rightType : FirstOrder right) (pure : Pure scrutinee)
        (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure)
        (firstMeaning : Meaning (FirstOrderContext.cons leftType environment) result _)
        (secondMeaning : Meaning (FirstOrderContext.cons rightType environment) result _),
        graphStep inner first (FirstOrderContext.cons leftType environment) result firstMeaning ∧
          graphStep inner second (FirstOrderContext.cons rightType environment) result secondMeaning ∧
          meaning.kernel = (Meaning.sumCases leftType rightType scrutinee measurable firstMeaning secondMeaning).kernel
  | _, _, .superpose countable body => fun environment result meaning =>
      ∃ bodyMeaning :
          Meaning (FirstOrderContext.cons countable.firstOrder environment) result .sfin,
        graphStep inner body (FirstOrderContext.cons countable.firstOrder environment) result
            bodyMeaning ∧
          meaning.kernel = (Meaning.superpose environment countable bodyMeaning).kernel
  | _, _, .mem key body => fun environment result meaning =>
      ∃ bodyMeaning : Meaning (FirstOrderContext.cons key.countable.firstOrder environment)
          result.memo_result .prob,
        graphStep inner body (FirstOrderContext.cons key.countable.firstOrder environment)
            result.memo_result bodyMeaning ∧
          meaning.kernel = (Meaning.mem key (environment := environment) bodyMeaning).kernel
  | _, _, .vmap (shape := shape) (argument := argument) values body =>
      fun environment result meaning =>
      ∃ (argumentType : FirstOrder argument) (pure : Pure values)
        (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
        (bodyMeaning : Meaning (FirstOrderContext.cons argumentType environment)
          result.tensor_element _),
        graphStep inner body (FirstOrderContext.cons argumentType environment) result.tensor_element
            bodyMeaning ∧
          meaning.kernel = (Meaning.vmap argumentType values measurable bodyMeaning).kernel
  | _, _, .force _ => fun _ _ _ => False
  | _, _, .recur (grade := .prob) (result := ty) body =>
      fun environment result meaning =>
      (∃ attempt : _ ⊢ Prob (Option ty), body = Code.loopBody attempt ∧
          let plan := PositiveBody.recognizeRoot environment result inner .prob body
          ∃ inhabited : Nonempty plan.Premise,
            let reading := plan.reconstruct (Classical.choice inhabited)
            ∃ ready : Grade.prob = Grade.prob → reading.AlmostSure,
              meaning.kernel = (reading.meaning ready).kernel) ∨
        ∃ recognized : RecognizedRecur (environment := environment) result inner body,
          meaning.kernel = recognized.meaning.kernel
  | _, _, .recur (grade := .sfin) body => fun environment result meaning =>
      ∃ recognized : RecognizedRecur (environment := environment) result inner body,
        meaning.kernel = recognized.meaning.kernel
  | _, _, .var _ => ⟨⟩
  | _, _, .unit => ⟨⟩
  | _, _, .bool _ => ⟨⟩
  | _, _, .atom _ => ⟨⟩
  | _, _, .atomEq _ _ => ⟨⟩
  | _, _, .indexEq _ _ => ⟨⟩
  | _, _, .indexArith _ _ _ => ⟨⟩
  | _, _, .nat _ => ⟨⟩
  | _, _, .real _ => ⟨⟩
  | _, _, .nnrat _ => ⟨⟩
  | _, _, .positive _ => ⟨⟩
  | _, _, .interval _ => ⟨⟩
  | _, _, .literal _ _ => ⟨⟩
  | _, _, .pair _ _ => ⟨⟩
  | _, _, .projectFirst _ => ⟨⟩
  | _, _, .projectSecond _ => ⟨⟩
  | _, _, .inl _ => ⟨⟩
  | _, _, .inr _ => ⟨⟩
  | _, _, .valueSumCases _ _ _ => ⟨⟩
  | _, _, .lam _ => ⟨⟩
  | _, _, .app _ _ => ⟨⟩
  | _, _, .ite _ _ _ => ⟨⟩
  | _, _, .binary _ _ _ => ⟨⟩
  | _, _, .nullary _ => ⟨⟩
  | _, _, .unary _ _ => ⟨⟩
  | _, _, .reduce _ _ _ => ⟨⟩
  | _, _, .tabulate _ => ⟨⟩
  | _, _, .tensorIndex _ _ => ⟨⟩
  | _, _, .thunk _ => ⟨⟩
  | _, _, .listNil => ⟨⟩
  | _, _, .listCons _ _ => ⟨⟩
  | _, _, .listView _ => ⟨⟩
  | _, _, .listFold _ _ _ => ⟨⟩
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- No rule for `recur`: the reading a loop's own attempt is refused, so a
loop inside an attempt has no interpretation. -/
def Derivation.noLoop : Derivation.Inner :=
  ⟨fun _ _ _ _ => False⟩

/-- The loop-free graph. It is what a guarded loop's attempt is read with. -/
def Derivation.flat : Derivation.Inner :=
  ⟨fun code environment result meaning =>
    Derivation.graphStep Derivation.noLoop code environment result meaning⟩

/-- The continuous semantic graph. -/
def Derivation.graph : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Derivation.Motive context judgment :=
  Derivation.graphStep Derivation.flat

/-- A meaning is derived for typed source code by the continuous semantic graph. -/
abbrev Derivation {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Code context grade ty) (meaning : Meaning environment result grade) : Prop :=
  Derivation.graph source environment result meaning

namespace Derivation

/-- A selected positive body enters the semantic graph at either grade. -/
@[trust_claim] theorem recur_recognized {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : Code (.thunk grade ty :: context) grade ty}
    (recognized : RecognizedRecur (environment := environment) result Derivation.flat body) :
    Derivation (.recur body) recognized.meaning := by
  cases grade with
  | prob => exact Or.inr ⟨recognized, rfl⟩
  | sfin => exact ⟨recognized, rfl⟩

theorem ret {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    Derivation (.ret value) (Meaning.ret value measurable) := ⟨pure, measurable, rfl⟩

theorem uniform {context : Ctx} (environment : FirstOrderContext context) :
    Derivation (.prim .uniform .argsNil) (Meaning.uniform environment) := rfl

@[trust_claim] theorem categorical (count : Nat) [NeZero count] {context : Ctx}
    {environment : FirstOrderContext context} (weights : context ⊢ ℝ≥0^[count])
    {pure : Pure weights}
    (measurable : ValueMeasurable environment (.tensor [count] .nnreal) weights pure)
    (positive : Bool := false) :
    Derivation (Code.categorical weights positive)
      (Meaning.categorical count environment weights measurable) :=
  ⟨pure, measurable, rfl⟩

theorem lift {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {source : context ⊢ Prob ty}
    {meaning : Meaning environment result .prob} (derivation : Derivation source meaning) :
    Derivation (.lift source) meaning.lift := ⟨meaning, derivation, rfl⟩

theorem bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    {sourceMeaning : Meaning environment firstType left}
    {continuationMeaning : Meaning (FirstOrderContext.cons firstType environment) result right}
    (sourceDerivation : Derivation source sourceMeaning)
    (continuationDerivation : Derivation continuation continuationMeaning) :
    Derivation (.bind source continuation) (sourceMeaning.bind continuationMeaning) :=
  ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation, continuationDerivation, rfl⟩

/-- The semantic graph follows the selected source branch with its payload binder. -/
@[trust_claim] theorem sumCases {context : Ctx} {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure)
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {firstMeaning : Meaning (FirstOrderContext.cons leftType environment) result grade}
    {secondMeaning : Meaning (FirstOrderContext.cons rightType environment) result grade}
    (firstDerivation : Derivation first firstMeaning)
    (secondDerivation : Derivation second secondMeaning) :
    Derivation (.sumCases scrutinee first second)
      (Meaning.sumCases leftType rightType scrutinee measurable firstMeaning secondMeaning) :=
  ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
    firstDerivation, secondDerivation, rfl⟩

theorem score {context : Ctx} {environment : FirstOrderContext context}
    (weight : context ⊢ ℝ≥0) {pure : Pure weight}
    (measurable : ValueMeasurable environment .nnreal weight pure) :
    Derivation (.score weight) (Meaning.score weight measurable) := ⟨pure, measurable, rfl⟩

theorem vmap {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (argumentType : FirstOrder argument)
    {result : FirstOrder ty} {values : context ⊢ argument^shape} {pure : Pure values}
    {body : Code (argument :: context) grade ty}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {bodyMeaning : Meaning (FirstOrderContext.cons argumentType environment) result grade}
    (bodyDerivation : Derivation body bodyMeaning) :
    Derivation (.vmap values body) (Meaning.vmap argumentType values measurable bodyMeaning) :=
  ⟨argumentType, pure, measurable, bodyMeaning, bodyDerivation, rfl⟩

/-- The semantic graph normalizes a source whose mass is finite and nonzero at
every input. -/
@[trust_claim] theorem normalize {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {source : context ⊢ Measure ty}
    {meaning : Meaning environment result .sfin}
    (sourceDerivation : Derivation source meaning) (ready : meaning.NormalizeReady) :
    Derivation (.normalize source) (meaning.normalize ready) :=
  ⟨meaning, sourceDerivation, ready, rfl⟩

/-- The semantic graph sums the body over the inhabitants of the index. -/
@[trust_claim] theorem superpose {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (countable : Countable index) {body : (context, index) ⊢ Measure ty}
    {bodyMeaning :
      Meaning (FirstOrderContext.cons countable.firstOrder environment) result .sfin}
    (bodyDerivation : Derivation body bodyMeaning) :
    Derivation (.superpose countable body)
      (Meaning.superpose environment countable bodyMeaning) :=
  ⟨bodyMeaning, bodyDerivation, rfl⟩

end Derivation

/-- A reading of a loop's attempt is functional when it pins that attempt's
kernel. -/
def Derivation.InnerFunctional (inner : Derivation.Inner) : Prop :=
  RecurInner.Functional inner

/-- The functional-graph obligation at each judgment. Values and argument
tuples carry none. -/
def Derivation.Functional (inner : Derivation.Inner) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, source =>
      ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
        {leftMeaning rightMeaning : Meaning environment result grade},
        graphStep inner source environment result leftMeaning →
          graphStep inner source environment result rightMeaning →
          leftMeaning.kernel = rightMeaning.kernel
  | .val _, _ => True
  | .args _, _ => True

private theorem Derivation.functional_at (inner : Derivation.Inner)
    (innerFunctional : Derivation.InnerFunctional inner) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Functional inner phrase := by
  induction phrase with
  | ret value | realFn _ value =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨_, leftMeasurable, leftEqual⟩
      rcases rightDerivation with ⟨_, rightMeasurable, rightEqual⟩
      exact leftEqual.trans rightEqual.symm
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ _ leftDerivation rightDerivation
          exact leftDerivation.trans rightDerivation.symm
      | categorical count nonzero =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro _ _ _ _ leftDerivation rightDerivation
              rcases leftDerivation with ⟨_, _, leftEqual⟩
              rcases rightDerivation with ⟨_, _, rightEqual⟩
              exact leftEqual.trans rightEqual.symm
  | lift source induction =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨leftSource, leftDerivation, leftEqual⟩
      rcases rightDerivation with ⟨rightSource, rightDerivation, rightEqual⟩
      exact leftEqual.trans ((induction leftDerivation rightDerivation).trans rightEqual.symm)
  | bind source continuation sourceInduction continuationInduction =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨leftType, leftSource, leftContinuation, leftSourceDerivation,
        leftContinuationDerivation, leftEqual⟩
      rcases rightDerivation with ⟨rightType, rightSource, rightContinuation, rightSourceDerivation,
        rightContinuationDerivation, rightEqual⟩
      apply leftEqual.trans
      apply Eq.trans _ rightEqual.symm
      have sourceEqual := sourceInduction leftSourceDerivation rightSourceDerivation
      have continuationEqual :=
        continuationInduction leftContinuationDerivation rightContinuationDerivation
      apply Kernel.ext
      intro input
      rw [Meaning.bind_apply, Meaning.bind_apply]
      rw [sourceEqual, continuationEqual]
  | score weight =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨_, leftMeasurable, leftEqual⟩
      rcases rightDerivation with ⟨_, rightMeasurable, rightEqual⟩
      exact leftEqual.trans rightEqual.symm
  | normalize source induction =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨leftSource, leftDerivation, leftDefined, leftEqual⟩
      rcases rightDerivation with ⟨rightSource, rightDerivation, rightDefined, rightEqual⟩
      apply leftEqual.trans
      apply Eq.trans _ rightEqual.symm
      have sourceEqual := induction leftDerivation rightDerivation
      apply Kernel.ext
      intro input
      exact Meaning.normalize_congr_at _ _ leftDefined rightDefined input input
        (congrArg (fun kernel => kernel input) sourceEqual)
  | vmap values body _ bodyInduction =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨leftType, _, leftMeasurable, leftBody, leftBodyDerivation,
        leftEqual⟩
      rcases rightDerivation with ⟨rightType, _, rightMeasurable, rightBody, rightBodyDerivation,
        rightEqual⟩
      apply leftEqual.trans
      apply Eq.trans _ rightEqual.symm
      refine GradedKernel.product_congr _ _ _ fun index => ?_
      apply Kernel.ext
      intro input
      show leftBody.kernel _ = rightBody.kernel _
      rw [bodyInduction leftBodyDerivation rightBodyDerivation]
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro _ _ _ _ leftDerivation rightDerivation
      rcases leftDerivation with ⟨_, _, _, leftMeasurable, leftFirst, leftSecond,
        leftFirstDerivation, leftSecondDerivation, leftEqual⟩
      rcases rightDerivation with ⟨_, _, _, rightMeasurable, rightFirst, rightSecond,
        rightFirstDerivation, rightSecondDerivation, rightEqual⟩
      apply leftEqual.trans
      apply Eq.trans _ rightEqual.symm
      apply Kernel.ext
      intro input
      rw [Meaning.sumCases_apply, Meaning.sumCases_apply,
        firstInduction leftFirstDerivation rightFirstDerivation,
        secondInduction leftSecondDerivation rightSecondDerivation]
  | superpose countable body bodyInduction =>
      intro _ _ _ _ leftDerivation rightDerivation
      obtain ⟨leftBody, leftBodyDerivation, leftEqual⟩ := leftDerivation
      obtain ⟨rightBody, rightBodyDerivation, rightEqual⟩ := rightDerivation
      apply leftEqual.trans
      apply Eq.trans _ rightEqual.symm
      exact Meaning.superposeKernel_congr _ countable _
        (bodyInduction leftBodyDerivation rightBodyDerivation)
  | mem key body bodyInduction =>
      intro environment result left right leftDerivation rightDerivation
      obtain ⟨leftBody, leftDerivation, leftEqual⟩ := leftDerivation
      obtain ⟨rightBody, rightDerivation, rightEqual⟩ := rightDerivation
      exact leftEqual.trans ((Meaning.mem_congr key (environment := environment) leftBody rightBody
        (bodyInduction leftDerivation rightDerivation)).trans rightEqual.symm)
  | force =>
      intro _ _ _ _ leftDerivation
      exact False.elim leftDerivation
  | @recur _ grade _ _ _ =>
      intro _ _ _ _ leftDerivation rightDerivation
      cases grade with
      | sfin =>
          obtain ⟨leftRecognized, leftEqual⟩ := leftDerivation
          obtain ⟨rightRecognized, rightEqual⟩ := rightDerivation
          exact leftEqual.trans ((RecognizedRecur.meaning_congr innerFunctional
            leftRecognized rightRecognized).trans rightEqual.symm)
      | prob =>
          rcases leftDerivation with leftLoop | ⟨leftRecognized, leftEqual⟩
          · rcases rightDerivation with rightLoop | ⟨rightRecognized, _⟩
            · obtain ⟨_, _, leftInhabited, _, leftEqual⟩ := leftLoop
              obtain ⟨_, _, rightInhabited, _, rightEqual⟩ := rightLoop
              have same : leftInhabited = rightInhabited := Subsingleton.elim _ _
              subst rightInhabited
              exact leftEqual.trans rightEqual.symm
            · obtain ⟨attempt, shape, _⟩ := leftLoop
              exact False.elim (rightRecognized.notLoop ⟨attempt, shape⟩)
          · rcases rightDerivation with rightLoop | ⟨rightRecognized, rightEqual⟩
            · obtain ⟨attempt, shape, _⟩ := rightLoop
              exact False.elim (leftRecognized.notLoop ⟨attempt, shape⟩)
            · exact leftEqual.trans ((RecognizedRecur.meaning_congr innerFunctional
                leftRecognized rightRecognized).trans rightEqual.symm)
  | _ => trivial

/-- On the admitted generative fragment the graph does not depend on the
reading its loops give their attempts. `admitted` refuses `recur`, which is the
only constructor that consults that reading. -/
def Derivation.Transferable (inner other : Derivation.Inner) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, source =>
      ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
        {meaning : Meaning environment result grade},
        source.admitted = true →
        graphStep inner source environment result meaning →
        graphStep other source environment result meaning
  | .val _, _ => True
  | .args _, _ => True

private theorem Derivation.transfer_at (inner other : Derivation.Inner) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) :
    Transferable inner other phrase := by
  induction phrase with
  | ret _ | realFn _ _ =>
      intro _ _ _ _ derivation
      exact derivation
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ _ derivation
          exact derivation
      | categorical count nonzero =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro _ _ _ _ derivation
              exact derivation
  | bind source continuation sourceInduction continuationInduction =>
      intro _ _ _ admitted derivation
      obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
        continuationDerivation, equal⟩ := derivation
      exact ⟨firstType, sourceMeaning, continuationMeaning,
        sourceInduction (Pure.left admitted) sourceDerivation,
        continuationInduction (Pure.right admitted) continuationDerivation, equal⟩
  | sumCases _ _ _ _ firstInduction secondInduction =>
      intro _ _ _ admitted derivation
      obtain ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
        firstDerivation, secondDerivation, equal⟩ := derivation
      exact ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
        firstInduction (Pure.left (Pure.right admitted)) firstDerivation,
        secondInduction (Pure.right (Pure.right admitted)) secondDerivation, equal⟩
  | vmap _ _ _ bodyInduction =>
      intro _ _ _ admitted derivation
      obtain ⟨argumentType, pure, measurable, bodyMeaning, bodyDerivation, equal⟩ := derivation
      exact ⟨argumentType, pure, measurable, bodyMeaning,
        bodyInduction (Pure.right admitted) bodyDerivation, equal⟩
  | lift _ _ | score _ | normalize _ _ | recur _ _ | superpose _ _ _ =>
      intro _ _ _ admitted
      exact Bool.noConfusion admitted
  | mem =>
      intro _ _ _ admitted
      exact Bool.noConfusion admitted
  | force =>
      intro _ _ _ _ derivation
      exact False.elim derivation
  | _ => trivial

/-- Every admitted source reading transfers between loop readings. -/
@[trust_claim] theorem Derivation.transfer (inner other : Derivation.Inner) {context : Ctx} {grade : Grade}
    {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Code context grade ty) {meaning : Meaning environment result grade}
    (admitted : source.admitted = true)
    (derivation : Derivation.graphStep inner source environment result meaning) :
    Derivation.graphStep other source environment result meaning :=
  Derivation.transfer_at inner other source admitted derivation

/-- Refusing every loop is functional, so the loop-free graph is. -/
theorem Derivation.noLoop_functional : Derivation.InnerFunctional Derivation.noLoop := by
  intro _ _ _ _ _ _ _ _ leftDerivation _
  exact False.elim leftDerivation

theorem Derivation.flat_functional : Derivation.InnerFunctional Derivation.flat := by
  intro _ _ _ code _ _ _ _ leftDerivation rightDerivation
  exact Derivation.functional_at Derivation.noLoop Derivation.noLoop_functional code
    leftDerivation rightDerivation

/-- Any two accepted derivations of the same typed source have the same kernel. -/
@[trust_claim] theorem Derivation.functional {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context grade ty}
    {leftMeaning rightMeaning : Meaning environment result grade}
    (leftDerivation : Derivation source leftMeaning)
    (rightDerivation : Derivation source rightMeaning) :
    leftMeaning.kernel = rightMeaning.kernel :=
  Derivation.functional_at Derivation.flat Derivation.flat_functional source
    leftDerivation rightDerivation

/-- Almost-sure termination of a recursion: every positive reading of the body
has a least kernel of mass one at every captured parameter. -/
@[trust_claim] def AlmostSureRecur {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (body : Code (.thunk grade ty :: context) grade ty) : Prop :=
  ∀ premise : (PositiveBody.recognizeRoot environment result Derivation.flat grade body).Premise,
    ((PositiveBody.recognizeRoot environment result Derivation.flat grade body).reconstruct
      premise).AlmostSure

/-- The generic reading of a body outside the guarded loop, from the premise of
the recognizer and, at probability grade, termination. -/
@[trust_claim] theorem RecognizedRecur.of_children {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {body : Code (.thunk grade ty :: context) grade ty} (notLoop : NotLoopBody grade body)
    (children : (PositiveBody.recognize result Derivation.flat
      (RecurScope.root environment grade ty) result body).Premise)
    (ready : grade = .prob → AlmostSureRecur environment result body) :
    RecognizedRecur (environment := environment) result Derivation.flat body :=
  ⟨⟨cast (congrArg PositiveBodyPlan.Premise (PositiveBody.recognizeRoot_of_notLoop
      environment result Derivation.flat body notLoop).symm) children⟩,
    fun probability => ready probability _, notLoop⟩

/-- A source program paired with a kernel constructed by its semantic rules. -/
structure Interpretation {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (source : Code context grade ty) where
  meaning : Meaning environment result grade
  derivation : Derivation source meaning

namespace Interpretation

/-- The interpretation of a syntax-selected positive recursive body. -/
@[trust_claim] noncomputable def recurRecognized {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : Code (.thunk grade ty :: context) grade ty}
    (recognized : RecognizedRecur (environment := environment) result Derivation.flat body) :
    Interpretation environment result (.recur body) :=
  ⟨recognized.meaning, Derivation.recur_recognized recognized⟩

/-- Interpret return directly from source-value measurability. -/
noncomputable def ret {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    Interpretation environment result (.ret value) :=
  ⟨Meaning.ret value measurable, Derivation.ret value measurable⟩

/-- A return's meaning is the return of its value. -/
@[trust_claim] theorem ret_meaning {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    (ret value measurable).meaning = Meaning.ret value measurable :=
  rfl

/-- A source certificate for a deterministic analytic library call. -/
@[trust_claim] noncomputable def realFn {context : Ctx}
    {environment : FirstOrderContext context} (function : RealFunction)
    (argument : context ⊢ ℝ) {pure : Pure argument}
    (measurable : ValueMeasurable environment .real argument pure) :
    Interpretation environment .real (.realFn function argument) :=
  ⟨Meaning.realFn function argument measurable, ⟨pure, measurable, rfl⟩⟩

/-- Interpret the source memoizer as a countable table law: every key runs the
body once, at that key, and distinct keys draw independently. -/
noncomputable def mem {context : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ Prob result}
    (interpretation :
      Interpretation (FirstOrderContext.cons key.countable.firstOrder environment) resultType body) :
    Interpretation environment (.memo key resultType) (.mem key body) :=
  ⟨Meaning.mem key interpretation.meaning, ⟨interpretation.meaning, interpretation.derivation, rfl⟩⟩

/-- Interpret the real continuous Uniform primitive. -/
noncomputable def uniform {context : Ctx} (environment : FirstOrderContext context) :
    Interpretation environment .unitInterval (.prim .uniform .argsNil) :=
  ⟨Meaning.uniform environment, Derivation.uniform environment⟩

/-- Interpret the categorical draw of a lane from evaluated weights. -/
@[trust_claim] noncomputable def categorical (count : Nat) [NeZero count] {context : Ctx}
    (environment : FirstOrderContext context) (weights : context ⊢ ℝ≥0^[count])
    {pure : Pure weights}
    (measurable : ValueMeasurable environment (.tensor [count] .nnreal) weights pure)
    (positive : Bool := false) :
    Interpretation environment (.index [count]) (Code.categorical weights positive) :=
  ⟨Meaning.categorical count environment weights measurable,
    Derivation.categorical count weights measurable positive⟩

/-- Interpret probability inclusion without changing the source measure. -/
noncomputable def lift {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source) :
    Interpretation environment result (.lift source) :=
  ⟨interpretation.meaning.lift, Derivation.lift interpretation.derivation⟩

/-- Interpret dependent bind with its exact captured source environment. -/
noncomputable def bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation) :
    Interpretation environment result (.bind source continuation) :=
  ⟨sourceInterpretation.meaning.bind continuationInterpretation.meaning,
    Derivation.bind sourceInterpretation.derivation continuationInterpretation.derivation⟩

/-- A bind's meaning is the bind of its parts' meanings. -/
@[trust_claim] theorem bind_meaning {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation) :
    (sourceInterpretation.bind continuationInterpretation).meaning =
      sourceInterpretation.meaning.bind continuationInterpretation.meaning :=
  rfl

/-- Interpret only the branch selected by a measurable sum value. -/
@[trust_claim] noncomputable def sumCases {context : Ctx} {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure)
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    (firstInterpretation : Interpretation (FirstOrderContext.cons leftType environment) result first)
    (secondInterpretation : Interpretation (FirstOrderContext.cons rightType environment) result second) :
    Interpretation environment result (.sumCases scrutinee first second) :=
  ⟨Meaning.sumCases leftType rightType scrutinee measurable firstInterpretation.meaning secondInterpretation.meaning,
    Derivation.sumCases leftType rightType scrutinee measurable
      firstInterpretation.derivation secondInterpretation.derivation⟩

/-- Interpret a score using the evaluated measurable source weight. -/
noncomputable def score {context : Ctx} {environment : FirstOrderContext context}
    (weight : context ⊢ ℝ≥0) {pure : Pure weight}
    (measurable : ValueMeasurable environment .nnreal weight pure) :
    Interpretation environment .unit (.score weight) :=
  ⟨Meaning.score weight measurable, Derivation.score weight measurable⟩

/-- Interpret normalization of a source whose mass is finite and nonzero at
every input. -/
@[trust_claim] noncomputable def normalize {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty} (interpretation : Interpretation environment result source)
    (ready : interpretation.meaning.NormalizeReady) :
    Interpretation environment result (.normalize source) :=
  ⟨interpretation.meaning.normalize ready,
    Derivation.normalize interpretation.derivation ready⟩

/-- Interpret a superposition by summing the body over its countable index.
The grade stays `.sfin`, so no normalization premise arises here. -/
@[trust_claim] noncomputable def superpose {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (countable : Countable index) {body : (context, index) ⊢ Measure ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons countable.firstOrder environment) result body) :
    Interpretation environment result (.superpose countable body) :=
  ⟨Meaning.superpose environment countable bodyInterpretation.meaning,
    Derivation.superpose environment countable bodyInterpretation.derivation⟩

/-- Every constructed source interpretation denotes an s-finite measure at each input. -/
@[trust_claim] noncomputable def sfinite {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context grade ty} (interpretation : Interpretation environment result source)
    (input : Env base context) : Measure.SFinite (interpretation.meaning.kernel input) :=
  interpretation.meaning.sfinite.measure input

/-- Probability-grade source interpretations have total mass one. -/
@[trust_claim] theorem probability {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (input : Env base context) : Measure.IsProbability (interpretation.meaning.kernel input) :=
  interpretation.meaning.probability rfl input

/-- The exact typed source determines its interpreted kernel uniquely. -/
@[trust_claim] theorem unique {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context grade ty}
    (left right : Interpretation environment result source) :
    left.meaning.kernel = right.meaning.kernel :=
  Derivation.functional left.derivation right.derivation

end Interpretation

end RePPL.Ch.Semantics
