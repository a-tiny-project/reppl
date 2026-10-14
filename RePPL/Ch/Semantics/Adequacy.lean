import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.Semantics.Superpose
import Trust.Claim

set_option autoImplicit false

/-! # Forward adequacy

`Eval` is a pointwise output graph over the syntax. It relates one input `γ`
of the captured environment to one output measure. It never mentions a
`Meaning` or an s-finiteness witness, and it reads the semantic graph only at
`recur`, through the reading the recognizer selects there.

`church_adequacy` says that an interpreted program's kernel at `γ` is an output
of `Eval` at `γ`. `Eval.functional` says there is at most one, so the kernel at
`γ` is the output. `Def_γ` asks only what evaluation at `γ` demands: a bind's
continuation must be defined almost everywhere under its source's output, and
nothing more.

At `normalize`, `Eval` asks the source's output at `γ` to be normalizable and
normalizes it. The interpretation's premise, `Meaning.NormalizeReady`, gives
normalizability at every input and so at `γ`, and `Meaning.normalize_apply`
makes the kernel there the normalized source output.

At `recur`, `Eval` is the recognized reading's least kernel at `γ`. The lemma
holds there by construction. It says nothing about how that least kernel arises
from the body at `γ`: the depth tables of `Ch/Finite/Sound/Recur.lean` bound it
from below and no more. This is not adequacy for recursion.

The converse, from a pointwise graph to a kernel, is not claimed: an output at
every `γ` gives no measurable kernel.
-/

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-- The pointwise output graph at each judgment. Code relates an input of the
captured environment to one output measure. Values and argument tuples carry
no output. -/
def Eval.Motive (context : Ctx) : Judgment → Type
  | .code _ ty => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Env base context → Measure result.space → Prop
  | .val _ => PUnit
  | .args _ => PUnit

/-- The pointwise output graph. A bind keeps its source's output and a
measurable continuation kernel that agrees with the continuation's outputs
almost everywhere under it. `superpose` keeps a countable family, `mem` its
table's family with the output the product of that family, and `vmap` a
product of one-point factors. `recur` is the recognized reading's least kernel
at the input, with mass one there at the probability grade. `force` has no
output, as in the semantic graph. -/
def Eval : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Eval.Motive context judgment
  | _, _, .ret value => fun _ result γ μ =>
      ∃ pure : Pure value, μ = Measure.dirac result.space (value.eval base pure γ)
  | _, _, .realFn function argument => fun _ _ γ μ =>
      ∃ pure : Pure argument, μ = Measure.dirac (FirstOrder.space .real)
        (realFunction function (argument.eval base pure γ))
  | _, _, .prim .uniform .argsNil => fun _ _ _ μ => μ = uniform01
  | _, _, .prim (.categorical count nonzero _) (.argsCons weights .argsNil) => fun _ _ γ μ =>
      ∃ pure : Pure weights, μ = @laneDraw count nonzero (weights.eval base pure γ)
  | _, _, .lift source => fun environment result γ μ => Eval source environment result γ μ
  | _, _, .bind (first := first) source continuation => fun environment result γ μ =>
      ∃ (firstType : FirstOrder first) (ν : Measure firstType.space)
        (κ : Kernel firstType.space result.space),
        Eval source environment firstType γ ν ∧
          ν.AE (fun value => Eval continuation (FirstOrderContext.cons firstType environment)
            result (value, γ) (κ value)) ∧
          μ = ν.bind κ
  | _, _, .score weight => fun _ _ γ μ =>
      ∃ pure : Pure weight, μ = Measure.smul (ENNReal.finite (weight.eval base pure γ))
        (Measure.dirac (FirstOrder.space .unit) ())
  | _, _, .normalize source => fun environment result γ μ =>
      ∃ ν : Measure result.space, Eval source environment result γ ν ∧
        ∃ defined : Measure.IsNormalizable ν, μ = Measure.normalize ν defined
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      fun environment result γ μ =>
      ∃ (leftType : FirstOrder left) (rightType : FirstOrder right) (pure : Pure scrutinee),
        match scrutinee.eval base pure γ with
        | .inl value =>
            Eval first (FirstOrderContext.cons leftType environment) result (value, γ) μ
        | .inr value =>
            Eval second (FirstOrderContext.cons rightType environment) result (value, γ) μ
  | _, _, .superpose (index := index) countable body => fun environment result γ μ =>
      ∃ family : index.denote base → Measure result.space,
        (∀ value, Eval body (FirstOrderContext.cons countable.firstOrder environment) result
          (value, γ) (family value)) ∧
        μ = Measure.sum fun position =>
          match (Countable.enumeration base countable).decode position with
          | some value => family value
          | none => Measure.zero result.space
  | _, _, .mem (key := keyType) key body => fun environment result γ μ =>
      ∃ family : keyType.denote base → Measure result.memo_result.space,
        (∀ value, Eval body (FirstOrderContext.cons key.countable.firstOrder environment)
          result.memo_result (value, γ) (family value)) ∧
        Pi.IsProduct μ family
  | _, _, .vmap (shape := shape) (argument := argument) (grade := grade) values body =>
      fun environment result γ μ =>
      ∃ (argumentType : FirstOrder argument) (pure : Pure values)
        (factors : Shape.Index shape →
          GradedKernel (Space.discrete Unit) result.tensor_element.space grade),
        (∀ index, Eval body (FirstOrderContext.cons argumentType environment)
          result.tensor_element (values.eval base pure γ index, γ) ((factors index).kernel ())) ∧
        μ = (GradedKernel.product shape factors).kernel ()
  | _, _, .force _ => fun _ _ _ _ => False
  | _, _, .recur (grade := grade) body => fun environment result γ μ =>
      ∃ available : Nonempty
          (PositiveBody.recognizeRoot environment result Derivation.flat grade body).Premise,
        let reading := (PositiveBody.recognizeRoot environment result Derivation.flat grade
          body).reconstruct (Classical.choice available)
        (grade = .prob → reading.leastKernel.kernel γ Set.univ = ENNReal.one) ∧
          μ = reading.leastKernel.kernel γ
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

/-- The outputs `Eval` assigns at one input. -/
abbrev Den {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (γ : Env base context) :
    Type :=
  { μ : Measure result.space // Eval code environment result γ μ }

/-- Definedness at each judgment. Values and argument tuples carry none. -/
def Def_γ.Motive (context : Ctx) : Judgment → Type
  | .code _ ty => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Env base context → Prop
  | .val _ => PUnit
  | .args _ => PUnit

/-- Definedness at one input, asked only where evaluation there demands it. A
bind's continuation is asked almost everywhere under its source's output.
`superpose` and `mem` ask at every key, which they sum or table. `normalize`
asks for a source mass strictly between zero and infinity. -/
def Def_γ : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Def_γ.Motive context judgment
  | _, _, .ret value => fun _ _ _ => Nonempty (Pure value)
  | _, _, .realFn _ argument => fun _ _ _ => Nonempty (Pure argument)
  | _, _, .prim .uniform .argsNil => fun _ _ _ => True
  | _, _, .prim (.categorical _ _ _) (.argsCons weights .argsNil) => fun _ _ _ =>
      Nonempty (Pure weights)
  | _, _, .lift source => fun environment result γ => Def_γ source environment result γ
  | _, _, .bind (first := first) source continuation => fun environment result γ =>
      ∃ firstType : FirstOrder first, Def_γ source environment firstType γ ∧
        ∃ ν : Measure firstType.space, Eval source environment firstType γ ν ∧
          ν.AE (fun value =>
            Def_γ continuation (FirstOrderContext.cons firstType environment) result (value, γ))
  | _, _, .score weight => fun _ _ _ => Nonempty (Pure weight)
  | _, _, .normalize source => fun environment result γ =>
      Def_γ source environment result γ ∧
        ∃ ν : Measure result.space, Eval source environment result γ ν ∧ Measure.IsNormalizable ν
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      fun environment result γ =>
      ∃ (leftType : FirstOrder left) (rightType : FirstOrder right) (pure : Pure scrutinee),
        match scrutinee.eval base pure γ with
        | .inl value =>
            Def_γ first (FirstOrderContext.cons leftType environment) result (value, γ)
        | .inr value =>
            Def_γ second (FirstOrderContext.cons rightType environment) result (value, γ)
  | _, _, .superpose countable body => fun environment result γ =>
      ∀ value, Def_γ body (FirstOrderContext.cons countable.firstOrder environment) result
        (value, γ)
  | _, _, .mem key body => fun environment result γ =>
      ∀ value, Def_γ body (FirstOrderContext.cons key.countable.firstOrder environment)
        result.memo_result (value, γ)
  | _, _, .vmap (argument := argument) values body => fun environment result γ =>
      ∃ (argumentType : FirstOrder argument) (pure : Pure values), ∀ index,
        Def_γ body (FirstOrderContext.cons argumentType environment) result.tensor_element
          (values.eval base pure γ index, γ)
  | _, _, .force _ => fun _ _ _ => False
  | _, _, .recur (grade := grade) body => fun environment result γ =>
      ∃ available : Nonempty
          (PositiveBody.recognizeRoot environment result Derivation.flat grade body).Premise,
        grade = .prob → ((PositiveBody.recognizeRoot environment result Derivation.flat grade
          body).reconstruct (Classical.choice available)).leastKernel.kernel γ Set.univ =
            ENNReal.one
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

/-! ### Functionality -/

/-- Binding against kernels that agree almost everywhere under the source
gives one measure. -/
private theorem bind_congr_ae {first second : Type} {source : Space first}
    {target : Space second} {measure : Measure source} {left right : Kernel source target}
    (equal : measure.AE fun value => left value = right value) :
    measure.bind left = measure.bind right := by
  apply Measure.ext
  intro region measurable
  rw [Measure.bind_apply _ _ measurable, Measure.bind_apply _ _ measurable]
  exact lintegral_congr_ae (equal.mono fun _ same => congrArg (fun law => law region) same)

/-- The functional-graph obligation at each judgment. Values and argument
tuples carry none. -/
def Eval.Functional {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .code _ ty, source =>
      ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
        {γ : Env base context} {left right : Measure result.space},
        Eval source environment result γ left → Eval source environment result γ right →
          left = right
  | .val _, _ => True
  | .args _, _ => True

private theorem Eval.functional_at {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Eval.Functional phrase := by
  induction phrase with
  | ret value | realFn _ value | score value =>
      intro _ _ _ _ _ left right
      obtain ⟨_, leftEqual⟩ := left
      obtain ⟨_, rightEqual⟩ := right
      exact leftEqual.trans rightEqual.symm
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ _ _ left right
          exact left.trans right.symm
      | categorical =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro _ _ _ _ _ left right
              obtain ⟨_, leftEqual⟩ := left
              obtain ⟨_, rightEqual⟩ := right
              exact leftEqual.trans rightEqual.symm
  | lift source induction =>
      intro _ _ _ _ _ left right
      exact induction left right
  | bind source continuation sourceInduction continuationInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨_, leftSource, leftKernel, leftSourceEval, leftContinuation, leftEqual⟩ := left
      obtain ⟨_, rightSource, rightKernel, rightSourceEval, rightContinuation, rightEqual⟩ := right
      have sourceEqual : leftSource = rightSource := sourceInduction leftSourceEval rightSourceEval
      subst sourceEqual
      rw [leftEqual, rightEqual]
      exact bind_congr_ae ((leftContinuation.and rightContinuation).mono fun _ both =>
        continuationInduction both.1 both.2)
  | normalize source induction =>
      intro _ _ _ _ _ left right
      obtain ⟨leftSource, leftEval, _, leftEqual⟩ := left
      obtain ⟨rightSource, rightEval, _, rightEqual⟩ := right
      have sourceEqual : leftSource = rightSource := induction leftEval rightEval
      subst sourceEqual
      exact leftEqual.trans rightEqual.symm
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro _ _ γ _ _ left right
      obtain ⟨_, _, pure, left⟩ := left
      obtain ⟨_, _, _, right⟩ := right
      generalize scrutinee.eval base pure γ = value at left right
      cases value with
      | inl value => exact firstInduction left right
      | inr value => exact secondInduction left right
  | superpose countable body bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨leftFamily, leftEval, leftEqual⟩ := left
      obtain ⟨rightFamily, rightEval, rightEqual⟩ := right
      have familyEqual : leftFamily = rightFamily :=
        funext fun value => bodyInduction (leftEval value) (rightEval value)
      subst familyEqual
      exact leftEqual.trans rightEqual.symm
  | mem key body bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨leftFamily, leftEval, leftProduct⟩ := left
      obtain ⟨rightFamily, rightEval, rightProduct⟩ := right
      have familyEqual : leftFamily = rightFamily :=
        funext fun value => bodyInduction (leftEval value) (rightEval value)
      subst familyEqual
      exact leftProduct.ext rightProduct
  | vmap values body _ bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨_, _, leftFactors, leftEval, leftEqual⟩ := left
      obtain ⟨_, _, rightFactors, rightEval, rightEqual⟩ := right
      rw [leftEqual, rightEqual]
      exact GradedKernel.product_congr_at _ leftFactors rightFactors () () fun index =>
        bodyInduction (leftEval index) (rightEval index)
  | force =>
      intro _ _ _ _ _ left
      exact False.elim left
  | recur body _ =>
      intro _ _ _ _ _ left right
      obtain ⟨_, _, leftEqual⟩ := left
      obtain ⟨_, _, rightEqual⟩ := right
      exact leftEqual.trans rightEqual.symm
  | _ => trivial

/-- `Eval` assigns at most one output at each input, on all code. -/
@[trust_claim] theorem Eval.functional {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {γ : Env base context} {left right : Measure result.space}
    (leftEval : Eval code environment result γ left)
    (rightEval : Eval code environment result γ right) : left = right :=
  Eval.functional_at code leftEval rightEval

/-- At each input there is at most one denotation. -/
@[trust_claim] instance Den.subsingleton {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {γ : Env base context} :
    Subsingleton (Den code environment result γ) :=
  ⟨fun left right => Subtype.ext (Eval.functional left.2 right.2)⟩

/-! ### Forward agreement -/

/-- The forward obligation at each judgment. Values and argument tuples carry
none. -/
def Derivation.Evaluates {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, source =>
      ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
        {meaning : Meaning environment result grade},
        Derivation.graphStep Derivation.flat source environment result meaning →
          ∀ γ, Eval source environment result γ (meaning.kernel γ)
  | .val _, _ => True
  | .args _, _ => True

private theorem Derivation.evaluates_at {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Derivation.Evaluates phrase := by
  induction phrase with
  | ret value | realFn _ value =>
      intro _ _ _ derivation γ
      obtain ⟨pure, _, equal⟩ := derivation
      exact ⟨pure, by rw [equal]; rfl⟩
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ derivation γ
          exact congrArg (fun kernel => kernel γ) derivation
      | categorical =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro _ _ _ derivation γ
              obtain ⟨pure, _, equal⟩ := derivation
              exact ⟨pure, by rw [equal]; rfl⟩
  | lift source induction =>
      intro _ _ _ derivation γ
      obtain ⟨_, sourceDerivation, equal⟩ := derivation
      rw [equal]
      exact induction sourceDerivation γ
  | bind source continuation sourceInduction continuationInduction =>
      intro environment _ _ derivation γ
      obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
        continuationDerivation, equal⟩ := derivation
      refine ⟨firstType, sourceMeaning.kernel γ,
        continuationMeaning.kernel.precomp (fun value => (value, γ))
          (Space.pair_measurable (MeasurableMap.identity firstType.space)
            (MeasurableMap.constant firstType.space environment.space γ)),
        sourceInduction sourceDerivation γ,
        Measure.ae_of_forall fun value =>
          continuationInduction continuationDerivation (value, γ),
        ?_⟩
      rw [equal, Meaning.bind_apply]
  | score weight =>
      intro _ _ _ derivation γ
      obtain ⟨pure, _, equal⟩ := derivation
      exact ⟨pure, by rw [equal, Meaning.score_apply]⟩
  | normalize source induction =>
      intro _ _ _ derivation γ
      obtain ⟨sourceMeaning, sourceDerivation, ready, equal⟩ := derivation
      refine ⟨sourceMeaning.kernel γ, induction sourceDerivation γ, ready γ, ?_⟩
      rw [equal, Meaning.normalize_apply]
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro _ _ _ derivation γ
      obtain ⟨leftType, rightType, pure, _, _, _, firstDerivation, secondDerivation,
        equal⟩ := derivation
      refine ⟨leftType, rightType, pure, ?_⟩
      have kernelAt := congrArg (fun kernel => kernel γ) equal
      rw [Meaning.sumCases_apply] at kernelAt
      generalize scrutinee.eval base pure γ = value at kernelAt ⊢
      cases value with
      | inl value =>
          rw [kernelAt]
          exact firstInduction firstDerivation (value, γ)
      | inr value =>
          rw [kernelAt]
          exact secondInduction secondDerivation (value, γ)
  | superpose countable body bodyInduction =>
      intro _ _ _ derivation γ
      obtain ⟨bodyMeaning, bodyDerivation, equal⟩ := derivation
      refine ⟨fun value => bodyMeaning.kernel (value, γ),
        fun value => bodyInduction bodyDerivation (value, γ), ?_⟩
      rw [equal, Meaning.superpose_apply]
      rfl
  | mem key body bodyInduction =>
      intro _ _ _ derivation γ
      obtain ⟨bodyMeaning, bodyDerivation, equal⟩ := derivation
      refine ⟨fun value => bodyMeaning.kernel (value, γ),
        fun value => bodyInduction bodyDerivation (value, γ), ?_⟩
      rw [equal]
      exact Meaning.mem_isProduct key bodyMeaning γ
  | vmap values body _ bodyInduction =>
      intro environment _ _ derivation γ
      obtain ⟨argumentType, pure, _, bodyMeaning, bodyDerivation, equal⟩ := derivation
      refine ⟨argumentType, pure, fun index =>
          GradedKernel.precomp ⟨bodyMeaning.kernel, bodyMeaning.sfinite, bodyMeaning.probability⟩
            (fun _ : Unit => (values.eval base pure γ index, γ))
            (MeasurableMap.constant (Space.discrete Unit)
              (FirstOrderContext.cons argumentType environment).space
              (values.eval base pure γ index, γ)),
        fun index => bodyInduction bodyDerivation (values.eval base pure γ index, γ),
        ?_⟩
      rw [equal]
      exact GradedKernel.product_congr_at _ _ _ γ () fun _ => rfl
  | force =>
      intro _ _ _ derivation
      exact False.elim derivation
  | @recur _ grade _ _ _ =>
      intro _ _ _ derivation γ
      cases grade with
      | sfin =>
          obtain ⟨recognized, equal⟩ := derivation
          refine ⟨recognized.available, ?_⟩
          dsimp only
          exact ⟨(fun impossible => nomatch impossible), by rw [equal]; rfl⟩
      | prob =>
          rcases derivation with ⟨_, _, inhabited, ready, equal⟩ | ⟨recognized, equal⟩
          · refine ⟨inhabited, ?_⟩
            dsimp only
            exact ⟨fun _ => ready rfl γ, by rw [equal]; rfl⟩
          · refine ⟨recognized.available, ?_⟩
            dsimp only
            exact ⟨fun _ => recognized.almostSure rfl γ, by rw [equal]; rfl⟩
  | _ => trivial

/-- Forward adequacy. At every input, an interpreted program's kernel is an
output its pointwise graph assigns there. At `normalize` that output is the
source's output normalized, which the interpretation's premise makes
normalizable at the input.

At `recur` this holds by construction: `Eval` is the recognized reading's
least kernel at the input. It says nothing about how that least kernel arises
from the body at the input, which the depth tables bound only from below. It
is not adequacy for recursion. -/
@[trust_claim] theorem church_adequacy {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    (γ : Env base context) :
    Eval code environment result γ (interpretation.meaning.kernel γ) :=
  Derivation.evaluates_at code interpretation.derivation γ

/-- The kernel at an input is the one output `Eval` assigns there. -/
@[trust_claim] theorem church_adequacy_iff {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    (γ : Env base context) (μ : Measure result.space) :
    Eval code environment result γ μ ↔ μ = interpretation.meaning.kernel γ :=
  ⟨fun evaluation => Eval.functional evaluation (church_adequacy interpretation γ),
    fun same => same ▸ church_adequacy interpretation γ⟩

/-! ### Definedness -/

/-- The definedness obligation at each judgment. Values and argument tuples
carry none. -/
def Eval.Defines {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .code _ ty, source =>
      ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
        {γ : Env base context} {μ : Measure result.space},
        Eval source environment result γ μ → Def_γ source environment result γ
  | .val _, _ => True
  | .args _, _ => True

private theorem Eval.defines_at {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Eval.Defines phrase := by
  induction phrase with
  | ret value | realFn _ value | score value =>
      intro _ _ _ _ evaluation
      obtain ⟨pure, _⟩ := evaluation
      exact ⟨pure⟩
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ _ _
          trivial
      | categorical =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro _ _ _ _ evaluation
              obtain ⟨pure, _⟩ := evaluation
              exact ⟨pure⟩
  | lift source induction =>
      intro _ _ _ _ evaluation
      exact induction evaluation
  | bind source continuation sourceInduction continuationInduction =>
      intro _ _ _ _ evaluation
      obtain ⟨firstType, output, _, sourceEval, continuationEval, _⟩ := evaluation
      exact ⟨firstType, sourceInduction sourceEval, output, sourceEval,
        continuationEval.mono fun _ evaluation => continuationInduction evaluation⟩
  | normalize source induction =>
      intro _ _ _ _ evaluation
      obtain ⟨output, sourceEval, defined, _⟩ := evaluation
      exact ⟨induction sourceEval, output, sourceEval, defined⟩
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro _ _ γ _ evaluation
      obtain ⟨leftType, rightType, pure, evaluation⟩ := evaluation
      refine ⟨leftType, rightType, pure, ?_⟩
      generalize scrutinee.eval base pure γ = value at evaluation ⊢
      cases value with
      | inl value => exact firstInduction evaluation
      | inr value => exact secondInduction evaluation
  | superpose countable body bodyInduction =>
      intro _ _ _ _ evaluation
      obtain ⟨_, bodyEval, _⟩ := evaluation
      exact fun value => bodyInduction (bodyEval value)
  | mem key body bodyInduction =>
      intro _ _ _ _ evaluation
      obtain ⟨_, bodyEval, _⟩ := evaluation
      exact fun value => bodyInduction (bodyEval value)
  | vmap values body _ bodyInduction =>
      intro _ _ _ _ evaluation
      obtain ⟨argumentType, pure, _, bodyEval, _⟩ := evaluation
      exact ⟨argumentType, pure, fun index => bodyInduction (bodyEval index)⟩
  | force =>
      intro _ _ _ _ evaluation
      exact False.elim evaluation
  | recur body _ =>
      intro _ _ _ _ evaluation
      obtain ⟨available, almostSure, _⟩ := evaluation
      exact ⟨available, almostSure⟩
  | _ => trivial

/-- An output at an input makes the code defined there. -/
@[trust_claim] theorem Eval.defined {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} {γ : Env base context} {μ : Measure result.space}
    (evaluation : Eval code environment result γ μ) : Def_γ code environment result γ :=
  Eval.defines_at code evaluation

/-- Interpreted code is defined at every input. -/
@[trust_claim] theorem church_defined {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    (γ : Env base context) : Def_γ code environment result γ :=
  (church_adequacy interpretation γ).defined

end RePPL.Ch.Semantics
