module

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Carrier.Kernel
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Measure.Kernel.Pi.Law
public import Probability.Measure.Kernel.FoldList
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Pointwise outputs of the law

`Eval` relates one input of a captured first-order environment to one output
measure. A bind keeps its continuation's outputs almost everywhere under the
source output, so the graph asks nothing of a continuation off the source's
support. `fail` produces the zero measure, and `foldM` binds its initial output
against the ordered kernel of its step over its pure list.

At `fix`, `rankFix` and `memRec` the graph observes the region semantics' law:
the construct's meaning on any region where it is safe that holds the input.
Regions that hold the input agree there, so the observation is one measure.
Promotion keeps its body's output and asks it mass one at this input alone.
`normalizeTotal` returns a higher-order `Normalized` sum carrying a thunk, so
no first-order reading exists and its clause is vacuous.

`GraphFragment` is the syntax the graph reads: first-order bind values, fold
elements and case payloads, and pure returns, scores, weights, scrutinees,
lists and tensors. `fail`, `fix`, `rankFix`, `memRec` and (vacuously)
`normalizeTotal` are in the fragment; `force` is not.

This graph does not count execution steps or establish native execution
adequacy for recursion. Outputs at every input do not by themselves assemble a
measurable kernel. `Reading.Adequacy` proves that every output is the region
semantics' law, and that the fragment has an output wherever the code is safe.
-/

namespace RePPL.Ch.Meaning.Reading.Pointwise
open Probability Probability.Measure Probability.Measure.Real Probability.Real

def Eval.Motive (context : Syntax.Core.Ctx) : Syntax.Core.Judgment → Type
  | .code _ ty =>
      (environment : Carrier.Space.FirstOrderContext context) →
        (result : Syntax.FirstOrder ty) →
        Syntax.Core.Env Carrier.Base.base context →
        Measure result.space →
        Prop
  | .val _ => PUnit
  | .args _ => PUnit

/-- The pointwise output graph. A bind keeps its source's output and a
measurable continuation kernel that agrees with the continuation's outputs
almost everywhere under it. `superpose` keeps a countable family, `mem` its
table's family with the output the product of that family, `vmap` a product of
one-point factors, `fail` the zero measure, and `foldM` its initial output bound
against the ordered kernel of its step over its pure list. `fix`, `rankFix` and
`memRec` observe their meanings on a region where they are safe that holds the
input, and `promote` keeps its body's output when that output has mass one.
`force` has no output, and `normalizeTotal` has no first-order result type. -/
def Eval :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Eval.Motive context judgment
  | _, _, .ret value =>
      fun _ result γ μ =>
        ∃ pure : Syntax.Core.Pure value,
          μ = Measure.dirac result.space (value.eval Carrier.Base.base pure γ)
  | _, _, .prim .uniform .argsNil => fun _ _ _ μ => μ = uniform01
  | _, _, .prim (.require _) (.argsCons value .argsNil) =>
      fun _ result γ μ =>
        ∃ pure : Syntax.Core.Pure value,
          μ = Measure.dirac result.space (value.eval Carrier.Base.base pure γ)
  | _, _, .lift source => fun environment result γ μ => Eval source environment result γ μ
  | _, _, .bind (first := first) source continuation =>
      fun environment result γ μ =>
        ∃ (firstType : Syntax.FirstOrder first) (ν : Measure firstType.space)
          (κ : Kernel firstType.space result.space),
          Eval source environment firstType γ ν ∧
            ν.AE (fun value =>
              Eval continuation (Carrier.Space.FirstOrderContext.cons firstType environment) result
                (value, γ) (κ value)) ∧
            μ = ν.bind κ
  | _, _, .score weight =>
      fun _ _ γ μ =>
        ∃ pure : Syntax.Core.Pure weight,
          μ =
            Measure.smul (ENNReal.finite (weight.eval Carrier.Base.base pure γ))
              (Measure.dirac (Syntax.FirstOrder.space .unit) ())
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      fun environment result γ μ =>
        ∃ (leftType : Syntax.FirstOrder left) (rightType : Syntax.FirstOrder right) (pure : Syntax.Core.Pure scrutinee),
          match scrutinee.eval Carrier.Base.base pure γ with
          | .inl value =>
              Eval first (Carrier.Space.FirstOrderContext.cons leftType environment) result
                (value, γ) μ
          | .inr value =>
              Eval second (Carrier.Space.FirstOrderContext.cons rightType environment) result
                (value, γ) μ
  | _, _, .superpose (index := index) countable body =>
      fun environment result γ μ =>
        ∃ family : index.denote Carrier.Base.base → Measure result.space,
          (∀ value,
              Eval body (Carrier.Space.FirstOrderContext.cons countable.firstOrder environment)
                result (value, γ) (family value)) ∧
            μ = Measure.sum fun position =>
              match (Syntax.Core.Key.enumeration Carrier.Base.base countable).decode position with
              | some value => family value
              | none => Measure.zero result.space
  | _, _, .mem (key := keyType) key body =>
      fun environment result γ μ =>
        ∃ family : keyType.denote Carrier.Base.base → Measure result.memo_result.space,
          (∀ value,
              Eval body (Carrier.Space.FirstOrderContext.cons key.firstOrder environment)
                result.memo_result (value, γ) (family value)) ∧ Pi.IsProduct μ family
  | _, _, .memRec key order rank body =>
      fun environment result γ μ =>
        ∃ (region : Safe.Region _)
          (safe : Safe (Syntax.Core.Phrase.memRec key order rank body) region)
          (member : region (FirstOrder.Values.ofAtomicEnvironmentHom environment γ)),
          μ =
            FirstOrder.Values.lawMeasure .prob result
              (Safe.meaningOn (Syntax.Core.Phrase.memRec key order rank body) region safe
                ⟨_, member⟩)
  | _, _, .vmap (shape := shape) (argument := argument) (grade := grade) values body =>
      fun environment result γ μ =>
        ∃ (argumentType : Syntax.FirstOrder argument) (pure : Syntax.Core.Pure values)
          (factors : Syntax.Type.Shape.Index shape →
            Carrier.Kernel.GradedKernel (Space.discrete Unit) result.tensor_element.space grade),
          (∀ index,
              Eval body (Carrier.Space.FirstOrderContext.cons argumentType environment)
                result.tensor_element (values.eval Carrier.Base.base pure γ index, γ)
                ((factors index).kernel ())) ∧
            μ = (Carrier.Kernel.GradedKernel.product shape factors).kernel ()
  | _, _, .force _ => fun _ _ _ _ => False
  | _, _, .promote body =>
      fun environment result γ μ => Eval body environment result γ μ ∧ Measure.IsProbability μ
  | _, _, .fail => fun _ result _ μ => μ = Measure.zero result.space
  | _, _, .fix init body =>
      fun environment result γ μ =>
        ∃ (region : Safe.Region _) (safe : Safe (Syntax.Core.Phrase.fix init body) region)
          (member : region (FirstOrder.Values.ofAtomicEnvironmentHom environment γ)),
          μ =
            FirstOrder.Values.lawMeasure .sfin result
              (Safe.meaningOn (Syntax.Core.Phrase.fix init body) region safe ⟨_, member⟩)
  | _, _, .rankFix (grade := grade) order rank init body =>
      fun environment result γ μ =>
        ∃ (region : Safe.Region _)
          (safe : Safe (Syntax.Core.Phrase.rankFix order rank init body) region)
          (member : region (FirstOrder.Values.ofAtomicEnvironmentHom environment γ)),
          μ =
            FirstOrder.Values.lawMeasure grade result
              (Safe.meaningOn (Syntax.Core.Phrase.rankFix order rank init body) region safe
                ⟨_, member⟩)
  | _, _, .foldM (element := element) initial step rows =>
      fun environment result γ μ =>
        ∃ (elementType : Syntax.FirstOrder element) (pure : Syntax.Core.Pure rows)
          (ν : Measure result.space)
          (stepKernels : element.denote Carrier.Base.base → Kernel result.space result.space),
          Eval initial environment result γ ν ∧
            (∀ item ∈
                Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
                  (rows.eval Carrier.Base.base pure γ),
              ∀ current,
                Eval step
                  (Carrier.Space.FirstOrderContext.cons elementType
                    (Carrier.Space.FirstOrderContext.cons result environment))
                  result (item, current, γ) (stepKernels item current)) ∧
            μ =
              ν.bind
                (Kernel.foldList stepKernels
                  (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
                    (rows.eval Carrier.Base.base pure γ)))
  | _, _, .normalizeTotal _ => fun _ _ _ _ => False
  | _, _, .var _ => ⟨⟩
  | _, _, .unit => ⟨⟩
  | _, _, .atomEq _ _ => ⟨⟩
  | _, _, .indexEq _ _ => ⟨⟩
  | _, _, .indexArith _ _ _ => ⟨⟩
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
  | _, _, .dotGeneral _ _ _ _ _ => ⟨⟩
  | _, _, .scatterAdd _ _ _ _ => ⟨⟩
  | _, _, .thunk _ => ⟨⟩
  | _, _, .roll _ => ⟨⟩
  | _, _, .unroll _ _ => ⟨⟩
  | _, _, .fold _ _ _ => ⟨⟩
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- The outputs `Eval` assigns at one input. -/
abbrev Den {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (code : Syntax.Core.Code context grade ty)
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (γ : Syntax.Core.Env Carrier.Base.base context) : Type :=
  { μ : Measure result.space // Eval code environment result γ μ }

/-- A syntax sufficient for the graph to have an output, not a necessary one:
first-order bind values, fold elements and case payloads, pure returns, real
arguments, weights, scrutinees, lists and tensors, and both branches of every
case split. At the nodes the check reaches it excludes `force`. `fail`, `fix`,
`rankFix`, `memRec` and (vacuously on its higher-order result type)
`normalizeTotal` are admitted. Values and argument tuples are read only through
`Pure`, so they impose nothing here. -/
def GraphFragment :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Prop
  | _, _, .ret value => Syntax.Core.Pure value
  | _, _, .prim .uniform .argsNil => True
  | _, _, .prim (.require _) (.argsCons value .argsNil) => Syntax.Core.Pure value
  | _, _, .lift source => GraphFragment source
  | _, _, .bind (first := first) source continuation =>
      Syntax.FirstOrder first ∧ GraphFragment source ∧ GraphFragment continuation
  | _, _, .score weight => Syntax.Core.Pure weight
  | _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      Syntax.FirstOrder left ∧
        Syntax.FirstOrder right ∧
        Syntax.Core.Pure scrutinee ∧
        GraphFragment first ∧
        GraphFragment second
  | _, _, .superpose _ body => GraphFragment body
  | _, _, .mem _ body => GraphFragment body
  | _, _, .memRec _ _ _ _ => True
  | _, _, .vmap (argument := argument) values body =>
      Syntax.FirstOrder argument ∧ Syntax.Core.Pure values ∧ GraphFragment body
  | _, _, .force _ => False
  | _, _, .promote body => GraphFragment body
  | _, _, .fail => True
  | _, _, .fix _ _ => True
  | _, _, .rankFix _ _ _ _ => True
  | _, _, .foldM (element := element) initial step rows =>
      Syntax.FirstOrder element ∧
        Syntax.Core.Pure rows ∧
        GraphFragment initial ∧
        GraphFragment step
  | _, _, .normalizeTotal _ => True
  | _, _, .var _ => True
  | _, _, .unit => True
  | _, _, .atomEq _ _ => True
  | _, _, .indexEq _ _ => True
  | _, _, .indexArith _ _ _ => True
  | _, _, .literal _ _ => True
  | _, _, .pair _ _ => True
  | _, _, .projectFirst _ => True
  | _, _, .projectSecond _ => True
  | _, _, .inl _ => True
  | _, _, .inr _ => True
  | _, _, .valueSumCases _ _ _ => True
  | _, _, .lam _ => True
  | _, _, .app _ _ => True
  | _, _, .ite _ _ _ => True
  | _, _, .binary _ _ _ => True
  | _, _, .nullary _ => True
  | _, _, .unary _ _ => True
  | _, _, .reduce _ _ _ => True
  | _, _, .tabulate _ => True
  | _, _, .tensorIndex _ _ => True
  | _, _, .dotGeneral _ _ _ _ _ => True
  | _, _, .scatterAdd _ _ _ _ => True
  | _, _, .thunk _ => True
  | _, _, .roll _ => True
  | _, _, .unroll _ _ => True
  | _, _, .fold _ _ _ => True
  | _, _, .argsNil => True
  | _, _, .argsCons _ _ => True
termination_by structural _ _ phrase => phrase

/-! ### Functionality -/

/-- Binding against kernels that agree almost everywhere under the source
gives one measure. -/
theorem bind_congr_ae {first second : Type} {source : Space first} {target : Space second}
    {measure : Measure source} {left right : Kernel source target}
    (equal : measure.AE fun value => left value = right value) :
    measure.bind left = measure.bind right := by
  apply Measure.ext
  intro region measurable
  rw [Measure.bind_apply _ _ measurable, Measure.bind_apply _ _ measurable]
  exact lintegral_congr_ae (equal.mono fun _ same => congrArg (fun law => law region) same)

private theorem foldList_congr {α β : Type} {space : Space β}
    {left right : α → Kernel space space} :
    (items : List α) →
      (∀ item ∈ items, ∀ point, left item point = right item point) →
      Kernel.foldList left items = Kernel.foldList right items
  | [], _ => rfl
  | item :: items, agree => by
      rw [Kernel.foldList_cons, Kernel.foldList_cons]
      have headEq : left item = right item := Kernel.ext (agree item (List.mem_cons_self ..))
      rw [headEq, foldList_congr items fun next mem => agree next (List.mem_cons_of_mem _ mem)]

/-- The functional-graph obligation at each judgment. Values and argument
tuples carry none. -/
def Eval.Functional {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .code _ ty, source =>
      ∀ {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
        {γ : Syntax.Core.Env Carrier.Base.base context} {left right : Measure result.space},
        Eval source environment result γ left →
          Eval source environment result γ right →
          left = right
  | .val _, _ => True
  | .args _, _ => True

private theorem Eval.functional_at {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Eval.Functional phrase := by
  induction phrase with
  | ret value | score value =>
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
      | require =>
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
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro _ _ γ _ _ left right
      obtain ⟨_, _, pure, left⟩ := left
      obtain ⟨_, _, _, right⟩ := right
      generalize scrutinee.eval Carrier.Base.base pure γ = value at left right
      cases value with
      | inl value => exact firstInduction left right
      | inr value => exact secondInduction left right
  | superpose countable body bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨leftFamily, leftEval, leftEqual⟩ := left
      obtain ⟨rightFamily, rightEval, rightEqual⟩ := right
      have familyEqual : leftFamily = rightFamily := funext fun value =>
        bodyInduction (leftEval value) (rightEval value)
      subst familyEqual
      exact leftEqual.trans rightEqual.symm
  | memRec key order rank body =>
      intro _ result _ _ _ left right
      obtain ⟨_, leftSafe, leftMember, leftEqual⟩ := left
      obtain ⟨_, rightSafe, rightMember, rightEqual⟩ := right
      rw [leftEqual, rightEqual]
      exact congrArg (FirstOrder.Values.lawMeasure .prob result)
        (Safe.meaningOn_coherent _ leftSafe rightSafe leftMember rightMember)
  | mem key body bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨leftFamily, leftEval, leftProduct⟩ := left
      obtain ⟨rightFamily, rightEval, rightProduct⟩ := right
      have familyEqual : leftFamily = rightFamily := funext fun value =>
        bodyInduction (leftEval value) (rightEval value)
      subst familyEqual
      exact leftProduct.ext rightProduct
  | vmap values body _ bodyInduction =>
      intro _ _ _ _ _ left right
      obtain ⟨_, _, leftFactors, leftEval, leftEqual⟩ := left
      obtain ⟨_, _, rightFactors, rightEval, rightEqual⟩ := right
      rw [leftEqual, rightEqual]
      exact Carrier.Kernel.GradedKernel.product_congr_at _ leftFactors rightFactors () ()
        fun index => bodyInduction (leftEval index) (rightEval index)
  | promote body induction =>
      intro _ _ _ _ _ left right
      exact induction left.1 right.1
  | fail =>
      intro _ _ _ _ _ left right
      exact left.trans right.symm
  | fix init body =>
      intro _ result _ _ _ left right
      obtain ⟨_, leftSafe, leftMember, leftEqual⟩ := left
      obtain ⟨_, rightSafe, rightMember, rightEqual⟩ := right
      rw [leftEqual, rightEqual]
      exact congrArg (FirstOrder.Values.lawMeasure .sfin result)
        (Safe.meaningOn_coherent _ leftSafe rightSafe leftMember rightMember)
  | rankFix order rank init body =>
      intro _ result _ _ _ left right
      obtain ⟨_, leftSafe, leftMember, leftEqual⟩ := left
      obtain ⟨_, rightSafe, rightMember, rightEqual⟩ := right
      rw [leftEqual, rightEqual]
      exact congrArg (FirstOrder.Values.lawMeasure _ result)
        (Safe.meaningOn_coherent _ leftSafe rightSafe leftMember rightMember)
  | foldM initial step rows initialInduction stepInduction _ =>
      intro _ _ _ _ _ left right
      obtain ⟨_, _, leftInit, leftSteps, leftInitEval, leftStepEval, leftEqual⟩ := left
      obtain ⟨_, _, rightInit, rightSteps, rightInitEval, rightStepEval, rightEqual⟩ := right
      have initEqual : leftInit = rightInit := initialInduction leftInitEval rightInitEval
      subst initEqual
      rw [leftEqual, rightEqual,
        foldList_congr _ fun item mem current =>
          stepInduction (leftStepEval item mem current) (rightStepEval item mem current)]
  | force | normalizeTotal =>
      intro _ _ _ _ _ left
      exact False.elim left
  | _ => trivial

/-- `Eval` assigns at most one output at each input, on all code. -/
@[trust_claim] theorem Eval.functional {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty} {code : Syntax.Core.Code context grade ty}
    {γ : Syntax.Core.Env Carrier.Base.base context} {left right : Measure result.space}
    (leftEval : Eval code environment result γ left)
    (rightEval : Eval code environment result γ right) : left = right :=
  Eval.functional_at code leftEval rightEval

/-- At each input there is at most one denotation. -/
@[trust_claim] instance Den.subsingleton {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {code : Syntax.Core.Code context grade ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {γ : Syntax.Core.Env Carrier.Base.base context} :
    Subsingleton (Den code environment result γ) :=
  ⟨fun left right => Subtype.ext (Eval.functional left.2 right.2)⟩

end RePPL.Ch.Meaning.Reading.Pointwise
