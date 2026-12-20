module

import RePPL.Ch.Syntax.EvalSimp
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Weighted.Cells.Superpose
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Measurable.Evidence
public import Probability.Measure.Space.SumProduct
meta import Trust.Claim

@[expose] public section

/-! # Case-split decomposition cells (`Sum-Int`, `Sum-D`)

Case analysis `Phrase.sumCases scrutinee first second` on a pure sum scrutinee
dispatches to the branch selected by the scrutinee:

- `casesIntegralAt` / `casesIntegral` (`Sum-Int`): evaluates the selected
  branch's exact integral scalar via `Phrase.valueSumCases`.
- `casesDensity` / `casesDensityValue` (`Sum-D`): evaluates the selected
  branch's density code or scalar against a common reference measure. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Cases

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Law.Continuous.Law

/-- Swap the two innermost variables of a context so a branch density code or
scalar can run inside a case split beneath the queried output binder. -/
def swapTopTwo {a b : Ty} {context : Ctx} : Renaming (a :: b :: context) (b :: a :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail rest) => .tail (.tail rest)

/-- `Phrase.valueSumCases` is pure whenever its scrutinee and both branches are. -/
theorem valueSumCases_pure {context : Ctx} {left right result : Ty}
    {scrutinee : Val context (.sum left right)}
    {first : Val (left :: context) result} {second : Val (right :: context) result}
    (scrutineePure : Core.Pure scrutinee) (firstPure : Core.Pure first)
    (secondPure : Core.Pure second) :
    Core.Pure (Phrase.valueSumCases scrutinee first second) := by
  have hs : Phrase.admitted scrutinee = true := scrutineePure
  have hf : Phrase.admitted first = true := firstPure
  have hg : Phrase.admitted second = true := secondPure
  simp [Core.Pure, Phrase.admitted, hs, hf, hg]

/-- Case-split scalar: evaluates `first` or `second` according to `scrutinee`. -/
def scalarCases {context : Ctx} {left right : Ty}
    (scrutinee : Val context (.sum left right)) (pure : Core.Pure scrutinee)
    (first : Scalar (left :: context)) (second : Scalar (right :: context)) :
    Scalar context where
  value := Phrase.valueSumCases scrutinee first.value second.value
  executable := valueSumCases_pure pure first.executable second.executable

private theorem scalarCases_eval {context : Ctx} {left right : Ty}
    (scrutinee : Val context (.sum left right)) (pure : Core.Pure scrutinee)
    (first : Scalar (left :: context)) (second : Scalar (right :: context))
    (input : (Space.Types.environment context).Carrier) :
    (scalarCases scrutinee pure first second).eval input =
      match Safe.Meaning.meaning scrutinee (Safe.of_pure pure Measure.Set.univ) input with
      | .inl payload => first.eval (payload, input)
      | .inr payload => second.eval (payload, input) := by
  change Safe.Meaning.meaning (Phrase.valueSumCases scrutinee first.value second.value)
      (scalarCases scrutinee pure first second).safe input = _
  rw [Safe.Values.valueSumCases_apply scrutinee first.value second.value
      (scalarCases scrutinee pure first second).safe
      (Safe.of_pure pure Measure.Set.univ) first.safe second.safe input,
    Space.Operations.sumCases_apply]
  rfl

/-- Sum-Int at any encoding: the exact integral of `f` under `sumCases` selects
the integral scalar of the active branch. -/
@[macro_inline, trust_claim] def casesIntegralAt {context : Ctx} {grade : Grade}
    {left right ty : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {f : (Space.Types.space ty).Carrier → ENNReal}
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : IntegralAnswer (Weighted.Law.extendEncoding left encode) first f)
    (secondAnswer : IntegralAnswer (Weighted.Law.extendEncoding right encode) second f) :
    IntegralAnswer encode (.sumCases scrutinee first second) f :=
  let exhibit : Scalar context := scalarCases scrutinee pure firstAnswer.exhibit secondAnswer.exhibit
  ⟨exhibit, by
    obtain ⟨_, _, ⟨firstSafe, rfl⟩, firstSat, firstReal⟩ := firstAnswer.holds
    obtain ⟨_, _, ⟨secondSafe, rfl⟩, secondSat, secondReal⟩ := secondAnswer.holds
    have scrutineeSafe : Safe scrutinee Measure.Set.univ := Safe.of_pure pure Measure.Set.univ
    have safe : Safe (.sumCases scrutinee first second) Measure.Set.univ :=
      Safe.sumCases scrutineeSafe
        (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
        (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)
    refine ⟨_, fun x => ENNReal.finite (exhibit.eval (encode x)),
      Core.Law.lawDenotation _ safe, fun x => ?_, fun _ => rfl⟩
    change Measure.lintegral
      (Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning (.sumCases scrutinee first second) safe (encode x))).val f =
      ENNReal.finite (exhibit.eval (encode x))
    dsimp only [exhibit]
    rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutineeSafe firstSafe
        secondSafe (encode x),
      Space.Operations.sumCases_apply,
      scalarCases_eval scrutinee pure firstAnswer.exhibit secondAnswer.exhibit (encode x)]
    cases hs : Safe.Meaning.meaning scrutinee scrutineeSafe (encode x) with
    | inl payload =>
        exact (firstSat (payload, x)).trans (firstReal (payload, x)).symm
    | inr payload =>
        exact (secondSat (payload, x)).trans (secondReal (payload, x)).symm⟩

/-- Sum-Int for encoded first-order parameters (`Mass` and `Integral`). -/
@[macro_inline, trust_claim] def casesIntegral {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {left right ty : Ty}
    {environment : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding source environment}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {f : (Space.Types.space ty).Carrier → ENNReal}
    (leftType : FirstOrder left := by first | assumption | first_order)
    (rightType : FirstOrder right := by first | assumption | first_order)
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : Exact.Encoded.IntegralAnswer (Measure.Space.product source leftType.space)
      (FirstOrderContext.cons leftType environment) first f
      (Exact.Encoded.Encoding.extend leftType (inner := encoding)))
    (secondAnswer : Exact.Encoded.IntegralAnswer (Measure.Space.product source rightType.space)
      (FirstOrderContext.cons rightType environment) second f
      (Exact.Encoded.Encoding.extend rightType (inner := encoding))) :
    Exact.Encoded.IntegralAnswer source environment (.sumCases scrutinee first second) f
      encoding :=
  casesIntegralAt pure
    (Superpose.reencodeIntegral firstAnswer (Weighted.Law.extend_covers leftType encoding))
    (Superpose.reencodeIntegral secondAnswer (Weighted.Law.extend_covers rightType encoding))

private theorem casesDensity_measurable {α : Type} {source : Measure.Space α}
    {context : Ctx} {left right ty : Ty} {environment : FirstOrderContext context}
    (leftType : FirstOrder left) (rightType : FirstOrder right) (result : FirstOrder ty)
    (encoding : Exact.Encoded.Encoding source environment)
    (scrutinee : Val context (.sum left right)) (pure : Core.Pure scrutinee)
    {firstDensity : (α × left.denote base) → ty.denote base → ENNReal}
    {secondDensity : (α × right.denote base) → ty.denote base → ENNReal}
    (firstMeas : ENNRealMeasurable
      (Measure.Space.product (Measure.Space.product source leftType.space) result.space)
      (fun pair => firstDensity pair.1 pair.2))
    (secondMeas : ENNRealMeasurable
      (Measure.Space.product (Measure.Space.product source rightType.space) result.space)
      (fun pair => secondDensity pair.1 pair.2)) :
    ENNRealMeasurable (Measure.Space.product source result.space) (fun pair =>
      match scrutinee.eval base pure (encoding.encode pair.1) with
      | .inl a => firstDensity (pair.1, a) pair.2
      | .inr b => secondDensity (pair.1, b) pair.2) := by
  have scrutMeas : Measure.MeasurableMap source (Measure.Space.sum leftType.space rightType.space)
      (fun p => scrutinee.eval base pure (encoding.encode p)) :=
    Measure.MeasurableMap.comp
      (Ch.Meaning.Measurable.Evidence.valueMeasurable environment (.sum leftType rightType)
        scrutinee pure)
      encoding.measurable
  let dispatch : (α × ty.denote base) →
      ((α × left.denote base) × ty.denote base) ⊕ ((α × right.denote base) × ty.denote base) :=
    fun pair =>
      match scrutinee.eval base pure (encoding.encode pair.1) with
      | .inl a => .inl ((pair.1, a), pair.2)
      | .inr b => .inr ((pair.1, b), pair.2)
  have pairMap : Measure.MeasurableMap (Measure.Space.product source result.space)
      (Measure.Space.product
        (Measure.Space.sum leftType.space rightType.space)
        (Measure.Space.product source result.space))
      (fun pair => (scrutinee.eval base pure (encoding.encode pair.1), pair)) :=
    Measure.Space.pair_measurable
      (Measure.MeasurableMap.comp scrutMeas (Measure.Space.first_measurable source result.space))
      (Measure.MeasurableMap.identity _)
  have copairMap : Measure.MeasurableMap
      (Measure.Space.sum
        (Measure.Space.product leftType.space (Measure.Space.product source result.space))
        (Measure.Space.product rightType.space (Measure.Space.product source result.space)))
      (Measure.Space.sum
        (Measure.Space.product (Measure.Space.product source leftType.space) result.space)
        (Measure.Space.product (Measure.Space.product source rightType.space) result.space))
      (fun s => match s with
        | .inl (a, (p, y)) => .inl ((p, a), y)
        | .inr (b, (p, y)) => .inr ((p, b), y)) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · exact (Measure.Space.pair_measurable
        (Measure.Space.pair_measurable
          (Measure.MeasurableMap.comp (Measure.Space.first_measurable source result.space)
            (Measure.Space.second_measurable leftType.space _))
          (Measure.Space.first_measurable leftType.space _))
        (Measure.MeasurableMap.comp (Measure.Space.second_measurable source result.space)
          (Measure.Space.second_measurable leftType.space _))) hs.1
    · exact (Measure.Space.pair_measurable
        (Measure.Space.pair_measurable
          (Measure.MeasurableMap.comp (Measure.Space.first_measurable source result.space)
            (Measure.Space.second_measurable rightType.space _))
          (Measure.Space.first_measurable rightType.space _))
        (Measure.MeasurableMap.comp (Measure.Space.second_measurable source result.space)
          (Measure.Space.second_measurable rightType.space _))) hs.2
  have distMap : Measure.MeasurableMap
      (Measure.Space.product
        (Measure.Space.sum leftType.space rightType.space)
        (Measure.Space.product source result.space))
      (Measure.Space.sum
        (Measure.Space.product leftType.space (Measure.Space.product source result.space))
        (Measure.Space.product rightType.space (Measure.Space.product source result.space)))
      (fun p => Sum.elim (fun a => .inl (a, p.2)) (fun b => .inr (b, p.2)) p.1) :=
    Measure.Space.distribute_sum_measurable leftType.space rightType.space
      (Measure.Space.product source result.space)
  have dispatchMeas : Measure.MeasurableMap (Measure.Space.product source result.space)
      (Measure.Space.sum
        (Measure.Space.product (Measure.Space.product source leftType.space) result.space)
        (Measure.Space.product (Measure.Space.product source rightType.space) result.space))
      dispatch := by
    have composed : Measure.MeasurableMap (Measure.Space.product source result.space)
        (Measure.Space.sum
          (Measure.Space.product (Measure.Space.product source leftType.space) result.space)
          (Measure.Space.product (Measure.Space.product source rightType.space) result.space))
        (fun pair =>
          match Sum.elim (fun a => Sum.inl (a, pair)) (fun b => Sum.inr (b, pair))
            (scrutinee.eval base pure (encoding.encode pair.1)) with
          | .inl (a, (p, y)) => Sum.inl ((p, a), y)
          | .inr (b, (p, y)) => Sum.inr ((p, b), y)) :=
      Measure.MeasurableMap.comp copairMap (Measure.MeasurableMap.comp distMap pairMap)
    have compEq : (fun pair =>
        match Sum.elim (fun a => Sum.inl (a, pair)) (fun b => Sum.inr (b, pair))
          (scrutinee.eval base pure (encoding.encode pair.1)) with
        | .inl (a, (p, y)) => Sum.inl ((p, a), y)
        | .inr (b, (p, y)) => Sum.inr ((p, b), y)) = dispatch := by
      funext pair
      dsimp only [dispatch]
      cases scrutinee.eval base pure (encoding.encode pair.1) <;> rfl
    intro set hSet
    have hEq : Set.preimage dispatch set =
        Set.preimage (fun pair =>
          match Sum.elim (fun a => Sum.inl (a, pair)) (fun b => Sum.inr (b, pair))
            (scrutinee.eval base pure (encoding.encode pair.1)) with
          | .inl (a, (p, y)) => Sum.inl ((p, a), y)
          | .inr (b, (p, y)) => Sum.inr ((p, b), y)) set :=
      congrArg (fun f => Set.preimage f set) compEq.symm
    rw [hEq]
    exact composed hSet
  have copairDensity : ENNRealMeasurable
      (Measure.Space.sum
        (Measure.Space.product (Measure.Space.product source leftType.space) result.space)
        (Measure.Space.product (Measure.Space.product source rightType.space) result.space))
      (Sum.elim (fun pair => firstDensity pair.1 pair.2) (fun pair => secondDensity pair.1 pair.2)) :=
    ENNRealMeasurable.of_measurableMap fun {s} hs => ⟨firstMeas.measurableMap hs, secondMeas.measurableMap hs⟩
  have fnEq : (fun pair =>
      Sum.elim (fun p => firstDensity p.1 p.2) (fun p => secondDensity p.1 p.2) (dispatch pair)) =
      (fun pair => match scrutinee.eval base pure (encoding.encode pair.1) with
        | .inl a => firstDensity (pair.1, a) pair.2
        | .inr b => secondDensity (pair.1, b) pair.2) := by
    funext pair
    dsimp only [dispatch]
    cases scrutinee.eval base pure (encoding.encode pair.1) <;> rfl
  rw [← fnEq]
  exact copairDensity.comp dispatchMeas

private theorem eval_weaken_env {context : Ctx} {ty : Ty} (v : ty.denote base)
    (ρ : Env base context) :
    Renaming.eval base (Renaming.weaken (context := context) ty) (v, ρ) = ρ := by
  induction context with
  | nil => cases ρ; rfl
  | cons head tail ih =>
      rcases ρ with ⟨u, rest⟩
      exact Prod.ext rfl (ih rest)

private theorem eval_swapTopTwo_env {context : Ctx} {a b : Ty}
    (x : b.denote base) (y : a.denote base) (ρ : Env base context) :
    Renaming.eval base (swapTopTwo (a := a) (b := b) (context := context)) (x, y, ρ) =
      (y, x, ρ) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  induction context with
  | nil => cases ρ; rfl
  | cons head tail ih =>
      rcases ρ with ⟨u, rest⟩
      exact Prod.ext rfl (ih rest)

private theorem rename_swapTopTwo_kernel {context : Ctx} {a b resultTy : Ty} {grade : Grade}
    {environment : FirstOrderContext context}
    (aType : FirstOrder a) (bType : FirstOrder b) (resType : FirstOrder resultTy)
    {code : Code (a :: b :: context) grade resultTy}
    (interp : FirstOrderInterpretation
      (FirstOrderContext.cons aType (FirstOrderContext.cons bType environment)) resType code)
    (renInterp : FirstOrderInterpretation
      (FirstOrderContext.cons bType (FirstOrderContext.cons aType environment)) resType
      (code.rename swapTopTwo))
    (x : b.denote base) (y : a.denote base) (ρ : Env base context) :
    renInterp.kernel (x, y, ρ) = interp.kernel (y, x, ρ) := by
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  congr 1
  refine Safe.Meaning.rename_at code interp.safe swapTopTwo renInterp.safe _ _ ?_
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail rest =>
      cases rest with
      | head => rfl
      | tail inner => rfl

/-- Sum-D (code delivery): a case split's density against a common reference
measure dispatches to the active branch's density code. -/
@[macro_inline, trust_claim] def casesDensity {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {left right ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Exact.Encoded.Encoding source environment}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {reference : Kernel source result.space}
    (leftType : FirstOrder left := by first | assumption | first_order)
    (rightType : FirstOrder right := by first | assumption | first_order)
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source leftType.space)
      (FirstOrderContext.cons leftType environment) result grade first
      (reference.precomp Prod.fst (Measure.Space.first_measurable source leftType.space))
      (Exact.Encoded.Encoding.extend leftType (inner := encoding)))
    (secondAnswer : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source rightType.space)
      (FirstOrderContext.cons rightType environment) result grade second
      (reference.precomp Prod.fst (Measure.Space.first_measurable source rightType.space))
      (Exact.Encoded.Encoding.extend rightType (inner := encoding))) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result grade
      (.sumCases scrutinee first second) reference encoding :=
  let exhibit : Code (ty :: context) .prob (.real .nonneg) :=
    Code.sumCases (scrutinee.rename (Renaming.weaken ty))
      (firstAnswer.exhibit.rename swapTopTwo)
      (secondAnswer.exhibit.rename swapTopTwo)
  ⟨exhibit, by
    let firstMeaning := Exact.Plan.law_meaning firstAnswer
    have firstLawAt := (Core.Request.pullback_sat _ _ _ _).mp firstAnswer.satisfaction
    rw [Exact.Plan.law_target_reading firstAnswer firstMeaning] at firstLawAt
    obtain ⟨firstMeas, firstRec⟩ := firstLawAt
    obtain ⟨firstWeight, firstCodeReal, firstWeightEq⟩ := firstAnswer.realization
    obtain ⟨firstCodeInterp, firstCodeLaw⟩ := firstCodeReal
    let secondMeaning := Exact.Plan.law_meaning secondAnswer
    have secondLawAt := (Core.Request.pullback_sat _ _ _ _).mp secondAnswer.satisfaction
    rw [Exact.Plan.law_target_reading secondAnswer secondMeaning] at secondLawAt
    obtain ⟨secondMeas, secondRec⟩ := secondLawAt
    obtain ⟨secondWeight, secondCodeReal, secondWeightEq⟩ := secondAnswer.realization
    obtain ⟨secondCodeInterp, secondCodeLaw⟩ := secondCodeReal
    let casesMeaning : FirstOrderInterpretation environment result (.sumCases scrutinee first second) :=
      FirstOrderInterpretation.sumCases leftType rightType pure firstMeaning secondMeaning
    let witness : α → ty.denote base → ENNReal := fun parameter y =>
      match scrutinee.eval base pure (encoding.encode parameter) with
      | .inl a => firstAnswer.witness (parameter, a) y
      | .inr b => secondAnswer.witness (parameter, b) y
    have witnessMeas : ENNRealMeasurable (Measure.Space.product source result.space)
        (fun pair => witness pair.1 pair.2) :=
      casesDensity_measurable leftType rightType result encoding scrutinee pure firstMeas secondMeas
    apply Exact.Plan.law_view_of casesMeaning
    refine ⟨witness, ⟨witnessMeas, fun parameter => ?_⟩, ?_⟩
    · rw [Kernel.precomp_apply,
        FirstOrderInterpretation.kernel_sumCases_apply leftType rightType casesMeaning
          firstMeaning secondMeaning pure (encoding.encode parameter)]
      dsimp only [witness]
      cases hs : scrutinee.eval base pure (encoding.encode parameter) with
      | inl a => exact firstRec (parameter, a)
      | inr b => exact secondRec (parameter, b)
    · have scrutWeakPure : Core.Pure (scrutinee.rename (Renaming.weaken ty)) :=
        (Phrase.admitted_rename scrutinee _).trans pure
      let firstRenInterp : FirstOrderInterpretation
          (FirstOrderContext.cons leftType (FirstOrderContext.cons result environment))
          (.real .nonneg) (firstAnswer.exhibit.rename swapTopTwo) :=
        ⟨Safe.rename firstAnswer.exhibit swapTopTwo firstCodeInterp.safe⟩
      let secondRenInterp : FirstOrderInterpretation
          (FirstOrderContext.cons rightType (FirstOrderContext.cons result environment))
          (.real .nonneg) (secondAnswer.exhibit.rename swapTopTwo) :=
        ⟨Safe.rename secondAnswer.exhibit swapTopTwo secondCodeInterp.safe⟩
      let exInterp : FirstOrderInterpretation (FirstOrderContext.cons result environment)
          (.real .nonneg) exhibit :=
        FirstOrderInterpretation.sumCases leftType rightType scrutWeakPure
          firstRenInterp secondRenInterp
      let combinedWeight : α × ty.denote base → NNReal := fun pair =>
        match scrutinee.eval base pure (encoding.encode pair.1) with
        | .inl a => firstWeight ((pair.1, a), pair.2)
        | .inr b => secondWeight ((pair.1, b), pair.2)
      refine ⟨combinedWeight, ⟨exInterp, fun pair => ?_⟩, fun parameter point => ?_⟩
      · rw [FirstOrderInterpretation.kernel_sumCases_apply leftType rightType exInterp
          firstRenInterp secondRenInterp scrutWeakPure
          (Exact.Deterministic.densityEncode encoding.encode pair)]
        have scrutWeakEval : (scrutinee.rename (Renaming.weaken ty)).eval base scrutWeakPure
            (pair.2, encoding.encode pair.1) =
            scrutinee.eval base pure (encoding.encode pair.1) := by
          simp only [Phrase.eval_rename, JDen.comap, eval_weaken_env]
        dsimp only [Exact.Deterministic.densityEncode, combinedWeight]
        rw [scrutWeakEval]
        cases hs : scrutinee.eval base pure (encoding.encode pair.1) with
        | inl a =>
            dsimp only [Sum.elim]
            rw [rename_swapTopTwo_kernel (environment := environment) result leftType (.real .nonneg)
              firstCodeInterp firstRenInterp]
            exact firstCodeLaw ((pair.1, a), pair.2)
        | inr b =>
            dsimp only [Sum.elim]
            rw [rename_swapTopTwo_kernel (environment := environment) result rightType (.real .nonneg)
              secondCodeInterp secondRenInterp]
            exact secondCodeLaw ((pair.1, b), pair.2)
      · dsimp only [combinedWeight, witness]
        cases hs : scrutinee.eval base pure (encoding.encode parameter) with
        | inl a => exact firstWeightEq (parameter, a) point
        | inr b => exact secondWeightEq (parameter, b) point⟩

/-- Sum-D (scalar delivery): a case split's density scalar against a common
reference measure dispatches via `Phrase.valueSumCases`. -/
@[macro_inline, trust_claim] def casesDensityValue {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {left right ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Exact.Encoded.Encoding source environment}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {reference : Kernel source result.space}
    (leftType : FirstOrder left := by first | assumption | first_order)
    (rightType : FirstOrder right := by first | assumption | first_order)
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : Exact.Encoded.ChurchDensityAnswer
      (Measure.Space.product source leftType.space)
      (FirstOrderContext.cons leftType environment) result grade first
      (reference.precomp Prod.fst (Measure.Space.first_measurable source leftType.space))
      (Exact.Encoded.Encoding.extend leftType (inner := encoding)))
    (secondAnswer : Exact.Encoded.ChurchDensityAnswer
      (Measure.Space.product source rightType.space)
      (FirstOrderContext.cons rightType environment) result grade second
      (reference.precomp Prod.fst (Measure.Space.first_measurable source rightType.space))
      (Exact.Encoded.Encoding.extend rightType (inner := encoding))) :
    Exact.Encoded.ChurchDensityAnswer source environment result grade
      (.sumCases scrutinee first second) reference encoding :=
  let scrutWeakPure : Core.Pure (scrutinee.rename (Renaming.weaken ty)) :=
    (Phrase.admitted_rename scrutinee _).trans pure
  let firstWeakPure : Core.Pure (firstAnswer.exhibit.value.rename swapTopTwo) :=
    (Phrase.admitted_rename firstAnswer.exhibit.value swapTopTwo).trans
      firstAnswer.exhibit.evidence.pure
  let secondWeakPure : Core.Pure (secondAnswer.exhibit.value.rename swapTopTwo) :=
    (Phrase.admitted_rename secondAnswer.exhibit.value swapTopTwo).trans
      secondAnswer.exhibit.evidence.pure
  let exVal : Val (ty :: context) (.real .nonneg) :=
    Phrase.valueSumCases (scrutinee.rename (Renaming.weaken ty))
      (firstAnswer.exhibit.value.rename swapTopTwo)
      (secondAnswer.exhibit.value.rename swapTopTwo)
  let exPure : Core.Pure exVal := valueSumCases_pure scrutWeakPure firstWeakPure secondWeakPure
  let exhibit : Exact.Plan.ChurchValue (FirstOrderContext.cons result environment)
      (.real .nonneg) :=
    ⟨exVal, ⟨exPure, Ch.Meaning.Measurable.Evidence.valueMeasurable
      (FirstOrderContext.cons result environment) (.real .nonneg) exVal exPure⟩⟩
  ⟨exhibit, by
    let firstMeaning := Exact.Plan.law_meaning firstAnswer
    have firstLawAt := (Core.Request.pullback_sat _ _ _ _).mp firstAnswer.satisfaction
    rw [Exact.Plan.law_target_reading firstAnswer firstMeaning] at firstLawAt
    obtain ⟨firstMeas, firstRec⟩ := firstLawAt
    let secondMeaning := Exact.Plan.law_meaning secondAnswer
    have secondLawAt := (Core.Request.pullback_sat _ _ _ _).mp secondAnswer.satisfaction
    rw [Exact.Plan.law_target_reading secondAnswer secondMeaning] at secondLawAt
    obtain ⟨secondMeas, secondRec⟩ := secondLawAt
    let casesMeaning : FirstOrderInterpretation environment result (.sumCases scrutinee first second) :=
      FirstOrderInterpretation.sumCases leftType rightType pure firstMeaning secondMeaning
    let witness : α → ty.denote base → ENNReal := fun parameter y =>
      match scrutinee.eval base pure (encoding.encode parameter) with
      | .inl a => firstAnswer.witness (parameter, a) y
      | .inr b => secondAnswer.witness (parameter, b) y
    have witnessMeas : ENNRealMeasurable (Measure.Space.product source result.space)
        (fun pair => witness pair.1 pair.2) :=
      casesDensity_measurable leftType rightType result encoding scrutinee pure firstMeas secondMeas
    apply Exact.Plan.law_view_of casesMeaning
    refine ⟨witness, ⟨witnessMeas, fun parameter => ?_⟩, ?_⟩
    · rw [Kernel.precomp_apply,
        FirstOrderInterpretation.kernel_sumCases_apply leftType rightType casesMeaning
          firstMeaning secondMeaning pure (encoding.encode parameter)]
      dsimp only [witness]
      cases hs : scrutinee.eval base pure (encoding.encode parameter) with
      | inl a => exact firstRec (parameter, a)
      | inr b => exact secondRec (parameter, b)
    · intro parameter point
      change ENNReal.finite (exVal.eval base exPure (point, encoding.encode parameter)) =
        witness parameter point
      dsimp only [exVal, witness]
      simp only [phrase_eval]
      have scrutWeakEval : (scrutinee.rename (Renaming.weaken ty)).eval base scrutWeakPure
          (point, encoding.encode parameter) =
          scrutinee.eval base pure (encoding.encode parameter) := by
        simp only [Phrase.eval_rename, JDen.comap, eval_weaken_env]
      rw [scrutWeakEval]
      cases hs : scrutinee.eval base pure (encoding.encode parameter) with
      | inl a =>
          dsimp only
          have hEval : (firstAnswer.exhibit.value.rename swapTopTwo).eval base firstWeakPure
              (a, point, encoding.encode parameter) =
              firstAnswer.exhibit.value.eval base firstAnswer.exhibit.evidence.pure
                (point, a, encoding.encode parameter) := by
            simp only [Phrase.eval_rename, JDen.comap, eval_swapTopTwo_env]
          rw [hEval]
          exact firstAnswer.realization (parameter, a) point
      | inr b =>
          dsimp only
          have hEval : (secondAnswer.exhibit.value.rename swapTopTwo).eval base secondWeakPure
              (b, point, encoding.encode parameter) =
              secondAnswer.exhibit.value.eval base secondAnswer.exhibit.evidence.pure
                (point, b, encoding.encode parameter) := by
            simp only [Phrase.eval_rename, JDen.comap, eval_swapTopTwo_env]
          rw [hEval]
          exact secondAnswer.realization (parameter, b) point⟩

attribute [decompose sumCases integral] casesIntegral
attribute [decompose sumCases integral (rank := 900)] casesIntegralAt
attribute [decompose sumCases density] casesDensity
attribute [decompose sumCases density (rank := 950)] casesDensityValue

section LawDensity

private noncomputable def casesWeight {context : Ctx} {left right ty : Ty} {X : Core.Law.QSpace}
    (encode : Hom X (Space.Types.environment context))
    (scrutinee : Val context (.sum left right)) (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstWeight : Hom (QuasiBorel.Space.product (Space.Types.space ty)
      (QuasiBorel.Space.product (Space.Types.space left) X)) SFinite.weightSpace)
    (secondWeight : Hom (QuasiBorel.Space.product (Space.Types.space ty)
      (QuasiBorel.Space.product (Space.Types.space right) X)) SFinite.weightSpace) :
    Hom (QuasiBorel.Space.product (Space.Types.space ty) X) SFinite.weightSpace :=
  let leftBody : Hom (QuasiBorel.Space.product (Space.Types.space left)
      (QuasiBorel.Space.product (Space.Types.space ty) X)) SFinite.weightSpace :=
    Hom.comp firstWeight
      (QuasiBorel.Space.pair
        (Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _))))
  let rightBody : Hom (QuasiBorel.Space.product (Space.Types.space right)
      (QuasiBorel.Space.product (Space.Types.space ty) X)) SFinite.weightSpace :=
    Hom.comp secondWeight
      (QuasiBorel.Space.pair
        (Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _))))
  let scrutHom : Hom (QuasiBorel.Space.product (Space.Types.space ty) X)
      (Space.Types.space (.sum left right)) :=
    Hom.comp (Safe.Meaning.meaning scrutinee scrutineeSafe)
      (Hom.comp encode (QuasiBorel.Space.second _ _))
  Hom.comp
    (QuasiBorel.Space.uncurry
      (QuasiBorel.Space.copair (QuasiBorel.Space.curry leftBody) (QuasiBorel.Space.curry rightBody)))
    (QuasiBorel.Space.pair scrutHom (Hom.identity _))

private theorem casesWeight_apply {context : Ctx} {left right ty : Ty} {X : Core.Law.QSpace}
    (encode : Hom X (Space.Types.environment context))
    (scrutinee : Val context (.sum left right)) (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstWeight : Hom (QuasiBorel.Space.product (Space.Types.space ty)
      (QuasiBorel.Space.product (Space.Types.space left) X)) SFinite.weightSpace)
    (secondWeight : Hom (QuasiBorel.Space.product (Space.Types.space ty)
      (QuasiBorel.Space.product (Space.Types.space right) X)) SFinite.weightSpace)
    (y : (Space.Types.space ty).Carrier) (x : X.Carrier) :
    casesWeight encode scrutinee scrutineeSafe firstWeight secondWeight (y, x) =
      match Safe.Meaning.meaning scrutinee scrutineeSafe (encode x) with
      | .inl a => firstWeight (y, a, x)
      | .inr b => secondWeight (y, b, x) := by
  have hApply : ∀ s : (Space.Types.space (.sum left right)).Carrier,
      QuasiBorel.Space.uncurry
        (QuasiBorel.Space.copair
          (QuasiBorel.Space.curry
            (Hom.comp firstWeight
              (QuasiBorel.Space.pair
                (Hom.comp (QuasiBorel.Space.first (Space.Types.space ty) X)
                  (QuasiBorel.Space.second (Space.Types.space left)
                    (QuasiBorel.Space.product (Space.Types.space ty) X)))
                (QuasiBorel.Space.pair
                  (QuasiBorel.Space.first (Space.Types.space left)
                    (QuasiBorel.Space.product (Space.Types.space ty) X))
                  (Hom.comp (QuasiBorel.Space.second (Space.Types.space ty) X)
                    (QuasiBorel.Space.second (Space.Types.space left)
                      (QuasiBorel.Space.product (Space.Types.space ty) X)))))))
          (QuasiBorel.Space.curry
            (Hom.comp secondWeight
              (QuasiBorel.Space.pair
                (Hom.comp (QuasiBorel.Space.first (Space.Types.space ty) X)
                  (QuasiBorel.Space.second (Space.Types.space right)
                    (QuasiBorel.Space.product (Space.Types.space ty) X)))
                (QuasiBorel.Space.pair
                  (QuasiBorel.Space.first (Space.Types.space right)
                    (QuasiBorel.Space.product (Space.Types.space ty) X))
                  (Hom.comp (QuasiBorel.Space.second (Space.Types.space ty) X)
                    (QuasiBorel.Space.second (Space.Types.space right)
                      (QuasiBorel.Space.product (Space.Types.space ty) X))))))))
        (s, (y, x)) =
      match s with
      | .inl a => firstWeight (y, a, x)
      | .inr b => secondWeight (y, b, x) := by
    intro s
    cases s <;> rfl
  exact hApply (Safe.Meaning.meaning scrutinee scrutineeSafe (encode x))

private theorem swapTopTwo_lookup {context : Ctx} {a b : Ty}
    (x : (Space.Types.space b).Carrier) (y : (Space.Types.space a).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (a :: b :: context) ty),
      Space.Types.lookup (swapTopTwo boundVar) ((x, y, input) : (Space.Types.environment (b :: a :: context)).Carrier) =
        Space.Types.lookup boundVar ((y, x, input) : (Space.Types.environment (a :: b :: context)).Carrier)
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail _) => rfl

/-- Sum-D at arbitrary QBS encoding and arbitrary branch/result types (scalar delivery). -/
@[macro_inline, algorithm, trust_claim] def casesDensityAt {context : Ctx} {grade : Grade}
    {left right ty : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {reference : X.Carrier → SFinite.Law (Space.Types.space ty)}
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding left encode) ty
        (fun pair => reference pair.2))
      first)
    (secondAnswer : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding right encode) ty
        (fun pair => reference pair.2))
      second) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference)
      (.sumCases scrutinee first second) :=
  let scrutWeakPure : Core.Pure (scrutinee.rename (Renaming.weaken ty)) :=
    (Phrase.admitted_rename scrutinee _).trans pure
  let firstWeakPure : Core.Pure (firstAnswer.exhibit.value.rename swapTopTwo) :=
    (Phrase.admitted_rename firstAnswer.exhibit.value swapTopTwo).trans
      firstAnswer.exhibit.executable
  let secondWeakPure : Core.Pure (secondAnswer.exhibit.value.rename swapTopTwo) :=
    (Phrase.admitted_rename secondAnswer.exhibit.value swapTopTwo).trans
      secondAnswer.exhibit.executable
  let exhibit : Scalar (ty :: context) :=
    ⟨Phrase.valueSumCases (scrutinee.rename (Renaming.weaken ty))
      (firstAnswer.exhibit.value.rename swapTopTwo)
      (secondAnswer.exhibit.value.rename swapTopTwo),
      valueSumCases_pure scrutWeakPure firstWeakPure secondWeakPure⟩
  ⟨exhibit, by
    obtain ⟨_, firstWeight, ⟨firstSafe, rfl⟩, firstSat, firstReal⟩ := firstAnswer.holds
    obtain ⟨_, secondWeight, ⟨secondSafe, rfl⟩, secondSat, secondReal⟩ := secondAnswer.holds
    let firstW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space left) X)) SFinite.weightSpace := firstWeight
    let secondW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space right) X)) SFinite.weightSpace := secondWeight
    have scrutSafe : Safe scrutinee Measure.Set.univ := Safe.of_pure pure Measure.Set.univ
    have safe : Safe (.sumCases scrutinee first second) Measure.Set.univ :=
      Safe.sumCases scrutSafe
        (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
        (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)
    refine ⟨_, casesWeight encode scrutinee scrutSafe firstW secondW,
      Core.Law.lawDenotation _ safe, fun x => ?_, fun x y => ?_⟩
    · change Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning (.sumCases scrutinee first second) safe (encode x)) = _
      rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutSafe firstSafe
          secondSafe (encode x), Space.Operations.sumCases_apply]
      have hSec : Density.Law.sectionWeight
            (casesWeight encode scrutinee scrutSafe firstW secondW) x =
          match Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
          | .inl a => Density.Law.sectionWeight firstW (a, x)
          | .inr b => Density.Law.sectionWeight secondW (b, x) := by
        apply Hom.ext
        intro y
        change casesWeight encode scrutinee scrutSafe firstW secondW (y, x) = _
        rw [casesWeight_apply]
        cases Safe.Meaning.meaning scrutinee scrutSafe (encode x) <;> rfl
      rw [hSec]
      cases hs : Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
      | inl a => exact firstSat (a, x)
      | inr b => exact secondSat (b, x)
    · rw [casesWeight_apply]
      have scrutWeakSafe : Safe (scrutinee.rename (Renaming.weaken ty)) Measure.Set.univ :=
        Safe.rename scrutinee (Renaming.weaken ty) scrutSafe
      have firstRenSafe : Safe (firstAnswer.exhibit.value.rename swapTopTwo) Measure.Set.univ :=
        Safe.rename firstAnswer.exhibit.value swapTopTwo firstAnswer.exhibit.safe
      have secondRenSafe : Safe (secondAnswer.exhibit.value.rename swapTopTwo) Measure.Set.univ :=
        Safe.rename secondAnswer.exhibit.value swapTopTwo secondAnswer.exhibit.safe
      change ENNReal.finite (Safe.Meaning.meaning exhibit.value exhibit.safe (y, encode x)) = _
      dsimp only [exhibit]
      rw [Safe.Values.valueSumCases_apply _ _ _ exhibit.safe scrutWeakSafe firstRenSafe
          secondRenSafe (y, encode x),
        Space.Operations.sumCases_apply,
        Safe.Meaning.rename_at scrutinee scrutSafe (Renaming.weaken ty) scrutWeakSafe
          (y, encode x) (encode x) (fun _ => rfl)]
      cases hs : Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
      | inl a =>
          dsimp only
          rw [Safe.Meaning.rename_at firstAnswer.exhibit.value firstAnswer.exhibit.safe swapTopTwo
            firstRenSafe (a, y, encode x) (y, a, encode x) (swapTopTwo_lookup a y (encode x))]
          exact firstReal (a, x) y
      | inr b =>
          dsimp only
          rw [Safe.Meaning.rename_at secondAnswer.exhibit.value secondAnswer.exhibit.safe swapTopTwo
            secondRenSafe (b, y, encode x) (y, b, encode x) (swapTopTwo_lookup b y (encode x))]
          exact secondReal (b, x) y⟩

/-- Sum-D at arbitrary QBS encoding and arbitrary branch/result types (code delivery). -/
@[macro_inline, algorithm, trust_claim] def casesDensityCodeAt {context : Ctx} {grade : Grade}
    {left right ty : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {reference : X.Carrier → SFinite.Law (Space.Types.space ty)}
    (pure : Core.Pure scrutinee := by rfl)
    (firstAnswer : Core.Law.LawAnswer
      (Density.Law.densityCodeAt (Weighted.Law.extendEncoding left encode) ty
        (fun pair => reference pair.2))
      first)
    (secondAnswer : Core.Law.LawAnswer
      (Density.Law.densityCodeAt (Weighted.Law.extendEncoding right encode) ty
        (fun pair => reference pair.2))
      second) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference)
      (.sumCases scrutinee first second) :=
  let exhibit : Code (ty :: context) .prob (.real .nonneg) :=
    Code.sumCases (scrutinee.rename (Renaming.weaken ty))
      (firstAnswer.exhibit.rename swapTopTwo)
      (secondAnswer.exhibit.rename swapTopTwo)
  ⟨exhibit, by
    obtain ⟨_, firstWeight, ⟨firstSafe, rfl⟩, firstSat, firstCodeSafe, firstReal⟩ := firstAnswer.holds
    obtain ⟨_, secondWeight, ⟨secondSafe, rfl⟩, secondSat, secondCodeSafe, secondReal⟩ :=
      secondAnswer.holds
    let firstW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space left) X)) SFinite.weightSpace := firstWeight
    let secondW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space right) X)) SFinite.weightSpace := secondWeight
    have scrutSafe : Safe scrutinee Measure.Set.univ := Safe.of_pure pure Measure.Set.univ
    have safe : Safe (.sumCases scrutinee first second) Measure.Set.univ :=
      Safe.sumCases scrutSafe
        (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
        (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)
    have scrutWeakSafe : Safe (scrutinee.rename (Renaming.weaken ty)) Measure.Set.univ :=
      Safe.rename scrutinee (Renaming.weaken ty) scrutSafe
    have firstRenSafe : Safe (firstAnswer.exhibit.rename swapTopTwo) Measure.Set.univ :=
      Safe.rename firstAnswer.exhibit swapTopTwo firstCodeSafe
    have secondRenSafe : Safe (secondAnswer.exhibit.rename swapTopTwo) Measure.Set.univ :=
      Safe.rename secondAnswer.exhibit swapTopTwo secondCodeSafe
    have exhibitSafe : Safe exhibit Measure.Set.univ :=
      Safe.sumCases scrutWeakSafe
        (Safe.safe_restrict _ (fun _ _ => trivial) firstRenSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) secondRenSafe)
    refine ⟨_, casesWeight encode scrutinee scrutSafe firstW secondW,
      Core.Law.lawDenotation _ safe, fun x => ?_, exhibitSafe, fun x y => ?_⟩
    · change Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning (.sumCases scrutinee first second) safe (encode x)) = _
      rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutSafe firstSafe
          secondSafe (encode x), Space.Operations.sumCases_apply]
      have hSec : Density.Law.sectionWeight
            (casesWeight encode scrutinee scrutSafe firstW secondW) x =
          match Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
          | .inl a => Density.Law.sectionWeight firstW (a, x)
          | .inr b => Density.Law.sectionWeight secondW (b, x) := by
        apply Hom.ext
        intro y
        change casesWeight encode scrutinee scrutSafe firstW secondW (y, x) = _
        rw [casesWeight_apply]
        cases Safe.Meaning.meaning scrutinee scrutSafe (encode x) <;> rfl
      rw [hSec]
      cases hs : Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
      | inl a => exact firstSat (a, x)
      | inr b => exact secondSat (b, x)
    · rw [casesWeight_apply]
      have hScrut : Safe.Meaning.meaning (scrutinee.rename (Renaming.weaken ty)) scrutWeakSafe
            (y, encode x) =
          Safe.Meaning.meaning scrutinee scrutSafe (encode x) :=
        Safe.Meaning.rename_at scrutinee scrutSafe (Renaming.weaken ty) scrutWeakSafe
          (y, encode x) (encode x) (fun _ => rfl)
      have hStep := Safe.Meaning.sumCases_everywhere (scrutinee.rename (Renaming.weaken ty))
        (firstAnswer.exhibit.rename swapTopTwo) (secondAnswer.exhibit.rename swapTopTwo)
        exhibitSafe scrutWeakSafe firstRenSafe secondRenSafe (y, encode x)
      rw [Space.Operations.sumCases_apply, hScrut] at hStep
      cases hs : Safe.Meaning.meaning scrutinee scrutSafe (encode x) with
      | inl a =>
          rw [hs] at hStep
          obtain ⟨w, hLaw, hFin⟩ := firstReal (a, x) y
          refine ⟨w, ?_, hFin⟩
          refine hStep.trans ?_
          exact (Safe.Meaning.rename_at firstAnswer.exhibit firstCodeSafe swapTopTwo firstRenSafe
            (a, y, encode x) (y, a, encode x) (swapTopTwo_lookup a y (encode x))).trans hLaw
      | inr b =>
          rw [hs] at hStep
          obtain ⟨w, hLaw, hFin⟩ := secondReal (b, x) y
          refine ⟨w, ?_, hFin⟩
          refine hStep.trans ?_
          exact (Safe.Meaning.rename_at secondAnswer.exhibit secondCodeSafe swapTopTwo secondRenSafe
            (b, y, encode x) (y, b, encode x) (swapTopTwo_lookup b y (encode x))).trans hLaw⟩

end LawDensity

end RePPL.Inference.Weighted.Cells.Cases
