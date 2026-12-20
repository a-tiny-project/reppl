module

import RePPL.Ch.Syntax.EvalSimp
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
public meta import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Retained
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Fold.Kernel
public import Probability.Measure.Kernel.Density.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Fold decomposition cells (`Fold-Int`, `Fold-D`)

Exact integral and density rules for monadic list folds `Code.foldM initial step rows`:

- `foldIntegralNil` / `foldDensityNil`: folding over the empty list `.listNil`
  reduces to `initial` (`Fold.Laws.foldM_nil_apply`), preserving the exhibit.
- `foldMass` (`Fold-Int`): for an arbitrary runtime list `rows`, when `step`
  has a state-independent mass scalar `stepMass : Scalar (row :: context)`, the
  total mass of `foldM initial step rows` is the product of `initial`'s mass
  with `stepMass` folded across `rows` via `Phrase.listFold`.
- `foldDensitySnoc` (`Fold-D`): for a non-empty list `append visited [y]`,
  `Probability.Measure.Kernel.density_foldList` integrates the step's density
  at `y` against the law reached by `foldM initial step visited`. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Fold

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Law.Continuous.Law
open RePPL.Inference.Exact.Encoded.Retained

/-- Unit nonnegative scalar `1 : ℝ≥0`. -/
def scalarOne {context : Ctx} : Scalar context where
  value := ch% 1
  executable := rfl

private theorem scalarOne_eval {context : Ctx}
    (input : (Space.Types.environment context).Carrier) :
    (scalarOne (context := context)).eval input = NNReal.one :=
  (Safe.Rules.literal_apply (.real .nonneg) ⟨1, by decide⟩ _ input).trans NNReal.ofRat_one

/-- Product of two nonnegative scalars. -/
def scalarMul {context : Ctx} (left right : Scalar context) : Scalar context where
  value := ch% left.value * right.value
  executable := by
    have hl : Phrase.admitted left.value = true := left.executable
    have hr : Phrase.admitted right.value = true := right.executable
    simp [Core.Pure, Phrase.admitted, hl, hr]

private theorem scalarMul_eval {context : Ctx} (left right : Scalar context)
    (input : (Space.Types.environment context).Carrier) :
    (scalarMul left right).eval input = NNReal.mul (left.eval input) (right.eval input) :=
  Safe.Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) rfl)
    left.value right.value (scalarMul left right).safe left.safe right.safe input

/-- Product of `stepMass` over a runtime list `rows`, expressed with `Phrase.listFold`. -/
def listProdScalar {context : Ctx} {row : Ty} (rowTotal : row.total = true)
    (stepMass : Scalar (row :: context))
    (rows : Val context (.list row)) (rowsPure : Core.Pure rows) : Scalar context where
  value :=
    let mass := stepMass.value
    ch% foldr (fun item total => mass item * total) 1 rows
  executable := by
    have hStep : Phrase.admitted
        (stepMass.value.rename (Renaming.weaken (.real .nonneg))) = true :=
      (Phrase.admitted_rename stepMass.value _).trans stepMass.executable
    have hRows : Phrase.admitted rows = true := rowsPure
    have hRow : row.total = true := rowTotal
    simp [Core.Pure, Phrase.admitted, Phrase.weaken, Ty.total, hStep, hRows, hRow]

private theorem listProdScalar_eval {context : Ctx} {row : Ty} (rowTotal : row.total = true)
    (stepMass : Scalar (row :: context)) (rows : Val context (.list row))
    (rowsPure : Core.Pure rows) (input : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((listProdScalar rowTotal stepMass rows rowsPure).eval input) =
      (Ch.Meaning.FirstOrder.List.decode
          (Safe.Meaning.meaning rows (Safe.of_pure rowsPure Measure.Set.univ) input)).foldr
        (fun y acc => ENNReal.mul (ENNReal.finite (stepMass.eval (y, input))) acc)
        ENNReal.one := by
  let ren : Renaming (row :: context) (.real .nonneg :: row :: context) :=
    Renaming.weaken (.real .nonneg)
  let bodyVal : Val (.real .nonneg :: row :: context) (.real .nonneg) :=
    Phrase.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
      (stepMass.value.rename ren) (Phrase.var .head)
  have bodySafe : Safe bodyVal Measure.Set.univ :=
    Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
      (Safe.rename stepMass.value ren stepMass.safe) (Safe.var .head)
  have rowsSafe : Safe rows Measure.Set.univ := Safe.of_pure rowsPure Measure.Set.univ
  have stepEval : ∀ (y : (Space.Types.space row).Carrier) (acc : NNReal),
      Safe.Meaning.meaning (Phrase.lam (Phrase.lam bodyVal))
        (Safe.lam (Safe.lam bodySafe)) input y acc =
        NNReal.mul (stepMass.eval (y, input)) acc := by
    intro y acc
    rw [Safe.Values.lam_apply _ _ (Safe.lam bodySafe) input y,
      Safe.Values.lam_apply _ _ bodySafe (y, input),
      Safe.Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) rfl)
        (stepMass.value.rename ren) (Phrase.var .head) bodySafe
        (Safe.rename stepMass.value ren stepMass.safe) (Safe.var .head) (acc, y, input),
      Safe.Values.var_apply (context := .real .nonneg :: row :: context) .head _ (acc, y, input)]
    have hRen : Safe.Meaning.meaning (stepMass.value.rename ren)
        (Safe.rename stepMass.value ren stepMass.safe) (acc, y, input) =
        stepMass.eval (y, input) :=
      Safe.Meaning.rename_at stepMass.value stepMass.safe ren _ (acc, y, input) (y, input)
        (fun {ty} v => by cases v <;> rfl)
    rw [hRen]
    rfl
  change ENNReal.finite (Safe.Meaning.meaning
      (Phrase.listFold (Phrase.lam (Phrase.lam bodyVal)) scalarOne.value rows)
      (listProdScalar rowTotal stepMass rows rowsPure).safe input) = _
  rw [Safe.Values.listFold_apply (Phrase.lam (Phrase.lam bodyVal)) scalarOne.value rows
      (listProdScalar rowTotal stepMass rows rowsPure).safe
      (Safe.lam (Safe.lam bodySafe)) scalarOne.safe rowsSafe input]
  generalize Ch.Meaning.FirstOrder.List.decode (Safe.Meaning.meaning rows rowsSafe input) = ys
  induction ys with
  | nil =>
      change ENNReal.finite ((scalarOne (context := context)).eval input) = ENNReal.one
      rw [scalarOne_eval]
      rfl
  | cons y ys ih =>
      simp only [List.foldr_cons]
      rw [stepEval y _, ← ENNReal.finite_mul_finite, ih]

/-- Fold-Int at `.listNil`: folding over the empty list has the same exact
integral as `initial`, preserving its scalar exhibit. -/
@[macro_inline, trust_claim] def foldIntegralNil {context : Ctx} {grade : Grade}
    {row state : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {f : (Space.Types.space state).Carrier → ENNReal}
    (stepSafe : Safe step Measure.Set.univ := by safe)
    (initialAnswer : IntegralAnswer encode initial f) :
    IntegralAnswer encode (Code.foldM initial step .listNil) f where
  exhibit := initialAnswer.exhibit
  holds := by
    obtain ⟨_, witness, ⟨initialSafe, rfl⟩, initialSat, initialReal⟩ := initialAnswer.holds
    have safe : Safe (Code.foldM initial step .listNil) Measure.Set.univ :=
      Safe.foldM initialSafe stepSafe Safe.listNil
    refine ⟨_, witness, Core.Law.lawDenotation _ safe, fun x => ?_, initialReal⟩
    change Measure.lintegral
      (Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Code.foldM initial step .listNil) safe (encode x))).val f = witness x
    rw [Ch.Meaning.Fold.Laws.foldM_nil_apply initial step safe initialSafe stepSafe (encode x)]
    exact initialSat x

private theorem meaning_val_eq {context : Ctx} {ty : Ty} {v₁ v₂ : Val context ty}
    (s₁ : Safe v₁ Measure.Set.univ) (s₂ : Safe v₂ Measure.Set.univ) (h : v₁ = v₂)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning v₁ s₁ input = Safe.Meaning.meaning v₂ s₂ input := by
  subst h
  rfl

/-- Fold-Int (`foldMass`): for any runtime list `rows`, when `step`'s mass is
realized by a state-independent scalar `stepMass : Scalar (row :: context)`,
the total mass of `Code.foldM initial step rows` is `initial`'s mass times the
product of `stepMass` across `rows`. -/
@[macro_inline, trust_claim] def foldMass {context : Ctx} {grade : Grade}
    {row state : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    (rowTotal : row.total = true := by rfl)
    (rowsPure : Core.Pure rows := by rfl)
    (initialAnswer : IntegralAnswer encode initial (fun _ => ENNReal.one))
    (stepMass : Scalar (row :: context))
    (stepAnswer : IntegralAnswer
      (Weighted.Law.extendEncoding row
        (Weighted.Law.extendEncoding state encode))
      step (fun _ => ENNReal.one))
    (independent : stepAnswer.exhibit.value =
      stepMass.value.rename (Renaming.lift (Renaming.weaken state)) := by rfl) :
    IntegralAnswer encode (Code.foldM initial step rows) (fun _ => ENNReal.one) :=
  let exhibit : Scalar context :=
    scalarMul initialAnswer.exhibit (listProdScalar rowTotal stepMass rows rowsPure)
  ⟨exhibit, by
    obtain ⟨_, _, ⟨initialSafe, rfl⟩, initialSat, initialReal⟩ := initialAnswer.holds
    obtain ⟨_, _, ⟨stepSafe, rfl⟩, stepSat, stepReal⟩ := stepAnswer.holds
    have rowsSafe : Safe rows Measure.Set.univ := Safe.of_pure rowsPure Measure.Set.univ
    have safe : Safe (Code.foldM initial step rows) Measure.Set.univ :=
      Safe.foldM initialSafe stepSafe rowsSafe
    refine ⟨_, fun x => ENNReal.finite (exhibit.eval (encode x)),
      Core.Law.lawDenotation _ safe, fun x => ?_, fun _ => rfl⟩
    change Measure.lintegral
      (Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Code.foldM initial step rows) safe (encode x))).val
        (fun _ => ENNReal.one) =
      ENNReal.finite (exhibit.eval (encode x))
    rw [Ch.Meaning.Fold.Rule.foldM_embed initial step rows safe initialSafe stepSafe rowsSafe
        (encode x),
      SFinite.bind_val,
      Measure.lintegral_bind _ _ (ENNRealMeasurable.constant _ ENNReal.one)]
    have stepMassAt : ∀ (y : (Space.Types.space row).Carrier) (s : (Space.Types.space state).Carrier),
        Measure.lintegral
          (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe (encode x) y s).val
          (fun _ => ENNReal.one) =
        ENNReal.finite (stepMass.eval (y, encode x)) := by
      intro y s
      have hStep := (stepSat (y, (s, x))).trans (stepReal (y, (s, x))).symm
      refine hStep.trans ?_
      change ENNReal.finite (Safe.Meaning.meaning stepAnswer.exhibit.value
          stepAnswer.exhibit.safe (y, s, encode x)) =
        ENNReal.finite (stepMass.eval (y, encode x))
      congr 1
      have hEq := meaning_val_eq stepAnswer.exhibit.safe
        (Safe.rename stepMass.value (Renaming.lift (Renaming.weaken state)) stepMass.safe)
        independent (y, s, encode x)
      exact hEq.trans (Safe.Meaning.rename_at stepMass.value stepMass.safe
        (Renaming.lift (Renaming.weaken state)) _ (y, s, encode x) (y, encode x)
        (fun {ty} v => by cases v <;> rfl))
    have restMass : ∀ (ys : List (Space.Types.space row).Carrier)
        (s : (Space.Types.space state).Carrier),
        Measure.lintegral
          (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe (encode x) ys s).val
          (fun _ => ENNReal.one) =
        ys.foldr (fun y acc => ENNReal.mul (ENNReal.finite (stepMass.eval (y, encode x))) acc)
          ENNReal.one := by
      intro ys
      induction ys with
      | nil =>
          intro s
          show Measure.lintegral (SFinite.pure (Space.Types.space state) s).val
            (fun _ => ENNReal.one) = ENNReal.one
          rw [SFinite.pure_val, Measure.lintegral_dirac _ _ (ENNRealMeasurable.constant _ ENNReal.one)]
      | cons y ys ih =>
          intro s
          rw [Ch.Meaning.Fold.Rule.Fold.rest_cons, SFinite.bind_val,
            Measure.lintegral_bind _ _ (ENNRealMeasurable.constant _ ENNReal.one)]
          have innerConst : (fun s' => Measure.lintegral
              (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe (encode x) ys s').val
              (fun _ => ENNReal.one)) =
              fun _ => ys.foldr
                (fun z acc => ENNReal.mul (ENNReal.finite (stepMass.eval (z, encode x))) acc)
                ENNReal.one :=
            funext ih
          change Measure.lintegral
            (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe (encode x) y s).val
            (fun s' => Measure.lintegral
              (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe (encode x) ys s').val
              (fun _ => ENNReal.one)) = _
          rw [innerConst, Measure.lintegral_const]
          have hOne : (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe (encode x) y s).val
              Measure.Set.univ =
              Measure.lintegral
                (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe (encode x) y s).val
                (fun _ => ENNReal.one) := by
            rw [Measure.lintegral_const, ENNReal.one_mul]
          rw [hOne, stepMassAt y s, ENNReal.mul_comm]
          rfl
    have restConst : (fun s => Measure.lintegral
        (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe (encode x)
          (Ch.Meaning.FirstOrder.List.decode (Safe.Meaning.meaning rows rowsSafe (encode x))) s).val
        (fun _ => ENNReal.one)) =
        fun _ => (Ch.Meaning.FirstOrder.List.decode
          (Safe.Meaning.meaning rows rowsSafe (encode x))).foldr
          (fun y acc => ENNReal.mul (ENNReal.finite (stepMass.eval (y, encode x))) acc)
          ENNReal.one :=
      funext (restMass _)
    change Measure.lintegral
      (Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning initial initialSafe (encode x))).val
      (fun s => Measure.lintegral
        (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe (encode x)
          (Ch.Meaning.FirstOrder.List.decode (Safe.Meaning.meaning rows rowsSafe (encode x))) s).val
        (fun _ => ENNReal.one)) = _
    dsimp only [exhibit]
    rw [restConst, Measure.lintegral_const]
    have hInitOne : (Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning initial initialSafe (encode x))).val Measure.Set.univ =
        Measure.lintegral
          (Space.Monad.Laws.embed grade (Space.Types.space state)
            (Safe.Meaning.meaning initial initialSafe (encode x))).val
          (fun _ => ENNReal.one) := by
      rw [Measure.lintegral_const, ENNReal.one_mul]
    have initEq : Measure.lintegral
        (Space.Monad.Laws.embed grade (Space.Types.space state)
          (Safe.Meaning.meaning initial initialSafe (encode x))).val (fun _ => ENNReal.one) =
        ENNReal.finite (initialAnswer.exhibit.eval (encode x)) :=
      (initialSat x).trans (initialReal x).symm
    rw [hInitOne, initEq, ENNReal.mul_comm,
      ← listProdScalar_eval rowTotal stepMass rows rowsPure (encode x)]
    exact (ENNReal.finite_mul_finite _ _).trans
      (congrArg ENNReal.finite
        (scalarMul_eval (initialAnswer.exhibit : Scalar context)
          (listProdScalar rowTotal stepMass rows rowsPure) (encode x)).symm)⟩

/-- Fold-D at `.listNil`: folding over the empty list has the same density
against `reference` as `initial`, preserving its density code exhibit. -/
@[macro_inline, trust_claim] def foldDensityNil {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {row state : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {encoding : Exact.Encoded.Encoding source environment}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {reference : Kernel source stateType.space}
    (stepSafe : Safe step Measure.Set.univ := by safe)
    (initialAnswer : Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      initial reference encoding) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      (Code.foldM initial step .listNil) reference encoding where
  exhibit := initialAnswer.exhibit
  holds := by
    let initMeaning := Exact.Plan.law_meaning initialAnswer
    have initLawAt := (Core.Request.pullback_sat _ _ _ _).mp initialAnswer.satisfaction
    rw [Exact.Plan.law_target_reading initialAnswer initMeaning] at initLawAt
    let foldMeaning : FirstOrderInterpretation environment stateType
        (Code.foldM initial step .listNil) :=
      ⟨Safe.foldM initMeaning.safe stepSafe Safe.listNil⟩
    have kernelEq : ∀ ρ, foldMeaning.kernel ρ = initMeaning.kernel ρ := by
      intro ρ
      rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
      congr 1
      exact Ch.Meaning.Fold.Laws.foldM_nil_apply initial step foldMeaning.safe initMeaning.safe
        stepSafe _
    apply Exact.Plan.law_view_of foldMeaning
    refine ⟨initialAnswer.witness, ⟨initLawAt.1, fun parameter => ?_⟩, initialAnswer.realization⟩
    rw [Kernel.precomp_apply, kernelEq]
    exact initLawAt.2 parameter

/-- Fold-D (`density_foldList`): after folding `visited` and one final pure
element `y`, integrating the step's density at `y` against the reached fold law
yields the exact density against a common s-finite reference. -/
@[macro_inline, trust_claim] def foldDensitySnoc {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {row state : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {encoding : Exact.Encoded.Encoding source environment}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {visited : Val context (.list row)} {y : Val context row}
    {reference : Kernel source stateType.space}
    (rowType : FirstOrder row := by first | assumption | first_order)
    (visitedPure : Core.Pure visited := by rfl)
    (yPure : Core.Pure y := by rfl)
    (stepAnswer : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product (Measure.Space.product source stateType.space) rowType.space)
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment))
      stateType grade step
      (reference.precomp (fun p => p.1.1)
        (Measure.MeasurableMap.comp (Measure.Space.first_measurable source stateType.space)
          (Measure.Space.first_measurable _ rowType.space)))
      (Exact.Encoded.Encoding.extend rowType
        (inner := Exact.Encoded.Encoding.extend stateType (inner := encoding))))
    (reached : RetainedIntegralAnswer (Measure.Space.product source stateType.space) environment
      stateType (Code.foldM initial step visited)
      (fun pair => stepAnswer.witness ((pair.1.1, pair.2),
        y.eval base yPure (encoding.encode pair.1.1)) pair.1.2)
      ⟨fun pair => encoding.encode pair.1,
        Measure.MeasurableMap.comp encoding.measurable
          (Measure.Space.first_measurable source stateType.space)⟩
      (Exact.Plan.churchScalarFamily (FirstOrderContext.cons stateType environment)
        (Exact.Encoded.Encoding.extend stateType (inner := encoding)).encode))
    (initialMeaning : FirstOrderInterpretation environment stateType initial)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference] :
    Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      (Code.foldM initial step (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil)))
      reference encoding where
  exhibit := reached.exhibit.toCode
  holds := by
    let stepMeaning := Exact.Plan.law_meaning stepAnswer
    have stepLawAt := (Core.Request.pullback_sat _ _ _ _).mp stepAnswer.satisfaction
    rw [Exact.Plan.law_target_reading stepAnswer stepMeaning] at stepLawAt
    obtain ⟨stepMeas, stepRec⟩ := stepLawAt
    let reachedMeaning := reached.meaning
    have visitedSafe : Safe visited Measure.Set.univ := Safe.of_pure visitedPure Measure.Set.univ
    have ySafe : Safe y Measure.Set.univ := Safe.of_pure yPure Measure.Set.univ
    have snocSafe : Safe (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil))
        Measure.Set.univ :=
      Ch.Meaning.Fold.Laws.Fold.append_safe visitedSafe (Safe.listCons ySafe Safe.listNil)
    have snocPure : Core.Pure
        (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil)) := by
      have hv : Phrase.admitted visited = true := visitedPure
      have hy : Phrase.admitted y = true := yPure
      have hRowTotal : row.total = true := rowType.total
      have hListTotal : (Ty.list row).total = true := (FirstOrder.list rowType).total
      have hFieldsTotal : (Ty.list.fields row).total = true := hListTotal
      have hNil : Phrase.admitted (Val.listNil : Val context (.list row)) = true := by
        simp [Val.listNil, Surface.Derived.List.nilValue, Phrase.admitted, Ty.total, hRowTotal,
          hFieldsTotal]
      simp [Core.Pure, Ch.Meaning.FirstOrder.Fold.append, Surface.Derived.List.consValue,
        Phrase.admitted, Ty.total, hv, hy, hNil, hRowTotal, hFieldsTotal]
    let foldMeaning : FirstOrderInterpretation environment stateType
        (Code.foldM initial step (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil))) :=
      ⟨Safe.foldM initialMeaning.safe stepMeaning.safe snocSafe⟩
    have yMeas : Measure.MeasurableMap source rowType.space
        (fun p => y.eval base yPure (encoding.encode p)) :=
      Measure.MeasurableMap.comp
        (Ch.Meaning.Measurable.Evidence.valueMeasurable environment rowType y yPure)
        encoding.measurable
    have liftedMeas : ENNRealMeasurable
        (Measure.Space.product (Measure.Space.product source stateType.space) stateType.space)
        (fun pair => stepAnswer.witness ((pair.1.1, pair.2),
          y.eval base yPure (encoding.encode pair.1.1)) pair.1.2) := by
      exact stepMeas.comp (Measure.Space.pair_measurable
        (Measure.Space.pair_measurable
          (Measure.Space.pair_measurable
            (Measure.MeasurableMap.comp (Measure.Space.first_measurable source stateType.space)
              (Measure.Space.first_measurable _ stateType.space))
            (Measure.Space.second_measurable _ stateType.space))
          (Measure.MeasurableMap.comp yMeas
            (Measure.MeasurableMap.comp (Measure.Space.first_measurable source stateType.space)
              (Measure.Space.first_measurable _ stateType.space))))
        (Measure.MeasurableMap.comp (Measure.Space.second_measurable source stateType.space)
          (Measure.Space.first_measurable _ stateType.space)))
    let witness : α → state.denote base → ENNReal := fun p out =>
      Measure.lintegral (reachedMeaning.kernel (encoding.encode p))
        (fun s => stepAnswer.witness ((p, s), y.eval base yPure (encoding.encode p)) out)
    have witnessMeas : ENNRealMeasurable (Measure.Space.product source stateType.space)
        (fun pair => witness pair.1 pair.2) := by
      let pulled := reachedMeaning.kernel.precomp (fun pair : α × state.denote base => encoding.encode pair.1)
        (Measure.MeasurableMap.comp encoding.measurable
          (Measure.Space.first_measurable source stateType.space))
      have pulledFinite : Kernel.IsSFinite pulled :=
        reachedMeaning.kernel_isSFinite.precomp _ _
      exact Kernel.lintegral_measurable_joint pulled pulledFinite liftedMeas
    apply Exact.Plan.law_view_of foldMeaning
    refine ⟨witness, ⟨witnessMeas, fun parameter => ?_⟩, ?_⟩
    · rw [Kernel.precomp_apply]
      have foldEq := FirstOrderInterpretation.kernel_foldM foldMeaning initialMeaning stepMeaning
        snocPure snocSafe (encoding.encode parameter)
      have reachedEq := FirstOrderInterpretation.kernel_foldM reachedMeaning initialMeaning
        stepMeaning visitedPure visitedSafe (encoding.encode parameter)
      have decodeSnoc :
          Surface.Derived.ListLaw.denoteDecode base row
            ((Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil)).eval base
              snocPure (encoding.encode parameter)) =
          Surface.Derived.ListLaw.denoteDecode base row
            (visited.eval base visitedPure (encoding.encode parameter)) ++
            [y.eval base yPure (encoding.encode parameter)] := by
        have h1 := FirstOrderInterpretation.toAtomic_list_decode rowType
          (Safe.Meaning.meaning (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil))
            snocSafe (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
              (encoding.encode parameter)))
        have h2 := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
          (FirstOrder.list rowType) (Ch.Meaning.FirstOrder.Fold.append visited (.listCons y .listNil))
          snocPure snocSafe (encoding.encode parameter)
        rw [← h2, h1, Ch.Meaning.Fold.Laws.Fold.append_apply snocSafe visitedSafe
            (Safe.listCons ySafe Safe.listNil),
          Ch.Meaning.FirstOrder.List.decode_encode,
          Safe.Rules.listCons_apply y .listNil _ ySafe Safe.listNil,
          Safe.Rules.listNil_apply, Ch.Meaning.FirstOrder.List.decode_encode,
          Ch.Meaning.FirstOrder.List.decode_encode]
        rw [List.append_eq, List.map_append, List.map_cons, List.map_nil]
        have hv := FirstOrderInterpretation.toAtomic_list_decode rowType
          (Safe.Meaning.meaning visited visitedSafe
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
              (encoding.encode parameter)))
        have hv2 := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
          (FirstOrder.list rowType) visited visitedPure visitedSafe (encoding.encode parameter)
        have hy := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
          rowType y yPure ySafe (encoding.encode parameter)
        rw [← hv, hv2, hy]
      rw [foldEq, decodeSnoc]
      have densSliceMeas : ∀ r : row.denote base,
          ENNRealMeasurable (Measure.Space.product stateType.space stateType.space)
            (fun pair => stepAnswer.witness ((parameter, pair.1), r) pair.2) := fun r =>
        stepMeas.comp (Measure.Space.pair_measurable
          (Measure.Space.pair_measurable
            (Measure.Space.pair_measurable (Measure.MeasurableMap.constant _ _ parameter)
              (Measure.Space.first_measurable stateType.space stateType.space))
            (Measure.MeasurableMap.constant _ _ r))
          (Measure.Space.second_measurable stateType.space stateType.space))
      have reachedFin : Measure.SFinite
          ((initialMeaning.kernel (encoding.encode parameter)).bind
            (Kernel.foldList (stepMeaning.stepKernelAt (encoding.encode parameter))
              (Surface.Derived.ListLaw.denoteDecode base row
                (visited.eval base visitedPure (encoding.encode parameter))))) := by
        rw [← reachedEq]
        exact reachedMeaning.kernel_isSFinite.measure (encoding.encode parameter)
      have hDens := Kernel.density_foldList
        (μ := initialMeaning.kernel (encoding.encode parameter))
        (ν := reference parameter)
        (step := stepMeaning.stepKernelAt (encoding.encode parameter))
        (referenceFinite.sfinite.measure parameter)
        (Surface.Derived.ListLaw.denoteDecode base row
          (visited.eval base visitedPure (encoding.encode parameter)))
        (y.eval base yPure (encoding.encode parameter))
        reachedFin
        (density := fun r s out => stepAnswer.witness ((parameter, s), r) out)
        densSliceMeas
        (fun r s => stepRec ((parameter, s), r))
      simpa only [witness, reachedEq] using hDens
    · apply (Exact.Deterministic.densityValueRealizer
        (⟨reached.exhibit, ?_⟩ : Core.Request.Realizer
          (Exact.Plan.churchDensityFamily environment stateType encoding.encode) witness)).realization
      intro parameter point
      exact (reached.realization (parameter, point)).trans
        (reached.integral reachedMeaning liftedMeas (parameter, point)).symm

attribute [decompose foldM integral (rank := 1050)] foldIntegralNil
attribute [decompose foldM integral] foldMass
attribute [decompose foldM density (rank := 1050)] foldDensityNil
attribute [decompose foldM density] foldDensitySnoc

section LawDensity

/-- Fold-D at `.listNil` over arbitrary QBS encoding and result type (scalar delivery). -/
@[macro_inline, algorithm, trust_claim] def foldDensityNilAt {context : Ctx} {grade : Grade}
    {row state : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {reference : X.Carrier → SFinite.Law (Space.Types.space state)}
    (stepSafe : Safe step Measure.Set.univ := by safe)
    (initialAnswer : Core.Law.LawAnswer (Density.Law.densityAt encode state reference) initial) :
    Core.Law.LawAnswer (Density.Law.densityAt encode state reference)
      (Code.foldM initial step .listNil) where
  exhibit := initialAnswer.exhibit
  holds := by
    obtain ⟨_, witness, ⟨initialSafe, rfl⟩, initialSat, initialReal⟩ := initialAnswer.holds
    have safe : Safe (Code.foldM initial step .listNil) Measure.Set.univ :=
      Safe.foldM initialSafe stepSafe Safe.listNil
    refine ⟨_, witness, Core.Law.lawDenotation _ safe, fun x => ?_, initialReal⟩
    change Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Code.foldM initial step .listNil) safe (encode x)) = _
    rw [Ch.Meaning.Fold.Laws.foldM_nil_apply initial step safe initialSafe stepSafe (encode x)]
    exact initialSat x

/-- Fold-D at `.listNil` over arbitrary QBS encoding and result type (code delivery). -/
@[macro_inline, algorithm, trust_claim] def foldDensityCodeNilAt {context : Ctx} {grade : Grade}
    {row state : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {reference : X.Carrier → SFinite.Law (Space.Types.space state)}
    (stepSafe : Safe step Measure.Set.univ := by safe)
    (initialAnswer : Core.Law.LawAnswer (Density.Law.densityCodeAt encode state reference) initial) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode state reference)
      (Code.foldM initial step .listNil) where
  exhibit := initialAnswer.exhibit
  holds := by
    obtain ⟨_, witness, ⟨initialSafe, rfl⟩, initialSat, initialReal⟩ := initialAnswer.holds
    have safe : Safe (Code.foldM initial step .listNil) Measure.Set.univ :=
      Safe.foldM initialSafe stepSafe Safe.listNil
    refine ⟨_, witness, Core.Law.lawDenotation _ safe, fun x => ?_, initialReal⟩
    change Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Code.foldM initial step .listNil) safe (encode x)) = _
    rw [Ch.Meaning.Fold.Laws.foldM_nil_apply initial step safe initialSafe stepSafe (encode x)]
    exact initialSat x

end LawDensity

end RePPL.Inference.Weighted.Cells.Fold

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
