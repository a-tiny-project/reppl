module

import RePPL.Ch.Syntax.EvalSimp
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
public meta import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Normalize
public import RePPL.Ch.Meaning.Safe.WeightQuotient
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Exact.Scalar
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Weighted.Estimators.Ratio
public import Probability.Measure.Kernel.Density.Rules
public import Probability.QuasiBorel.SFinite.Coupling.Swap
meta import Trust.Claim

@[expose] public section

/-! # Normalization decomposition cells (`Norm-Int`, `Norm-D`, `Norm-W`)

Promoted normalization `Code.promote (Code.normalizeOk body)` is safe everywhere
exactly when `body` has positive finite total mass at every environment, and its
law there is `Measure.normalize` of `body`'s law (`promote_normalizeOk_apply`).
When an exact total mass `Z` of `body` is available, normalizing divides by `Z`:

- `normalizeIntegral` (`Norm-Int`): given an exact integral `N` of `integrand`
  under `body` and the exact total mass `Z` of `body`, the integral under
  `promote (normalizeOk body)` is `Code.weightQuotient N id Z`.
- `normalizeDensity` / `normalizeDensityValue` (`Norm-D`): given a density `p`
  of `body` against `reference` and the exact total mass `Z` of `body`, the
  density of `promote (normalizeOk body)` against `reference` is `p / Z`, via
  `Probability.Measure.Kernel.density_normalize`.
- `normalizeWeighted` (`Norm-W`): given a properly weighted sampler for `body`
  and the exact total mass `Z` of `body`, dividing each drawn weight by `Z`
  yields a properly weighted sampler for `promote (normalizeOk body)`. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Normalize

open Probability Probability.QuasiBorel Probability.Measure Probability.Real
open Probability.Real.Construction
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Syntax
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference

/-! ### Weight quotient semantics in QBS -/

/-- `Code.weightQuotient` is safe everywhere when its operands are safe
everywhere. -/
@[trust_claim] theorem weightQuotient_safe {source context : Ctx}
    {numerator : Val source (.real .nonneg)} {place : Renaming source context}
    {denominator : Val context (.real .nonneg)}
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ) :
    Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ :=
  Safe.WeightQuotient.safe numSafe denSafe

/-- The QBS meaning of `Code.weightQuotient` multiplies the placed numerator by
the reciprocal of the denominator (zero when the denominator vanishes). -/
@[trust_claim] theorem weightQuotient_meaning {source context : Ctx}
    (numerator : Val source (.real .nonneg)) (place : Renaming source context)
    (denominator : Val context (.real .nonneg))
    (safe : Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ)
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ)
    (input : (environment context).Carrier) (sourceInput : (environment source).Carrier)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      Ch.Meaning.Space.Types.lookup (place boundVar) input =
        Ch.Meaning.Space.Types.lookup boundVar sourceInput) :
    meaning (Code.weightQuotient numerator place denominator) safe input =
      NNReal.mul (meaning numerator numSafe sourceInput)
        (NNReal.div NNReal.one (meaning denominator denSafe input)) :=
  Safe.WeightQuotient.meaning_mul numerator place denominator safe numSafe denSafe input sourceInput agree

/-! ### `Norm-Int` -/

/-- Norm-Int: given an exact nonnegative integral of `integrand` under `body`
and the exact total mass of `body`, the integral under
`Code.promote (Code.normalizeOk body)` is their weight quotient. -/
@[macro_inline, trust_claim] def normalizeIntegral {X : Core.Law.QSpace}
    {context : Ctx} {ty : Ty}
    {encode : Hom X (environment context)}
    {body : Code context .sfin ty}
    {integrand : (space ty).Carrier → ENNReal}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (numerator : Exact.Law.Continuous.Law.IntegralAnswer encode body integrand)
    (denominator : Exact.Law.Continuous.Law.IntegralAnswer encode body (fun _ => ENNReal.one)) :
    Exact.Law.Continuous.Law.IntegralAnswer encode
      (Code.promote (Code.normalizeOk body)) integrand where
  exhibit :=
    ⟨Code.weightQuotient numerator.exhibit.value Renaming.id denominator.exhibit.value,
      Code.weightQuotient_pure numerator.exhibit.executable denominator.exhibit.executable⟩
  holds := by
    obtain ⟨bodySafe, _⟩ :=
      (Core.Law.sem_churchLaw_iff body numerator.target).mp numerator.denotation
    let outScalar : Exact.Law.Continuous.Law.Scalar context :=
      ⟨Code.weightQuotient numerator.exhibit.value Renaming.id denominator.exhibit.value,
        Code.weightQuotient_pure numerator.exhibit.executable denominator.exhibit.executable⟩
    refine (Exact.Law.Continuous.Law.integralAnswer (Code.promote (Code.normalizeOk body)) safe
      (value := fun x => ENNReal.finite (outScalar.eval (encode x)))
      (fun x => ?_) ⟨outScalar, fun _ => rfl⟩).holds
    have ready := Safe.promote_normalizeOk_ready safe bodySafe (encode x)
    have total : (meaning body bodySafe (encode x)).val Measure.Set.univ =
        ENNReal.finite (denominator.exhibit.eval (encode x)) :=
      (denominator.mass bodySafe x).symm
    have numEq : Measure.lintegral (meaning body bodySafe (encode x)).val integrand =
        ENNReal.finite (numerator.exhibit.eval (encode x)) :=
      (numerator.integral bodySafe x).symm
    have normMeasure :
        (Laws.embed .prob (space ty)
          (meaning (Code.promote (Code.normalizeOk body)) safe (encode x))).val =
        Measure.normalize (meaning body bodySafe (encode x)).val ready :=
      Safe.Normalize.promote_normalizeOk_apply body safe bodySafe (encode x) ready
    rw [normMeasure, Measure.normalize_eq_of_total_eq _ ready total,
      Probability.Measure.lintegral_smul_measure, numEq, ENNReal.finite_mul_finite, NNReal.mul_comm]
    refine congrArg ENNReal.finite ?_
    exact (weightQuotient_meaning numerator.exhibit.value Renaming.id
      denominator.exhibit.value outScalar.safe numerator.exhibit.safe denominator.exhibit.safe
      (encode x) (encode x) (fun _ => rfl)).symm

/-! ### `Norm-D` -/

/-- Deterministic density code dividing the result of `bodyDensity` by a
context-level pure mass scalar `mass`. -/
def divideDensityCode {context : Ctx} {ty : Ty}
    (bodyDensity : Code (ty :: context) .prob (.real .nonneg))
    (mass : Val context (.real .nonneg)) :
    Code (ty :: context) .prob (.real .nonneg) :=
  let total := mass.weaken ty
  ch% do
    let density ← bodyDensity
    return Code.weightQuotient density Renaming.id total

private theorem divideDensityCode_realizes {α : Type} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context}
    {bodyDensity : Code (ty :: context) .prob (.real .nonneg)}
    {bodyWeight : α × ty.denote base → NNReal}
    (realized : Core.Request.Realizes
      (Exact.Deterministic.churchCodeFamily (FirstOrderContext.cons result environment)
        (.real .nonneg) (Exact.Deterministic.densityEncode encode))
      bodyDensity bodyWeight)
    (mass : Exact.Plan.ChurchValue environment (.real .nonneg)) :
    Core.Request.Realizes
      (Exact.Deterministic.churchCodeFamily (FirstOrderContext.cons result environment)
        (.real .nonneg) (Exact.Deterministic.densityEncode encode))
      (divideDensityCode bodyDensity mass.value)
      (fun pair => NNReal.mul (bodyWeight pair)
        (NNReal.div NNReal.one (mass.eval (encode pair.1)))) := by
  obtain ⟨densityI, densityDirac⟩ := realized
  let massDouble : Exact.Plan.ChurchValue
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.real .nonneg) :=
    (mass.weaken result).weaken (.real .nonneg)
  have quotPure : Pure (Code.weightQuotient (.var .head) Renaming.id massDouble.value) :=
    Code.weightQuotient_pure rfl massDouble.evidence.pure
  let retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.real .nonneg)
      (.ret (Code.weightQuotient (.var .head) Renaming.id massDouble.value)) :=
    FirstOrderInterpretation.ret quotPure
  refine ⟨densityI.bind retI, fun pair => ?_⟩
  change (densityI.bind retI).kernel (Exact.Deterministic.densityEncode encode pair) = _
  rw [Exact.Deterministic.dirac_bind_apply densityI retI (densityDirac pair),
    FirstOrderInterpretation.kernel_ret_eval quotPure retI]
  apply congrArg (Measure.dirac (FirstOrder.real .nonneg).space)
  rw [Code.weightQuotient_eval _ Renaming.id _ quotPure rfl massDouble.evidence.pure,
    Renaming.eval_id]
  have massVal :
      massDouble.value.eval base massDouble.evidence.pure
        (bodyWeight pair, Exact.Deterministic.densityEncode encode pair) =
      mass.eval (encode pair.1) := by
    have step1 := mass.weaken_value_eval result (mass.weaken result).evidence.pure pair.2
      (encode pair.1)
    have step2 := (mass.weaken result).weaken_value_eval (.real .nonneg) massDouble.evidence.pure
      (bodyWeight pair) (pair.2, encode pair.1)
    exact step2.trans step1
  rw [massVal]
  simp only [phrase_eval, Var.get]
  exact Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value (bodyWeight pair)
    (mass.eval (encode pair.1))

/-- Norm-D (deterministic code delivery): given a density of `body` against
`reference` and the exact total mass of `body`, the density of
`Code.promote (Code.normalizeOk body)` against `reference` divides the body
density by the total mass (`Probability.Measure.Kernel.density_normalize`). -/
@[macro_inline, trust_claim] def normalizeDensity {α : Type} {source : Measure.Space α}
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Exact.Encoded.Encoding source environment}
    {body : Code context .sfin ty}
    {reference : Kernel source result.space}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (bodyDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment result .sfin
      body reference encoding)
    (bodyMass : Exact.Encoded.MassAnswer source environment body encoding) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result .prob
      (Code.promote (Code.normalizeOk body)) reference encoding where
  exhibit := divideDensityCode bodyDensity.exhibit bodyMass.exhibit.value
  holds := by
    let bodyMeaning := Exact.Plan.law_meaning bodyDensity
    have bodyLawAt := (Core.Request.pullback_sat _ _ _ _).mp bodyDensity.satisfaction
    rw [Exact.Plan.law_target_reading bodyDensity bodyMeaning] at bodyLawAt
    obtain ⟨densityMeasurable, reconstruct⟩ := bodyLawAt
    obtain ⟨bodyWeight, bodyCodeReal, bodyWeightEq⟩ := bodyDensity.realization
    let massVal : Exact.Plan.ChurchValue environment (.real .nonneg) :=
      bodyMass.exhibit.toChurchValue environment
    let normMeaning : FirstOrderInterpretation environment result
        (Code.promote (Code.normalizeOk body)) := ⟨safe⟩
    let recipMeasurable : ENNRealMeasurable (Measure.Space.product source result.space)
        (fun pair => ENNReal.finite (NNReal.div NNReal.one (massVal.eval (encoding.encode pair.1)))) := by
      let oneVal : Exact.Plan.ChurchValue environment (.real .nonneg) :=
        ⟨Phrase.literal (LiteralForm.real .nonneg) ⟨1, by decide⟩,
          ⟨rfl, Ch.Meaning.Space.ValueMeasurable.literal environment (.real .nonneg) ⟨1, by decide⟩⟩⟩
      let qVal := Weighted.Estimators.Ratio.densityValueQuotient oneVal massVal
      have qMeas : ENNRealMeasurable (Measure.Space.product source result.space)
          (fun pair => ENNReal.finite (qVal.eval (encoding.encode pair.1))) :=
        Inference.finite_weight_measurable
          (MeasurableMap.comp qVal.evidence.measurable
            (MeasurableMap.comp encoding.measurable
              (Measure.Space.first_measurable source result.space)))
      have qEq : (fun pair : α × ty.denote base =>
            ENNReal.finite (qVal.eval (encoding.encode pair.1))) =
          (fun pair => ENNReal.finite (NNReal.div NNReal.one (massVal.eval (encoding.encode pair.1)))) := by
        funext pair
        apply congrArg ENNReal.finite
        rw [Weighted.Estimators.Ratio.densityValueQuotient_eval]
        erw [Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value]
        have oneEval : oneVal.eval (encoding.encode pair.1) = NNReal.one := by
          simp only [oneVal, Exact.Plan.ChurchValue.eval, phrase_eval]
          exact NNReal.ofRat_one
        rw [oneEval, NNReal.one_mul]
      rw [← qEq]
      exact qMeas
    apply Exact.Plan.law_view_of normMeaning
    refine ⟨fun parameter y =>
        ENNReal.mul (bodyDensity.witness parameter y)
          (ENNReal.finite (NNReal.div NNReal.one (massVal.eval (encoding.encode parameter)))),
      ⟨ENNRealMeasurable.mul densityMeasurable recipMeasurable, fun parameter => ?_⟩, ?_⟩
    · have ready := normMeaning.promoteNormalizeOk_ready bodyMeaning (encoding.encode parameter)
      have normKernel :=
        FirstOrderInterpretation.kernel_promoteNormalizeOk_apply normMeaning bodyMeaning
          (encoding.encode parameter) ready
      have total : bodyMeaning.kernel (encoding.encode parameter) Measure.Set.univ =
          ENNReal.finite (massVal.eval (encoding.encode parameter)) := by
        have massEq := bodyMass.mass bodyMeaning.safe parameter
        rw [Exact.Law.Continuous.Law.Scalar.toChurchValue_eval environment bodyMass.exhibit
          (encoding.encode parameter),
          FirstOrderInterpretation.kernel_apply,
          Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
        refine (Measure.map_apply _ _ _ result.space.univ).trans ?_
        rw [Measure.Set.preimage_univ]
        exact massEq.symm
      rw [Kernel.precomp_apply, normKernel]
      exact Kernel.density_normalize (reconstruct parameter)
        (Kernel.jointly_measurable_slice densityMeasurable parameter) ready total
    · refine ⟨_, divideDensityCode_realizes (result := result) bodyCodeReal massVal, fun parameter y => ?_⟩
      rw [← ENNReal.finite_mul_finite, bodyWeightEq parameter y]

/-- Norm-D (scalar value delivery): given a scalar density of `body` against
`reference` and the exact total mass of `body`, the density of
`Code.promote (Code.normalizeOk body)` against `reference` is their scalar
weight quotient. -/
@[macro_inline, trust_claim] def normalizeDensityValue {α : Type} {source : Measure.Space α}
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Exact.Encoded.Encoding source environment}
    {body : Code context .sfin ty}
    {reference : Kernel source result.space}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (bodyDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin
      body reference encoding)
    (bodyMass : Exact.Encoded.MassAnswer source environment body encoding) :
    Exact.Encoded.ChurchDensityAnswer source environment result .prob
      (Code.promote (Code.normalizeOk body)) reference encoding where
  exhibit :=
    Weighted.Estimators.Ratio.densityValueQuotient bodyDensity.exhibit
      ((bodyMass.exhibit.toChurchValue environment).weaken result)
  holds := by
    let bodyMeaning := Exact.Plan.law_meaning bodyDensity
    have bodyLawAt := (Core.Request.pullback_sat _ _ _ _).mp bodyDensity.satisfaction
    rw [Exact.Plan.law_target_reading bodyDensity bodyMeaning] at bodyLawAt
    obtain ⟨densityMeasurable, reconstruct⟩ := bodyLawAt
    let massVal : Exact.Plan.ChurchValue environment (.real .nonneg) :=
      bodyMass.exhibit.toChurchValue environment
    let quotVal := Weighted.Estimators.Ratio.densityValueQuotient bodyDensity.exhibit (massVal.weaken result)
    let normMeaning : FirstOrderInterpretation environment result
        (Code.promote (Code.normalizeOk body)) := ⟨safe⟩
    have quotEq : ∀ parameter y,
        ENNReal.finite (quotVal.eval (y, encoding.encode parameter)) =
          ENNReal.mul (bodyDensity.witness parameter y)
            (ENNReal.finite (NNReal.div NNReal.one (massVal.eval (encoding.encode parameter)))) := by
      intro parameter y
      dsimp only [quotVal]
      rw [Weighted.Estimators.Ratio.densityValueQuotient_eval]
      erw [Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value]
      rw [Exact.Plan.ChurchValue.weaken_eval,
        ← ENNReal.finite_mul_finite, bodyDensity.realization parameter y]
    have quotMeasurable : ENNRealMeasurable (Measure.Space.product source result.space)
        (fun pair => ENNReal.finite (quotVal.eval (pair.2, encoding.encode pair.1))) :=
      Inference.finite_weight_measurable
        (MeasurableMap.comp quotVal.evidence.measurable
          (Measure.Space.pair_measurable (Measure.Space.second_measurable source result.space)
            (MeasurableMap.comp encoding.measurable
              (Measure.Space.first_measurable source result.space))))
    apply Exact.Plan.law_view_of normMeaning
    refine ⟨fun parameter y => ENNReal.finite (quotVal.eval (y, encoding.encode parameter)),
      ⟨quotMeasurable, fun parameter => ?_⟩, fun _ _ => rfl⟩
    have ready := normMeaning.promoteNormalizeOk_ready bodyMeaning (encoding.encode parameter)
    have normKernel :=
      FirstOrderInterpretation.kernel_promoteNormalizeOk_apply normMeaning bodyMeaning
        (encoding.encode parameter) ready
    have total : bodyMeaning.kernel (encoding.encode parameter) Measure.Set.univ =
        ENNReal.finite (massVal.eval (encoding.encode parameter)) := by
      have massEq := bodyMass.mass bodyMeaning.safe parameter
      rw [Exact.Law.Continuous.Law.Scalar.toChurchValue_eval environment bodyMass.exhibit
        (encoding.encode parameter),
        FirstOrderInterpretation.kernel_apply,
        Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
      refine (Measure.map_apply _ _ _ result.space.univ).trans ?_
      rw [Measure.Set.preimage_univ]
      exact massEq.symm
    have funEq :
        (fun y => ENNReal.finite (quotVal.eval (y, encoding.encode parameter))) =
        (fun y => ENNReal.mul (bodyDensity.witness parameter y)
          (ENNReal.finite (NNReal.div NNReal.one (massVal.eval (encoding.encode parameter))))) :=
      funext (quotEq parameter)
    rw [Kernel.precomp_apply, normKernel]
    dsimp only
    rw [funEq]
    exact Kernel.density_normalize (reconstruct parameter)
      (Kernel.jointly_measurable_slice densityMeasurable parameter) ready total

/-! ### `Norm-W` -/

/-- Rescale the drawn weight of a weighted sampler by dividing by a context
mass scalar. -/
def scaleWeightCode {context : Ctx} {ty : Ty}
    (sampler : Code context .prob (.product ty (.real .nonneg)))
    (denominator : Val context (.real .nonneg)) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ch% do
    let sample ← sampler
    return (sample.1, Code.weightQuotient sample.2 Renaming.id denominator)

private theorem scaleWeightCode_safe {context : Ctx} {ty : Ty}
    {sampler : Code context .prob (.product ty (.real .nonneg))}
    {denominator : Val context (.real .nonneg)}
    (samplerSafe : Safe sampler Measure.Set.univ)
    (denSafe : Safe denominator Measure.Set.univ) :
    Safe (scaleWeightCode sampler denominator) Measure.Set.univ :=
  Safe.bind samplerSafe
    (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
      (weightQuotient_safe (Safe.projectSecond (Safe.var .head))
        (Safe.rename denominator (Renaming.weaken (.product ty (.real .nonneg))) denSafe))))

/-- Norm-W: given a properly weighted sampler for `body` and the exact total
mass of `body`, dividing each drawn weight by that total mass yields a properly
weighted sampler for `Code.promote (Code.normalizeOk body)`. -/
@[macro_inline, trust_claim] def normalizeWeighted {X : Core.Law.QSpace}
    {context : Ctx} {ty : Ty}
    {encode : Hom X (environment context)}
    {body : Code context .sfin ty}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (sampler : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) body)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode body (fun _ => ENNReal.one)) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty)
      (Code.promote (Code.normalizeOk body)) where
  exhibit := scaleWeightCode sampler.exhibit mass.exhibit.value
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, samplerSat, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
    let scaledSafe := scaleWeightCode_safe samplerSafe mass.exhibit.safe
    refine ⟨_, _, Core.Law.lawDenotation _ safe, fun x => ?_, ⟨scaledSafe, rfl⟩⟩
    let input := encode x
    let totalWeight : NNReal := mass.exhibit.eval input
    let recip : ENNReal := ENNReal.finite (NNReal.div NNReal.one totalWeight)
    let cont : Code (.product ty (.real .nonneg) :: context) .prob (.product ty (.real .nonneg)) :=
      .ret (.pair (.projectFirst (.var .head))
        (Code.weightQuotient (.projectSecond (.var .head)) Renaming.id
          (mass.exhibit.value.weaken (.product ty (.real .nonneg)))))
    let contSafe : Safe cont Measure.Set.univ :=
      Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
        (weightQuotient_safe (Safe.projectSecond (Safe.var .head))
          (Safe.rename mass.exhibit.value (Renaming.weaken (.product ty (.real .nonneg)))
            mass.exhibit.safe)))
    have embedBind := bind_embed_everywhere sampler.exhibit cont scaledSafe samplerSafe contSafe input
    change SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning (scaleWeightCode sampler.exhibit mass.exhibit.value) scaledSafe input))
        (SFinite.weightedLane (space ty)) =
      Laws.embed .prob (space ty)
        (meaning (Code.promote (Code.normalizeOk body)) safe input)
    dsimp only [scaleWeightCode]
    erw [embedBind, SFinite.bind_assoc]
    have stepEq :
        Hom.comp (SFinite.extend (SFinite.weightedLane (space ty)))
          (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
            (Hom.comp (meaning cont contSafe)
              (Space.pair (Hom.identity (space (.product ty (.real .nonneg))))
                (Hom.constant _ _ input)))) =
        Hom.comp (SFinite.scale (space ty))
          (Space.pair (Hom.constant _ SFinite.weightSpace recip)
            (SFinite.weightedLane (space ty))) := by
      apply Hom.ext
      intro lane
      change SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning cont contSafe (lane, input)))
          (SFinite.weightedLane (space ty)) =
        SFinite.scale (space ty) (recip, SFinite.weightedLane (space ty) lane)
      let quotSafe : Safe (Code.weightQuotient (.projectSecond (.var .head)) Renaming.id
          (mass.exhibit.value.weaken (.product ty (.real .nonneg)))) Measure.Set.univ :=
        weightQuotient_safe (Safe.projectSecond (Safe.var .head))
          (Safe.rename mass.exhibit.value (Renaming.weaken (.product ty (.real .nonneg)))
            mass.exhibit.safe)
      let pairSafe : Safe (.pair (.projectFirst (.var .head))
          (Code.weightQuotient (.projectSecond (.var .head)) Renaming.id
            (mass.exhibit.value.weaken (.product ty (.real .nonneg))))) Measure.Set.univ :=
        Safe.pair (Safe.projectFirst (Safe.var .head)) quotSafe
      rw [Safe.Rules.ret_everywhere_of _ contSafe pairSafe (lane, input),
        Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
      have pairEval :
          meaning (.pair (.projectFirst (.var .head))
            (Code.weightQuotient (.projectSecond (.var .head)) Renaming.id
              (mass.exhibit.value.weaken (.product ty (.real .nonneg)))))
            pairSafe (lane, input) =
          (lane.1, NNReal.mul lane.2 (NNReal.div NNReal.one totalWeight)) := by
        rw [Safe.Rules.pair_apply _ _ pairSafe (Safe.projectFirst (Safe.var .head)) quotSafe]
        refine Prod.ext ?_ ?_
        · rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
          rfl
        · have qEval := weightQuotient_meaning (.projectSecond (.var .head)) Renaming.id
            (mass.exhibit.value.weaken (.product ty (.real .nonneg))) quotSafe
            (Safe.projectSecond (Safe.var .head))
            (Safe.rename mass.exhibit.value (Renaming.weaken (.product ty (.real .nonneg)))
              mass.exhibit.safe)
            (lane, input) (lane, input) (fun _ => rfl)
          refine qEval.trans ?_
          have fstW : meaning (.projectSecond
                (.var (.head : Var (.product ty (.real .nonneg) :: context)
                  (.product ty (.real .nonneg)))))
              (Safe.projectSecond (Safe.var .head)) (lane, input) = lane.2 := by
            rw [Safe.Rules.projectSecond_apply _ _ (Safe.var .head), Safe.Values.var_apply]
            rfl
          have denW : meaning (mass.exhibit.value.weaken (.product ty (.real .nonneg)))
              (Safe.rename mass.exhibit.value (Renaming.weaken (.product ty (.real .nonneg)))
                mass.exhibit.safe) (lane, input) = totalWeight :=
            rename_at (target := .product ty (.real .nonneg) :: context)
              mass.exhibit.value mass.exhibit.safe (Renaming.weaken (.product ty (.real .nonneg)))
              _ (lane, input) input (fun _ => rfl)
          rw [fstW, denW]
      rw [pairEval]
      change SFinite.scale (space ty)
          (ENNReal.finite (NNReal.mul lane.2 (NNReal.div NNReal.one totalWeight)),
            SFinite.pure (space ty) lane.1) =
        SFinite.scale (space ty) (recip, SFinite.scale (space ty)
          (ENNReal.finite lane.2, SFinite.pure (space ty) lane.1))
      rw [SFinite.scale_scale, NNReal.mul_comm, ← ENNReal.finite_mul_finite]
    erw [stepEq, SFinite.bind_scale_constant]
    have bodyEq : SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning sampler.exhibit samplerSafe input))
        (SFinite.weightedLane (space ty)) =
        Laws.embed .sfin (space ty) (meaning body bodySafe input) :=
      samplerSat x
    rw [bodyEq]
    apply SFinite.Law.ext
    have ready := Safe.promote_normalizeOk_ready safe bodySafe input
    have total : (meaning body bodySafe input).val Measure.Set.univ =
        ENNReal.finite totalWeight :=
      (mass.mass bodySafe x).symm
    rw [SFinite.scale_val]
    exact (Measure.normalize_eq_of_total_eq _ ready total).symm.trans
      (Safe.Normalize.promote_normalizeOk_apply body safe bodySafe input ready).symm

attribute [decompose normalize integral] normalizeIntegral
attribute [decompose normalize density] normalizeDensity
attribute [decompose normalize density (rank := 950)] normalizeDensityValue
attribute [decompose normalize weighted] normalizeWeighted

section LawDensity

private noncomputable def reciprocalWeightHom {context : Ctx} {ty : Ty} {X : Core.Law.QSpace}
    (encode : Hom X (environment context))
    (mass : Exact.Law.Continuous.Law.Scalar context) :
    Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
  let recipVal : Val context (.real .nonneg) := ch% Code.weightQuotient 1 Renaming.id mass.value
  let recipSafe : Safe recipVal Measure.Set.univ :=
    weightQuotient_safe (Safe.literal _ _) mass.safe
  Hom.comp finiteWeight
    (Hom.comp (meaning recipVal recipSafe)
      (Hom.comp encode (QuasiBorel.Space.second (space ty) X)))

private theorem reciprocalWeightHom_apply {context : Ctx} {ty : Ty} {X : Core.Law.QSpace}
    (encode : Hom X (environment context))
    (mass : Exact.Law.Continuous.Law.Scalar context)
    (y : (space ty).Carrier) (x : X.Carrier) :
    reciprocalWeightHom encode mass (y, x) =
      ENNReal.finite (NNReal.div NNReal.one (mass.eval (encode x))) := by
  let recipVal : Val context (.real .nonneg) := ch% Code.weightQuotient 1 Renaming.id mass.value
  let recipSafe : Safe recipVal Measure.Set.univ :=
    weightQuotient_safe (Safe.literal _ _) mass.safe
  change ENNReal.finite (meaning recipVal recipSafe (encode x)) = _
  rw [weightQuotient_meaning _ Renaming.id mass.value recipSafe (Safe.literal _ _) mass.safe
      (encode x) (encode x) (fun _ => rfl),
    Safe.Rules.literal_apply]
  have hOne : Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg)
      ⟨1, by decide⟩ = NNReal.one := NNReal.ofRat_one
  rw [hOne, NNReal.one_mul]
  rfl

/-- Norm-D at arbitrary QBS encoding and result type (scalar delivery). -/
@[macro_inline, algorithm, trust_claim] def normalizeDensityAt {X : Core.Law.QSpace}
    {context : Ctx} {ty : Ty} {encode : Hom X (environment context)}
    {body : Code context .sfin ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (bodyDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) body)
    (bodyMass : Exact.Law.Continuous.Law.IntegralAnswer encode body (fun _ => ENNReal.one)) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference)
      (Code.promote (Code.normalizeOk body)) where
  exhibit :=
    ⟨Code.weightQuotient bodyDensity.exhibit.value Renaming.id (bodyMass.exhibit.value.weaken ty),
      Code.weightQuotient_pure bodyDensity.exhibit.executable
        ((Phrase.admitted_rename bodyMass.exhibit.value _).trans bodyMass.exhibit.executable)⟩
  holds := by
    obtain ⟨_, bodyWitness, ⟨bodySafe, rfl⟩, bodySat, bodyReal⟩ := bodyDensity.holds
    let bodyW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := bodyWitness
    let massScalar : Exact.Law.Continuous.Law.Scalar context := bodyMass.exhibit
    let exhibit : Exact.Law.Continuous.Law.Scalar (ty :: context) :=
      ⟨Code.weightQuotient bodyDensity.exhibit.value Renaming.id (massScalar.value.weaken ty),
        Code.weightQuotient_pure bodyDensity.exhibit.executable
          ((Phrase.admitted_rename massScalar.value _).trans massScalar.executable)⟩
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (QuasiBorel.Space.pair bodyW (reciprocalWeightHom encode massScalar))
    refine ⟨_, witness, Core.Law.lawDenotation _ safe, fun x => ?_, fun x y => ?_⟩
    · apply SFinite.Law.ext
      have ready := Safe.promote_normalizeOk_ready safe bodySafe (encode x)
      have total : (meaning body bodySafe (encode x)).val Measure.Set.univ =
          ENNReal.finite (massScalar.eval (encode x)) :=
        (bodyMass.mass bodySafe x).symm
      have bodyRec : Measure.IsDensity (meaning body bodySafe (encode x)).val (reference x).val
          (Density.Law.sectionWeight bodyW x) := by
        change (meaning body bodySafe (encode x)).val = _
        erw [bodySat x, SFinite.weight_val]
      rw [SFinite.weight_val]
      change (Laws.embed .prob (space ty)
          (meaning (Code.promote (Code.normalizeOk body)) safe (encode x))).val =
        (reference x).val.withDensity (fun y => Density.Law.sectionWeight witness x y)
      erw [Safe.Normalize.promote_normalizeOk_apply body safe bodySafe (encode x) ready]
      have hSec : (fun y => Density.Law.sectionWeight witness x y) =
          fun y => ENNReal.mul (Density.Law.sectionWeight bodyW x y)
            (ENNReal.finite (NNReal.div NNReal.one (massScalar.eval (encode x)))) := by
        funext y
        change ENNReal.mul (bodyW (y, x)) (reciprocalWeightHom encode massScalar (y, x)) = _
        rw [reciprocalWeightHom_apply]
        rfl
      rw [hSec]
      exact Kernel.density_normalize bodyRec
        (SFinite.weight_measurable (Density.Law.sectionWeight bodyW x)) ready total
    · change ENNReal.finite (meaning exhibit.value exhibit.safe (y, encode x)) =
        ENNReal.mul (bodyW (y, x)) (reciprocalWeightHom encode massScalar (y, x))
      rw [reciprocalWeightHom_apply]
      have weakSafe : Safe (massScalar.value.weaken ty) Measure.Set.univ :=
        Safe.rename massScalar.value (Renaming.weaken ty) massScalar.safe
      rw [weightQuotient_meaning bodyDensity.exhibit.value Renaming.id
          (massScalar.value.weaken ty) exhibit.safe bodyDensity.exhibit.safe weakSafe
          (y, encode x) (y, encode x) (fun _ => rfl),
        Safe.Meaning.weaken (bound := ty) massScalar.value massScalar.safe weakSafe
          y (encode x),
        ← ENNReal.finite_mul_finite]
      erw [bodyReal x y]
      rfl

/-- Norm-D at arbitrary QBS encoding and result type (code delivery). -/
@[macro_inline, algorithm, trust_claim] def normalizeDensityCodeAt {X : Core.Law.QSpace}
    {context : Ctx} {ty : Ty} {encode : Hom X (environment context)}
    {body : Code context .sfin ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ := by safe)
    (bodyDensity : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) body)
    (bodyMass : Exact.Law.Continuous.Law.IntegralAnswer encode body (fun _ => ENNReal.one)) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference)
      (Code.promote (Code.normalizeOk body)) where
  exhibit := divideDensityCode bodyDensity.exhibit bodyMass.exhibit.value
  holds := by
    obtain ⟨_, bodyWitness, ⟨bodySafe, rfl⟩, bodySat, bodyCodeSafe, bodyReal⟩ := bodyDensity.holds
    let bodyW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := bodyWitness
    let massScalar : Exact.Law.Continuous.Law.Scalar context := bodyMass.exhibit
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (QuasiBorel.Space.pair bodyW (reciprocalWeightHom encode massScalar))
    let massDouble := (massScalar.value.weaken ty).weaken (.real .nonneg)
    have massWeakSafe : Safe (massScalar.value.weaken ty) Measure.Set.univ :=
      Safe.rename massScalar.value (Renaming.weaken ty) massScalar.safe
    have massDoubleSafe : Safe massDouble Measure.Set.univ :=
      Safe.rename _ (Renaming.weaken (.real .nonneg)) massWeakSafe
    have quotSafe : Safe (Code.weightQuotient (.var .head) Renaming.id massDouble) Measure.Set.univ :=
      weightQuotient_safe (Safe.var .head) massDoubleSafe
    have exhibitSafe : Safe (divideDensityCode bodyDensity.exhibit massScalar.value)
        Measure.Set.univ :=
      Safe.bind bodyCodeSafe (Safe.ret quotSafe)
    refine ⟨_, witness, Core.Law.lawDenotation _ safe, fun x => ?_, exhibitSafe, fun x y => ?_⟩
    · apply SFinite.Law.ext
      have ready := Safe.promote_normalizeOk_ready safe bodySafe (encode x)
      have total : (meaning body bodySafe (encode x)).val Measure.Set.univ =
          ENNReal.finite (massScalar.eval (encode x)) :=
        (bodyMass.mass bodySafe x).symm
      have bodyRec : Measure.IsDensity (meaning body bodySafe (encode x)).val (reference x).val
          (Density.Law.sectionWeight bodyW x) := by
        change (meaning body bodySafe (encode x)).val = _
        erw [bodySat x, SFinite.weight_val]
      rw [SFinite.weight_val]
      change (Laws.embed .prob (space ty)
          (meaning (Code.promote (Code.normalizeOk body)) safe (encode x))).val =
        (reference x).val.withDensity (fun y => Density.Law.sectionWeight witness x y)
      erw [Safe.Normalize.promote_normalizeOk_apply body safe bodySafe (encode x) ready]
      have hSec : (fun y => Density.Law.sectionWeight witness x y) =
          fun y => ENNReal.mul (Density.Law.sectionWeight bodyW x y)
            (ENNReal.finite (NNReal.div NNReal.one (massScalar.eval (encode x)))) := by
        funext y
        change ENNReal.mul (bodyW (y, x)) (reciprocalWeightHom encode massScalar (y, x)) = _
        rw [reciprocalWeightHom_apply]
        rfl
      rw [hSec]
      exact Kernel.density_normalize bodyRec
        (SFinite.weight_measurable (Density.Law.sectionWeight bodyW x)) ready total
    · obtain ⟨w, hLaw, hFin⟩ := bodyReal x y
      refine ⟨NNReal.mul w (NNReal.div NNReal.one (massScalar.eval (encode x))), ?_, ?_⟩
      · apply Laws.embed_injective .prob (space (.real .nonneg))
        unfold divideDensityCode
        erw [bind_embed_everywhere bodyDensity.exhibit _ exhibitSafe bodyCodeSafe (Safe.ret quotSafe)
            (y, encode x),
          hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (.ret (Code.weightQuotient (.var .head) Renaming.id massDouble))
              (Safe.ret quotSafe) (w, y, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ (Safe.ret quotSafe) quotSafe (w, y, encode x),
          weightQuotient_meaning (.var .head) Renaming.id massDouble quotSafe (Safe.var .head)
            massDoubleSafe (w, y, encode x) (w, y, encode x) (fun _ => rfl),
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head (Safe.var .head)
            (w, y, encode x),
          Safe.Meaning.weaken (bound := .real .nonneg) (massScalar.value.weaken ty)
            massWeakSafe massDoubleSafe w (y, encode x),
          Safe.Meaning.weaken (bound := ty) massScalar.value massScalar.safe
            massWeakSafe y (encode x)]
        rfl
      · change ENNReal.finite (NNReal.mul w (NNReal.div NNReal.one (massScalar.eval (encode x)))) =
          ENNReal.mul (bodyW (y, x)) (reciprocalWeightHom encode massScalar (y, x))
        rw [reciprocalWeightHom_apply, ← ENNReal.finite_mul_finite, hFin]

end LawDensity

end RePPL.Inference.Weighted.Cells.Normalize
