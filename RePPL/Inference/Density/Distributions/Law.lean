module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Density.Combinators
public import RePPL.Inference.Density.Distributions.Normal
public import RePPL.Inference.Density.Distributions.NormalDirect
public import RePPL.Inference.Density.Distributions.Exponential
public import RePPL.Inference.Density.Distributions.GammaRealizer
public import RePPL.Inference.Density.Distributions.BetaRealizer
public import RePPL.Distributions.Normal.Likelihood
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Distributions.Prelude.BernoulliLaw
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Distribution densities at the law

This module lifts distribution density certificates onto quasi-Borel s-finite
laws (`Density.Law.densityAt` / `Density.Law.densityCodeAt`) at arbitrary
(including higher-order) contexts.

Each distribution lives in a small closed first-order parameter context `Δ`, so
its closed density answer (`*BaseAt`) is constructed once against its stock
reference law on `Hom.identity (environment Δ)`. `Combinators.substAt` pulls
that closed answer back along any pure substitution `sub : Substitution Δ context`
into an arbitrary context, covering both surface `ch%` calls and `Phrase.call`
without a `FirstOrderContext context` premise. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Law

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real (volume volumeSFinite)
open Probability.Real (ENNReal NNReal)
open Probability.Real.Construction
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Exact.Plan Exact.Encoded
open Density.Law (densityAt densityCodeAt scalarToCode lebesgueLaw stockLaw)
open Density.Combinators (substAt)

/-- Distribution density rules sit above general structural combinators and
below explicit certificates. -/
def distributionDensityRank : Core.Rules.PolicyRank := { category := .exact, value := 1300 }

/-- Convert a closed first-order `ChurchDensityAnswer` on `Encoding.closed env`
with a constant s-finite reference measure into a QBS-law `densityAt` answer on
`Hom.identity (environment Δ)`. -/
@[macro_inline, trust_claim] noncomputable def ofClosedFirstOrder
    {Δ : Ctx} {env : FirstOrderContext Δ} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {program : Code Δ grade ty} {ref : Measure result.space} (refFinite : Measure.SFinite ref)
    (answer : ChurchDensityAnswer env.space env result grade program
      (Kernel.const env.space ref) (Encoding.closed env)) :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment Δ)) ty (fun _ => ofMeasure result ref refFinite))
      program :=
  Density.Law.reindex (toAtomicEnvironmentHom env)
    (fun input => ofAtomicEnvironment_toAtomicEnvironment env input)
    (Density.Kernel.toLaw answer fun _ => refFinite)

/-- Stock Lebesgue reference law on the positive reals `ℝ>0`. -/
noncomputable abbrev positiveLaw : SFinite.Law (space (.real .positive)) :=
  ofMeasure (.real .positive)
    (volume.comap (Ch.Carrier.Stock.Real.refinedInclusion .positive))
    (volumeSFinite.comap (Ch.Carrier.Stock.Real.refinedInclusion .positive))

/-- Stock Lebesgue reference law on the unit interval `𝕀`. -/
noncomputable abbrev unitIntervalLaw : SFinite.Law (space (.real .unitInterval)) :=
  ofMeasure (.real .unitInterval)
    (volume.comap (Ch.Carrier.Stock.Real.refinedInclusion .unitInterval))
    (volumeSFinite.comap (Ch.Carrier.Stock.Real.refinedInclusion .unitInterval))

/-- Stock counting reference law on the Booleans `𝔹`. -/
noncomputable abbrev boolLaw : SFinite.Law (space .bool) :=
  ofMeasure .bool
    (Measure.countingOn Countable.Enumeration.bool.decode Countable.Enumeration.bool.encode
      Countable.Enumeration.bool.decode_encode Countable.Enumeration.bool.encode_decode)
    (Measure.countingOnSigmaFinite Countable.Enumeration.bool.decode Countable.Enumeration.bool.encode
      Countable.Enumeration.bool.decode_encode Countable.Enumeration.bool.encode_decode).toSFinite

section Base

theorem normalEnv : FirstOrderContext [.real .positive, .real .all] :=
  ⟨.real .positive, .real .all, True.intro⟩

/-- Closed QBS-law density answer for `Prelude.Normal.normal` against Lebesgue
measure on `ℝ`. -/
@[trust_claim] noncomputable def normalBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .positive, .real .all])) (.real .all)
        (fun _ => lebesgueLaw))
      RePPL.Distributions.Prelude.Normal.normal := by
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation normalEnv (.real .all)
      RePPL.Distributions.Prelude.Normal.normal :=
    ⟨RePPL.Distributions.Prelude.Normal.normal_safe⟩
  let densVal : Val [.real .all, .real .positive, .real .all] (.real .nonneg) :=
    .unary (.widen (e := .nonneg) rfl) RePPL.Distributions.Normal.Likelihood.normalDensity
  have densPure : Core.Pure densVal := rfl
  let densChurch : ChurchValue (FirstOrderContext.cons (.real .all) normalEnv) (.real .nonneg) :=
    ⟨densVal, ⟨densPure, Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) _ densPure⟩⟩
  refine ofClosedFirstOrder (env := normalEnv) (result := .real .all)
    Ch.Carrier.Stock.Real.real.finite ⟨densChurch, ?_⟩
  refine law_view_of reading
    ⟨fun params x => ENNReal.finite (densChurch.eval (x, params)), ⟨?_, fun params => ?_⟩,
      fun _ _ => rfl⟩
  · exact ennreal_of_nnreal_measurable
      (MeasurableMap.comp densChurch.evidence.measurable
        (Exact.Presentation.stepInput_measurable (.real .all)
          (Encoding.closed normalEnv).encode (Encoding.closed normalEnv).measurable))
  · obtain ⟨sigma, mu, ⟨⟩⟩ := params
    rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel (sigma, mu, ())) Ch.Carrier.Stock.Real.real.measure _
    rw [RePPL.Distributions.Prelude.Normal.normal_kernel reading sigma mu]
    have reads : (fun x : base.Refined .all => ENNReal.finite (densChurch.eval (x, sigma, mu, PUnit.unit))) =
        fun x : base.Refined .all =>
          RePPL.Distributions.Normal.densityCertificate.density
            (RePPL.Distributions.Normal.decode
              (mu, BinaryOp.eval base (.mul rfl) sigma sigma)) x.val := by
      funext x
      have ev := RePPL.Distributions.Normal.Likelihood.normalDensity_eval rfl x sigma mu
      simp only [ChurchValue.eval, densChurch, densVal, phrase_eval,
        RePPL.Distributions.Normal.densityCertificate, RePPL.Distributions.Normal.density,
        RePPL.Distributions.Normal.decode]
      exact congrArg ENNReal.finite ev
    exact Eq.mpr (congrArg (Measure.IsDensity _ _) reads)
      (RePPL.Distributions.Normal.Density.realDensity
        (RePPL.Distributions.Normal.densityCertificate.reconstruct _)
        (Kernel.jointly_measurable_slice
          RePPL.Distributions.Normal.densityCertificate.density_measurable _))

/-- Closed QBS-law density answer for `Polar.Family.Kernel.gaussian` against
Lebesgue measure on `ℝ`. -/
@[trust_claim] noncomputable def gaussianBaseAt :
    Core.Law.LawAnswer
      (densityAt
        (Hom.identity (environment [RePPL.Distributions.Normal.Polar.Proposal.parameterType]))
        (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian := by
  let env := RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .all)
      RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian :=
    ⟨RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe⟩
  let cert := RePPL.Distributions.Normal.Density.gaussianCertificate reading
    (Encoding.closed env).encode (Encoding.closed env).measurable
  let dens := Density.Densities.Gaussian.gaussianWeightValue
    (RePPL.Distributions.Normal.Density.gaussianPoint (environment := env))
    RePPL.Distributions.Normal.Density.gaussianHeadMean
    RePPL.Distributions.Normal.Density.gaussianHeadVariance
  refine ofClosedFirstOrder (env := env) (result := .real .all)
    Ch.Carrier.Stock.Real.real.finite ⟨dens, ?_⟩
  refine law_view_of reading ⟨cert.density, ⟨cert.density_measurable, cert.reconstruct⟩,
    fun parameter value => ?_⟩
  rw [Density.Densities.Gaussian.gaussianWeightValue_eval,
    RePPL.Distributions.Normal.Density.gaussianPoint_eval (environment := env)]
  simp only [RePPL.Distributions.Normal.Density.gaussianHeadMean,
    RePPL.Distributions.Normal.Density.gaussianHeadVariance, ChurchValue.eval, phrase_eval, Var.get]
  rfl

/-- Closed QBS-law density answer for `Normal.Direct.Code.gaussianDirect`
against Lebesgue measure on `ℝ`. -/
@[trust_claim] noncomputable def gaussianDirectBaseAt :
    Core.Law.LawAnswer
      (densityAt
        (Hom.identity (environment [RePPL.Distributions.Normal.Polar.Proposal.parameterType]))
        (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Normal.Direct.Code.gaussianDirect := by
  let env := RePPL.Distributions.Normal.Direct.Code.parameterEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .all)
      RePPL.Distributions.Normal.Direct.Code.gaussianDirect :=
    ⟨RePPL.Distributions.Normal.Direct.Law.gaussianDirect_safe⟩
  let dens := Density.Densities.Gaussian.gaussianWeightValue
    (RePPL.Distributions.Normal.Density.gaussianPoint (environment := env))
    RePPL.Distributions.Normal.Density.gaussianHeadMean
    RePPL.Distributions.Normal.Density.gaussianHeadVariance
  refine ofClosedFirstOrder (env := env) (result := .real .all)
    Ch.Carrier.Stock.Real.real.finite ⟨dens, ?_⟩
  refine law_view_of reading
    ⟨RePPL.Distributions.Normal.Density.gaussianDensityReadingAt (Encoding.closed env).encode,
      ⟨(RePPL.Distributions.Normal.Density.gaussianCertificate
          ⟨RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe⟩
          (Encoding.closed env).encode (Encoding.closed env).measurable).density_measurable,
        fun parameter => ?_⟩,
      fun parameter value => ?_⟩
  · obtain ⟨argument, ⟨⟩⟩ := parameter
    rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel (argument, ())) Ch.Carrier.Stock.Real.real.measure _
    rw [RePPL.Distributions.Normal.Direct.Law.gaussianDirect_kernel_raw reading argument]
    exact RePPL.Distributions.Normal.Density.realDensity
      (RePPL.Distributions.Normal.densityCertificate.reconstruct _)
      (Kernel.jointly_measurable_slice
        RePPL.Distributions.Normal.densityCertificate.density_measurable _)
  · rw [Density.Densities.Gaussian.gaussianWeightValue_eval,
      RePPL.Distributions.Normal.Density.gaussianPoint_eval (environment := env)]
    simp only [RePPL.Distributions.Normal.Density.gaussianHeadMean,
      RePPL.Distributions.Normal.Density.gaussianHeadVariance, ChurchValue.eval, phrase_eval,
      Var.get]
    rfl

/-- Closed QBS-law density answer for `Exponential.Code.exponential` against
Lebesgue measure on `ℝ`. -/
@[trust_claim] noncomputable def exponentialBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .positive])) (.real .all)
        (fun _ => lebesgueLaw))
      RePPL.Distributions.Exponential.Code.exponential := by
  let env := RePPL.Distributions.Exponential.Law.rateEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .all)
      RePPL.Distributions.Exponential.Code.exponential :=
    ⟨RePPL.Distributions.Exponential.Law.exponential_safe⟩
  let rateVal : ChurchValue env (.real .positive) :=
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let dens := Exponential.density rateVal
  refine ofClosedFirstOrder (env := env) (result := .real .all)
    Ch.Carrier.Stock.Real.real.finite ⟨dens, ?_⟩
  refine law_view_of reading
    ⟨fun params x =>
        ENNReal.finite (Probability.Analysis.Gamma.density Dedekind.one params.1.val x.val),
      ⟨(Exponential.densityCertificate.precomp Prod.fst
          (Space.first_measurable (FirstOrder.real .positive).space
            (Space.discrete Unit))).density_measurable,
        fun params => ?_⟩,
      fun params x => ?_⟩
  · rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel params) Ch.Carrier.Stock.Real.real.measure _
    rw [RePPL.Distributions.Exponential.Law.exponential_kernel_self reading params]
    exact Exponential.densityCertificate.reconstruct params.1
  · exact (Exponential.density_eval rateVal x params).trans
      (by simp [rateVal, ChurchValue.eval, phrase_eval, Var.get])

theorem gamma_inclusion_eq :
    ofMeasure (.real .positive) (volume.comap RePPL.Distributions.Gamma.Code.inclusion)
        (volumeSFinite.comap RePPL.Distributions.Gamma.Code.inclusion) =
      positiveLaw := by
  apply lawMeasure_injective .sfin (.real .positive)
  rw [lawMeasure_ofMeasure, lawMeasure_ofMeasure]
  rfl

/-- Closed QBS-law density answer for `Gamma.Code.gamma` against Lebesgue
measure on `ℝ>0`. -/
@[trust_claim] noncomputable def gammaBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .positive, .real .positive])) (.real .positive)
        (fun _ => positiveLaw))
      RePPL.Distributions.Gamma.Code.gamma := by
  let env := RePPL.Distributions.Gamma.Code.gammaEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .positive)
      RePPL.Distributions.Gamma.Code.gamma :=
    ⟨RePPL.Distributions.Gamma.Boost.gamma_safe⟩
  let shapeVal : ChurchValue env (.real .positive) :=
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let rateVal : ChurchValue env (.real .positive) :=
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let dens := GammaRealizer.density shapeVal rateVal
  refine Density.Law.congrRef (fun _ => gamma_inclusion_eq) ?_
  refine ofClosedFirstOrder (env := env) (result := .real .positive)
    (volumeSFinite.comap RePPL.Distributions.Gamma.Code.inclusion) ⟨dens, ?_⟩
  refine law_view_of reading
    ⟨Gamma.densityCertificate.density,
      ⟨Gamma.densityCertificate.density_measurable, fun params => ?_⟩,
      fun params point => ?_⟩
  · obtain ⟨rate, shape, ⟨⟩⟩ := params
    rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel (rate, shape, ())) _ _
    rw [RePPL.Distributions.Gamma.BoostKernel.gamma_kernel_raw reading rate shape]
    exact Gamma.densityCertificate.reconstruct (rate, shape, ())
  · exact (congrArg ENNReal.finite (GammaRealizer.density_eval shapeVal rateVal point params)).trans
      (by simp [shapeVal, rateVal, ChurchValue.eval, phrase_eval, Var.get]; rfl)

/-- Closed QBS-law density answer for `Beta.Code.gammaRatio` against Lebesgue
measure on `ℝ>0`. -/
@[trust_claim] noncomputable def gammaRatioBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .positive, .real .positive])) (.real .positive)
        (fun _ => positiveLaw))
      RePPL.Distributions.Beta.Code.gammaRatio := by
  let env := RePPL.Distributions.Beta.Code.betaEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .positive)
      RePPL.Distributions.Beta.Code.gammaRatio :=
    ⟨RePPL.Distributions.Beta.Law.gammaRatio_safe⟩
  let firstVal : ChurchValue env (.real .positive) :=
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let secondVal : ChurchValue env (.real .positive) :=
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let dens := BetaRealizer.density firstVal secondVal
  refine Density.Law.congrRef (fun _ => gamma_inclusion_eq) ?_
  refine ofClosedFirstOrder (env := env) (result := .real .positive)
    (volumeSFinite.comap RePPL.Distributions.Gamma.Code.inclusion) ⟨dens, ?_⟩
  refine law_view_of reading
    ⟨Beta.densityCertificate.density,
      ⟨Beta.densityCertificate.density_measurable, fun params => ?_⟩,
      fun params point => ?_⟩
  · obtain ⟨second, first, ⟨⟩⟩ := params
    rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel (second, first, ())) _ _
    rw [RePPL.Distributions.Beta.Law.gammaRatio_kernel_raw reading second first]
    exact Beta.densityCertificate.reconstruct (second, first, ())
  · exact (BetaRealizer.density_eval firstVal secondVal point params).trans
      (by simp [firstVal, secondVal, ChurchValue.eval, phrase_eval, Var.get]; rfl)

theorem beta_unitInclusion_eq :
    ofMeasure (.real .unitInterval) (volume.comap RePPL.Distributions.Beta.Code.unitInclusion)
        (volumeSFinite.comap RePPL.Distributions.Beta.Code.unitInclusion) =
      unitIntervalLaw := by
  apply lawMeasure_injective .sfin (.real .unitInterval)
  rw [lawMeasure_ofMeasure, lawMeasure_ofMeasure]
  rfl

/-- Closed QBS-law density answer for `Beta.Code.beta` against Lebesgue measure
on `𝕀`. -/
@[trust_claim] noncomputable def betaBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .positive, .real .positive]))
        (.real .unitInterval) (fun _ => unitIntervalLaw))
      RePPL.Distributions.Beta.Code.beta := by
  let env := RePPL.Distributions.Beta.Code.betaEnvironment
  let reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.real .unitInterval)
      RePPL.Distributions.Beta.Code.beta :=
    ⟨RePPL.Distributions.Beta.Law.beta_safe⟩
  let firstVal : ChurchValue env (.real .positive) :=
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let secondVal : ChurchValue env (.real .positive) :=
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
  let dens := BetaRealizer.unitDensity firstVal secondVal
  refine Density.Law.congrRef (fun _ => beta_unitInclusion_eq) ?_
  refine ofClosedFirstOrder (env := env) (result := .real .unitInterval)
    (volumeSFinite.comap RePPL.Distributions.Beta.Code.unitInclusion) ⟨dens, ?_⟩
  refine law_view_of reading
    ⟨Beta.unitDensityCertificate.density,
      ⟨Beta.unitDensityCertificate.density_measurable, fun params => ?_⟩,
      fun params point => ?_⟩
  · obtain ⟨second, first, ⟨⟩⟩ := params
    rw [Kernel.precomp_apply]
    change Measure.IsDensity (reading.kernel (second, first, ())) _ _
    rw [RePPL.Distributions.Beta.Law.beta_kernel_raw reading second first]
    exact Beta.unitDensityCertificate.reconstruct (second, first, ())
  · exact (BetaRealizer.unitDensity_eval firstVal secondVal point params).trans
      (by simp [firstVal, secondVal, ChurchValue.eval, phrase_eval, Var.get]; rfl)

theorem outcomes_eq_boolLaw :
    RePPL.Distributions.Prelude.Bernoulli.outcomes = boolLaw := by
  apply RePPL.Distributions.Prelude.Bernoulli.bool_law_ext
  intro outcome
  have leftEq : RePPL.Distributions.Prelude.Bernoulli.outcomes.val (Set.singleton outcome) =
      ENNReal.one := by
    have w := RePPL.Distributions.Prelude.Bernoulli.weight_outcomes_at
      (Hom.constant (space .bool) SFinite.weightSpace ENNReal.one) outcome
    rw [SFinite.weight_one] at w
    exact w
  have rightEq : boolLaw.val (Set.singleton outcome) = ENNReal.one := by
    have eq1 : boolLaw.val (Set.singleton outcome) =
        lawMeasure .sfin .bool boolLaw (Set.singleton outcome) := by
      rw [lawMeasure_eq]
      exact (Measure.map_apply boolLaw.val (Space.Comparison.toAtomic .bool)
        (toAtomic_measurable .bool) (Space.discrete_measurable (Set.singleton outcome))).symm
    rw [eq1, lawMeasure_ofMeasure]
    exact Ch.Carrier.Stock.Discrete.discrete_singleton Countable.Enumeration.bool outcome
  exact leftEq.trans rightEq.symm

/-- Closed QBS-law density answer for `Prelude.Bernoulli.bernoulli` against
counting measure on `𝔹`. -/
@[trust_claim] noncomputable def bernoulliBaseAt :
    Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.real .unitInterval])) .bool (fun _ => boolLaw))
      RePPL.Distributions.Prelude.Bernoulli.bernoulli := by
  let densVal : Val [.bool, .real .unitInterval] (.real .nonneg) :=
    .ite (.var .head)
      (.unary (.widen (d := .unitInterval) (e := .nonneg) rfl) (.var (.tail .head)))
      (.unary .clamp (.binary .sub (.rat .all ⟨1, rfl⟩)
        (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var (.tail .head)))))
  have densPure : Core.Pure densVal := rfl
  let densScalar : Exact.Law.Continuous.Law.Scalar [.bool, .real .unitInterval] :=
    ⟨densVal, densPure⟩
  refine ⟨densScalar, _, Density.Law.scalarWeight densScalar,
    Core.Law.lawDenotation _ RePPL.Distributions.Prelude.Bernoulli.bernoulli_safe, fun x => ?_,
    fun _ _ => rfl⟩
  obtain ⟨p, ⟨⟩⟩ := x
  refine (RePPL.Distributions.Prelude.Bernoulli.bernoulli_law p).trans ?_
  rw [outcomes_eq_boolLaw]
  apply congrArg (fun w => SFinite.weight w boolLaw)
  apply Hom.ext
  intro b
  have trueSafe : Safe (.unary (.widen (d := .unitInterval) (e := .nonneg) rfl) (.var (.tail .head)) :
      Val [.bool, .real .unitInterval] (.real .nonneg)) Set.univ :=
    Safe.unary _ (Safe.var _)
  have falseSubSafe : Safe (.binary .sub (.rat .all ⟨1, rfl⟩)
      (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var (.tail .head))) :
      Val [.bool, .real .unitInterval] (.real .all)) Set.univ :=
    Safe.binary .sub (Safe.literal _ _) (Safe.unary _ (Safe.var _))
  have falseSafe : Safe (.unary .clamp (.binary .sub (.rat .all ⟨1, rfl⟩)
      (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var (.tail .head)))) :
      Val [.bool, .real .unitInterval] (.real .nonneg)) Set.univ :=
    Safe.unary .clamp falseSubSafe
  have iteSafe : Safe densVal Set.univ := Safe.ite (Safe.var _) trueSafe falseSafe
  change RePPL.Distributions.Prelude.Bernoulli.chance p b =
    ENNReal.finite (Safe.Meaning.meaning densVal iteSafe (b, p, ()))
  rw [Safe.Values.ite_apply _ _ _ iteSafe (Safe.var _) trueSafe falseSafe (b, p, ()),
    Safe.Values.var_apply]
  cases b with
  | true =>
      dsimp only [cond]
      rw [Safe.Values.unary_apply _ _ trueSafe (Safe.var _), Safe.Values.var_apply]
      exact ENNReal.ofReal_of_nonnegative p.property.1
  | false =>
      change RePPL.Distributions.Prelude.Bernoulli.chance p false =
        ENNReal.finite (Safe.Meaning.meaning
          (.unary .clamp (.binary .sub (.rat .all ⟨1, rfl⟩)
            (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var (.tail .head)))))
          falseSafe (false, p, ()))
      rw [Safe.Values.unary_apply _ _ falseSafe falseSubSafe,
        Safe.Values.binary_apply .sub _ _ falseSubSafe (Safe.literal _ _) (Safe.unary _ (Safe.var _)),
        Safe.Rules.literal_apply (context := [.bool, .real .unitInterval]) (.real .all) ⟨1, rfl⟩ _ (false, p, ()),
        Safe.Values.unary_apply _ _ (Safe.unary _ (Safe.var _)) (Safe.var _),
        Safe.Values.var_apply]
      change ENNReal.ofReal (Dedekind.sub Dedekind.one p.val) =
        ENNReal.finite (NNReal.ofReal (Dedekind.sub (Dedekind.selection.ofRat 1) p.val))
      rw [Dedekind.ofRat_one]
      rfl

end Base

section Rules

variable {X : Core.Law.QSpace} {context : Ctx} {encode : Hom X (environment context)}

/-- Law-level code density rule for any call to `normal` in any (including
higher-order) context against Lebesgue measure on `ℝ`. -/
@[api rules, algorithm distributionDensityRank, trust_claim] noncomputable def normalSubstDensityCodeAt
    {sub : Substitution [.real .positive, .real .all] context}
    (scalePure : Core.Pure (sub Var.head) := by rfl)
    (meanPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Prelude.Normal.normal.subst sub) :=
  scalarToCode (substAt normalBaseAt sub fun {_} v => match v with
    | .head => scalePure
    | .tail .head => meanPure
    | .tail (.tail v) => nomatch v)

/-- Law-level code density rule for `normal` in its own context. -/
@[api rules, algorithm distributionDensityRank, trust_claim] noncomputable def normalDensityCodeAt
    {encode : Hom X (environment [.real .positive, .real .all])} :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Prelude.Normal.normal :=
  scalarToCode (Density.Law.reindex encode (fun _ => rfl) normalBaseAt)

/-- Law-level code density rule for any call to `gaussian` in any (including
higher-order) context against Lebesgue measure on `ℝ`. -/
@[api rules, algorithm distributionDensityRank, trust_claim] noncomputable def gaussianSubstDensityCodeAt
    {sub : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context}
    (argPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst sub) :=
  scalarToCode (substAt gaussianBaseAt sub fun {_} v => match v with
    | .head => argPure
    | .tail v => nomatch v)

/-- Law-level code density rule for any call to `gaussianDirect` in any
(including higher-order) context against Lebesgue measure on `ℝ`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def gaussianDirectSubstDensityCodeAt
    {sub : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context}
    (argPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Normal.Direct.Code.gaussianDirect.subst sub) :=
  scalarToCode (substAt gaussianDirectBaseAt sub fun {_} v => match v with
    | .head => argPure
    | .tail v => nomatch v)

/-- Law-level code density rule for any call to `exponential` in any (including
higher-order) context against Lebesgue measure on `ℝ`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def exponentialSubstDensityCodeAt
    {sub : Substitution [.real .positive] context}
    (ratePure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Exponential.Code.exponential.subst sub) :=
  scalarToCode (substAt exponentialBaseAt sub fun {_} v => match v with
    | .head => ratePure
    | .tail v => nomatch v)

/-- Law-level code density rule for `exponential` in its own context. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def exponentialDensityCodeAt
    {encode : Hom X (environment [.real .positive])} :
    Core.Law.LawAnswer (densityCodeAt encode (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Exponential.Code.exponential :=
  scalarToCode (Density.Law.reindex encode (fun _ => rfl) exponentialBaseAt)

/-- Law-level code density rule for any call to `gamma` in any (including
higher-order) context against Lebesgue measure on `ℝ>0`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def gammaSubstDensityCodeAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (ratePure : Core.Pure (sub Var.head) := by rfl)
    (shapePure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .positive) (fun _ => positiveLaw))
      (RePPL.Distributions.Gamma.Code.gamma.subst sub) :=
  scalarToCode (substAt gammaBaseAt sub fun {_} v => match v with
    | .head => ratePure
    | .tail .head => shapePure
    | .tail (.tail v) => nomatch v)

/-- Law-level code density rule for any call to `gammaRatio` in any (including
higher-order) context against Lebesgue measure on `ℝ>0`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def gammaRatioSubstDensityCodeAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (secondPure : Core.Pure (sub Var.head) := by rfl)
    (firstPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .positive) (fun _ => positiveLaw))
      (RePPL.Distributions.Beta.Code.gammaRatio.subst sub) :=
  scalarToCode (substAt gammaRatioBaseAt sub fun {_} v => match v with
    | .head => secondPure
    | .tail .head => firstPure
    | .tail (.tail v) => nomatch v)

/-- Law-level code density rule for any call to `beta` in any (including
higher-order) context against Lebesgue measure on `𝕀`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def betaSubstDensityCodeAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (secondPure : Core.Pure (sub Var.head) := by rfl)
    (firstPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode (.real .unitInterval) (fun _ => unitIntervalLaw))
      (RePPL.Distributions.Beta.Code.beta.subst sub) :=
  scalarToCode (substAt betaBaseAt sub fun {_} v => match v with
    | .head => secondPure
    | .tail .head => firstPure
    | .tail (.tail v) => nomatch v)

/-- Law-level code density rule for any call to `bernoulli` in any (including
higher-order) context against counting measure on `𝔹`. -/
@[api rules, algorithm distributionDensityRank, trust_claim]
noncomputable def bernoulliSubstDensityCodeAt
    {sub : Substitution [.real .unitInterval] context}
    (probPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode .bool (fun _ => boolLaw))
      (RePPL.Distributions.Prelude.Bernoulli.bernoulli.subst sub) :=
  scalarToCode (substAt bernoulliBaseAt sub fun {_} v => match v with
    | .head => probPure
    | .tail v => nomatch v)

end Rules

end RePPL.Inference.Density.Distributions.Law
