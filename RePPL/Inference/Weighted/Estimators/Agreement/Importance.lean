module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.Estimators.Agreement
public import RePPL.Inference.Weighted.Estimators.Importance
meta import Trust.Claim

@[expose] public section

/-! Agreement through the importance template.

The importance step from a sampler `s` and density code `c` draws `x` from `s`
and pairs it with a weight drawn from `c` at `x`. The barycenter of its weighted
draws is `s`'s law with `c`'s mean weight as density
(`barycenter_importanceStep`). So when `s` is an exact sampler of the proposal
`q`, the step answers the model's weighted sampler request exactly when `c`
answers the model's density estimate request against `q`'s law
(`importance_answers_iff`). The template's density premise is then necessary
for its conclusion at the step it builds, and a refutation of the premise is
one of the step. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Agreement.Importance

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- The barycenter of an importance step's weighted draws is its sampler's law
with the density code's mean weight at each draw as density. -/
@[trust_claim] theorem barycenter_importanceStep {environment : FirstOrderContext context}
    {result : FirstOrder ty} {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) density)
    (stepMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Importance.importance.body sampler density))
    (input : Env base context) :
    barycenter ((stepMeaning.kernel) input) = (samplerMeaning.kernel input).withDensity fun point =>
      lintegral (densityMeaning.kernel (point, input)) fun weight => ENNReal.finite weight := by
  let output : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.product result (.real .nonneg)) (.ret Code.importanceDraw) :=
    FirstOrderInterpretation.ret (Code.importanceDraw_pure result.total)
  let inner := densityMeaning.bind output
  let atPoint : MeasurableMap result.space (FirstOrderContext.cons result environment).space
      fun point => (point, input) :=
    Space.pair_measurable (MeasurableMap.identity result.space)
      (MeasurableMap.constant result.space environment.space input)
  have meanMeasurable : ENNRealMeasurable result.space fun point =>
    lintegral (densityMeaning.kernel (point, input)) fun weight => ENNReal.finite weight :=
    Kernel.lintegral_measurable (densityMeaning.kernel.precomp _ atPoint)
      (finite_weight_measurable (MeasurableMap.identity _))
  have weightMeasurable : MeasurableMap (Space.product result.space (realSpace .nonneg))
      (Space.product result.space nonnegativeBorel)
      (fun draw : ty.denote base × base.Refined .nonneg => (draw.1, draw.2)) := by
    change MeasurableMap (Space.product result.space (realSpace .nonneg))
      (Space.product result.space nonnegativeBorel) (fun draw => draw)

    exact MeasurableMap.identity _
  have reading : (stepMeaning.kernel) input =
      (stepMeaning.kernel input).map (fun draw => (draw.1, draw.2)) weightMeasurable := rfl
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  have weighted := weighted_integrand_measurable measurable
  have raw := ENNRealMeasurable.comp weighted weightMeasurable
  -- The step's own code is `importance.body`, which the bind law reads only
  -- after unfolding, so its law is stated at the step first.
  have step : stepMeaning.kernel input =
      (samplerMeaning.kernel input).bind
        (inner.kernel.precomp (fun point => (point, input)) atPoint) :=
    FirstOrderInterpretation.kernel_bind_apply result stepMeaning inner input
  rw [lintegral_barycenter _ measurable, lintegral_withDensity _ meanMeasurable measurable, reading]
  refine (lintegral_map _ _ weightMeasurable weighted).trans ?_
  rw [step, Measure.lintegral_bind _ _ raw]
  apply lintegral_congr
  intro point
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind_apply (.real .nonneg) inner output (point, input),
    Measure.lintegral_bind _ _ raw]
  -- Each weight `w` drawn at the point returns the draw `(point, w)`.
  have returned : ∀ weight : base.Refined .nonneg,
      lintegral
          ((output.kernel.precomp (fun value => (value, (point, input)))
              (Space.pair_measurable (MeasurableMap.identity (realSpace .nonneg))
                (MeasurableMap.constant (realSpace .nonneg) _ (point, input))))
            weight)
          (fun draw => ENNReal.mul (drawWeight (draw.1, draw.2)) (function draw.1)) =
        ENNReal.mul (function point) (ENNReal.finite weight) := by
    intro weight
    rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_eval (Code.importanceDraw_pure result.total) output]
    refine (lintegral_dirac _ _ raw).trans ?_
    simp only [Code.importanceDraw, phrase_eval, Var.get, drawWeight]
    exact ENNReal.mul_comm _ _
  refine (lintegral_congr _ returned).trans ?_
  rw [lintegral_smul _ _
      (show ENNRealMeasurable (realSpace .nonneg)
        (fun weight : base.Refined .nonneg => ENNReal.finite weight)
        from finite_weight_measurable (MeasurableMap.identity _))]
  exact ENNReal.mul_comm _ _

/-- The importance step from an exact sampler of the proposal and density code
answers the model's weighted sampler request exactly when the density code
answers the model's density estimate request against the proposal's law. The
template's density premise is necessary for its conclusion at the step it
builds, so a refutation of the premise refutes the step. -/
@[trust_claim, necessary_premise Importance.importance.density] theorem importance_answers_iff
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {model : Code context grade ty}
    {proposal : context ⊢ Prob ty} (proposalMeaning : Meaning.Safe proposal Set.univ)
    (sampler : Exact.Encoded.SampleAnswer source environment proposal encoding)
    (modelMeaning : FirstOrderInterpretation environment result model)
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) density) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding encoding.measurable) ty)
        model (Importance.importance.body sampler.exhibit density) ↔
      Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        ((Core.Guarantee.qualify
            (densityRequest (Exact.Encoded.churchDensityCode environment result encoding)
              (encoding.read
                (⟨proposalMeaning⟩ : FirstOrderInterpretation environment result proposal).kernel))
            (churchDensityEstimate source environment result encoding) unbiasedDensity).pullback
          (familyView source environment result encoding.encode encoding.measurable))
        model density := by
  let kernelSampler := Exact.Sampler.Law.toKernel result sampler
  rw [show sampler.exhibit = kernelSampler.exhibit from rfl]
  obtain ⟨samplerMeaning, samplerKernel⟩ := kernelSampler.realization
  obtain ⟨samplerExact, _⟩ := kernelSampler.satisfaction
  let proposalReading : FirstOrderInterpretation environment result proposal := ⟨proposalMeaning⟩
  let stepMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Importance.importance.body kernelSampler.exhibit density) :=
    FirstOrderInterpretation.importanceStep environment result samplerMeaning densityMeaning
  have lawAt : ∀ parameter,
      samplerMeaning.kernel (encoding.encode parameter) =
        encoding.read proposalReading.kernel parameter := by
    intro parameter
    show _ = proposalReading.kernel (encoding.encode parameter)
    rw [← law_target_reading_apply kernelSampler proposalReading parameter, ← samplerExact,
      ← samplerKernel, Kernel.precomp_apply]
  rw [weightedSampler_answers_iff modelMeaning stepMeaning,
    densityEstimate_answers_iff modelMeaning densityMeaning]
  refine forall_congr' fun parameter => ?_
  rw [barycenter_importanceStep samplerMeaning densityMeaning stepMeaning, lawAt parameter]
  exact eq_comm

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- At the QBS law, the weighted lane of `importance.body sampler density` is
`sampler`'s law reweighted by `density`'s mean weight, with no `FirstOrder`
premise on `context` or `ty`. -/
@[trust_claim] theorem barycenter_importanceStepAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)}
    {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerSafe : Safe sampler Measure.Set.univ)
    (densitySafe : Safe density Measure.Set.univ)
    (stepSafe : Safe (Importance.importance.body sampler density) Measure.Set.univ)
    (x : X.Carrier) :
    SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning (Importance.importance.body sampler density) stepSafe (encode x)))
        (SFinite.weightedLane (space ty)) =
      SFinite.weight
        (Density.Law.sectionWeight
          (Weighted.Estimate.estimatorMean
            (Hom.comp (meaning density densitySafe)
              (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))) x)
        (Laws.embed .prob (space ty) (meaning sampler samplerSafe (encode x))) := by
  let innerSafe : Safe (.bind density (.ret Code.importanceDraw)) Measure.Set.univ :=
    Safe.bind densitySafe (Safe.ret Code.importanceDraw_safe)
  erw [bind_embed_everywhere sampler (.bind density (.ret Code.importanceDraw)) stepSafe
      samplerSafe innerSafe (encode x),
    SFinite.bind_assoc, SFinite.weight_apply]
  refine congrArg (SFinite.bind _) (Hom.ext fun y => ?_)
  change SFinite.bind
      (Laws.embed .prob (space (.product ty (.real .nonneg)))
        (meaning (.bind density (.ret Code.importanceDraw)) innerSafe (y, encode x)))
      (SFinite.weightedLane (space ty)) =
    SFinite.weightedPoint (space ty)
      (Weighted.Estimate.estimatorMean
        (Hom.comp (meaning density densitySafe)
          (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)) (y, x), y)
  erw [bind_embed_everywhere density (.ret Code.importanceDraw) innerSafe densitySafe
      (Safe.ret Code.importanceDraw_safe) (y, encode x),
    SFinite.bind_assoc]
  have hCont :
      Hom.comp (SFinite.extend (SFinite.weightedLane (space ty)))
        (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
          (Hom.comp (meaning (.ret Code.importanceDraw) (Safe.ret Code.importanceDraw_safe))
            (QuasiBorel.Space.pair (Hom.identity (space (.real .nonneg)))
              (Hom.constant (space (.real .nonneg)) (environment (ty :: context)) (y, encode x))))) =
      Hom.comp (SFinite.weightedPoint (space ty))
        (QuasiBorel.Space.pair
          (Hom.comp SFinite.weightMul
            (QuasiBorel.Space.pair (Hom.constant _ SFinite.weightSpace (ENNReal.finite NNReal.one))
              finiteWeight))
          (Hom.constant _ (space ty) y)) := by
    apply Hom.ext
    intro w
    change SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning (.ret Code.importanceDraw) (Safe.ret Code.importanceDraw_safe) (w, y, encode x)))
        (SFinite.weightedLane (space ty)) =
      SFinite.weightedPoint (space ty) (ENNReal.mul ENNReal.one (ENNReal.finite w), y)
    rw [Safe.Rules.ret_everywhere_of Code.importanceDraw (Safe.ret Code.importanceDraw_safe)
        Code.importanceDraw_safe (w, y, encode x),
      Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    unfold Code.importanceDraw
    erw [Safe.Rules.pair_apply _ _ Code.importanceDraw_safe (Safe.var (.tail .head)) (Safe.var .head),
      Safe.Values.var_apply (context := .real .nonneg :: ty :: context) (.tail .head)
        (Safe.var (.tail .head)) (w, y, encode x),
      Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head
        (Safe.var .head) (w, y, encode x),
      ENNReal.one_mul]
    rfl
  erw [hCont]
  refine (Step.bind_weighted_scale_point (meaning density densitySafe (y, encode x)) NNReal.one y).trans ?_
  rw [show ENNReal.finite NNReal.one = ENNReal.one from rfl, SFinite.scale_one,
    Weighted.Estimate.estimatorMean_apply]
  rfl

/-- At arbitrary QBS encoding and result type, the importance step from an exact
sampler of `proposal` and `density` answers `weightedSamplerAt` for `model` iff
`density` answers `densityEstimateAt` for `model` against `proposal`'s QBS law. -/
@[trust_claim] theorem importance_answersAt_iff {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    (proposalSafe : Safe proposal Measure.Set.univ)
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) proposal)
    (modelSafe : Safe model Measure.Set.univ)
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (densitySafe : Safe density Measure.Set.univ) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Exact.Law.weightedSamplerAt encode ty) model
        (Importance.importance.body sampler.exhibit density) ↔
      Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Weighted.Estimate.densityEstimateAt encode ty fun x =>
          Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)))
        model density := by
  obtain ⟨propTarget, samplerWitness, propDen, samplerSat, samplerSafe, samplerReal⟩ :=
    sampler.holds
  let samplerW : Core.Law.LawFamily (environment context) (space ty) := samplerWitness
  have hPropDen : propTarget = Hom.comp (Laws.embed .prob (space ty)) (meaning proposal proposalSafe) :=
    (Core.Law.churchLawSubject context .prob ty).functional propDen
      (Core.Law.lawDenotation proposal proposalSafe)
  have hSamplerAt : ∀ x,
      Laws.embed .prob (space ty) (meaning sampler.exhibit samplerSafe (encode x)) =
        Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)) := by
    intro x
    have hS : samplerW (encode x) = propTarget (encode x) := samplerSat x
    exact ((congrArg (fun f => f (encode x)) samplerReal).symm.trans hS).trans
      (congrArg (fun f => f (encode x)) hPropDen)
  let stepSafe : Safe (Importance.importance.body sampler.exhibit density) Measure.Set.univ :=
    Safe.bind samplerSafe (Safe.bind densitySafe (Safe.ret Code.importanceDraw_safe))
  rw [weightedSampler_answersAt_iff modelSafe stepSafe,
    densityEstimate_answersAt_iff modelSafe densitySafe]
  refine forall_congr' fun x => ?_
  rw [barycenter_importanceStepAt samplerSafe densitySafe stepSafe x, hSamplerAt x]
  exact eq_comm

end LawQBS

end RePPL.Inference.Weighted.Estimators.Agreement.Importance
