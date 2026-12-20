module

public import RePPL.Inference.Core.Agreement
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Weighted.Law
import RePPL.Inference.Core.Rules
meta import Trust.Claim
meta import RePPL.Inference.Core.Rules

@[expose] public section

/-! Agreement routes: a supplied component's agreement with its request,
stated in source terms.

`apply_rule` fills an answer premise with a released component and leaves the
component's agreement with the premise's request, `Answers`, as the premise's
goal. A route is a template whose conclusion is that agreement, registered
under the request's key, so `derive` applies it there. Its last premise is the
statement in source terms, and it is what stays open when the component is
wrong.

* `answers_law_iff`: an agreement with a request about a program's law, read at
  the program's first-order kernel.
* `densityEstimate_answers`: estimate code agrees with a density estimate
  request when, at every parameter, its mean weight at each point is a density
  of the program's law against the reference
  (`densityEstimate_answers_iff`).
* `weightedSampler_answers`: a weighted sampler agrees with a weighted sampler
  request when, at every parameter, the barycenter of its weighted draws is
  the program's law (`weightedSampler_answers_iff`). A released sampler that
  draws a route before its value is checked whole, so the weight it gives each
  route counts. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Agreement

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- An exhibit answers a request about a program's law exactly when it answers
the request at the program's first-order kernel. -/
@[trust_claim] theorem answers_law_iff {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (programMeaning : FirstOrderInterpretation environment result program)
    {exhibit : Core.Request.RequestExh request} :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (request.pullback (familyView source environment result encode measurable)) program
        exhibit ↔
      ∃ witness,
        Core.Request.Sat request (programMeaning.kernel.precomp encode measurable) witness ∧
          Core.Request.Realizes (Core.Request.Iface request) exhibit witness := by
  rw [Core.Agreement.Answers.pullback_iff _ (Core.Law.lawDenotation program programMeaning.safe),
    familyView_meaning _ _ _ _ _ programMeaning]

/-- Estimate code answers a density estimate request exactly when, at every
parameter, its mean weight at each point is a density of the program's law
against the reference. The exact density's delivery plays no part. -/
@[trust_claim] theorem densityEstimate_answers_iff {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    {delivery : Core.Request.Interface (α → ty.denote base → ENNReal)}
    {estimate : (context, ty) ⊢ Prob ℝ≥0}
    (programMeaning : FirstOrderInterpretation environment result program)
    (estimateMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimate) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        ((Core.Guarantee.qualify (Exact.Requests.densityRequest delivery reference)
            (churchDensityEstimate source environment result encoding) unbiasedDensity).pullback
          (familyView source environment result encoding.encode encoding.measurable))
        program estimate ↔
      ∀ parameter,
        Measure.IsDensity (programMeaning.kernel (encoding.encode parameter)) (reference parameter)
          fun point =>
            lintegral (estimateMeaning.kernel (densityEncode encoding.encode (parameter, point)))
              fun weight => ENNReal.finite weight := by
  have readingMean : ∀ pair,
      lintegral
          (((estimateMeaning.kernel).precomp (Encoding.extend result (inner := encoding)).encode
              (Encoding.extend result (inner := encoding)).measurable)
            pair)
          (fun weight => ENNReal.finite weight) =
        lintegral (estimateMeaning.kernel (densityEncode encoding.encode pair)) fun weight =>
          ENNReal.finite weight := fun _ => rfl
  rw [answers_law_iff programMeaning]
  constructor
  · rintro ⟨_, satisfied, reading, rfl⟩
    obtain ⟨density, ⟨_, isDensity⟩, unbiased⟩ := sat_unbiasedDensity.mp satisfied
    intro parameter
    have mean : density parameter =
        fun point =>
          lintegral (estimateMeaning.kernel (densityEncode encoding.encode (parameter, point)))
            fun weight => ENNReal.finite weight := funext fun point =>
      ((readingMean (parameter, point)).symm.trans (unbiased.mean_eq (parameter, point))).symm
    have equal := isDensity parameter
    rw [mean] at equal
    exact equal
  · intro agreement
    have unbiased : UnbiasedEstimate
        (fun pair : α × ty.denote base =>
          lintegral (estimateMeaning.kernel (densityEncode encoding.encode pair)) fun weight =>
            ENNReal.finite weight)
        ((estimateMeaning.kernel).precomp (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable) :=
      { probability := fun pair => (estimateMeaning.kernel_isProbability _)
        mean_eq := readingMean }
    exact ⟨_,
      sat_unbiasedDensity.mpr
        ⟨fun parameter point =>
            lintegral (estimateMeaning.kernel (densityEncode encoding.encode (parameter, point)))
              fun weight => ENNReal.finite weight,
          ⟨unbiased.mean_measurable, agreement⟩, unbiased⟩,
      estimateMeaning, rfl⟩

/-- Estimate code whose mean weight is, at every parameter, a density of the
program's law against the reference answers the program's density estimate
request. `agreement` is the statement a released estimate is checked against,
and it stays open when the estimate is wrong. -/
@[algorithm, trust_claim] theorem densityEstimate_answers {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    {delivery : Core.Request.Interface (α → ty.denote base → ENNReal)}
    {estimate : (context, ty) ⊢ Prob ℝ≥0}
    (programMeaning : FirstOrderInterpretation environment result program)
    (estimateMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimate)
    (agreement : ∀ parameter,
      Measure.IsDensity (programMeaning.kernel (encoding.encode parameter)) (reference parameter)
        fun point =>
          lintegral (estimateMeaning.kernel (densityEncode encoding.encode (parameter, point)))
            fun weight => ENNReal.finite weight) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
      ((Core.Guarantee.qualify (Exact.Requests.densityRequest delivery reference)
          (churchDensityEstimate source environment result encoding) unbiasedDensity).pullback
        (familyView source environment result encoding.encode encoding.measurable))
      program estimate :=
  (densityEstimate_answers_iff programMeaning estimateMeaning).mpr agreement

/-- A weighted sampler answers a weighted sampler request exactly when, at
every parameter, the barycenter of its weighted draws is the program's law.
Its draws are a probability law, as every probability program's are. -/
@[trust_claim] theorem weightedSampler_answers_iff {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty} {sampler : context ⊢ Prob (Ty.product ty (.real .nonneg))}
    (programMeaning : FirstOrderInterpretation environment result program)
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      sampler) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty)
        program sampler ↔
      ∀ parameter,
        barycenter ((samplerMeaning.kernel) (encode parameter)) =
          programMeaning.kernel (encode parameter) := by
  rw [Weighted.Law.answers_iff result, answers_law_iff programMeaning]
  constructor
  · rintro ⟨_, satisfied, reading, rfl⟩ parameter
    exact (satisfied parameter).change
  · intro agreement
    refine ⟨(samplerMeaning.kernel).precomp encode measurable, fun parameter => ⟨?_, ?_⟩,
      samplerMeaning, rfl⟩
    · rw [Kernel.precomp_apply]
      exact (samplerMeaning.kernel_isProbability (encode parameter)).map
        (fun draw => (draw.1, draw.2)) (by
          change MeasurableMap (Space.product result.space (realSpace .nonneg))
            (Space.product result.space nonnegativeBorel) (fun draw => draw)

          exact MeasurableMap.identity _)
    · rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact agreement parameter

/-- A weighted sampler whose weighted draws have, at every parameter, the
program's law as their barycenter answers the program's weighted sampler
request. `agreement` is the statement a released sampler is checked against,
and it stays open when the sampler is wrong. -/
@[algorithm, trust_claim] theorem weightedSampler_answers {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty} {sampler : context ⊢ Prob (Ty.product ty (.real .nonneg))}
    (programMeaning : FirstOrderInterpretation environment result program)
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      sampler)
    (agreement : ∀ parameter,
      barycenter ((samplerMeaning.kernel) (encode parameter)) =
        programMeaning.kernel (encode parameter)) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty)
      program sampler :=
  (weightedSampler_answers_iff programMeaning samplerMeaning).mpr agreement

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- An exhibit answers a law-level request about `program` exactly when it
answers the request at `program`'s QBS law, with no `FirstOrder` premise. -/
@[trust_claim] theorem answersAt_iff {grade : Grade}
    {request : Core.Request (Core.Law.LawFamily (environment context) (space ty))}
    {program : Code context grade ty} (programSafe : Safe program Measure.Set.univ)
    {exhibit : Core.Request.RequestExh request} :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty) request program exhibit ↔
      ∃ witness,
        Core.Request.Sat request
            (Hom.comp (Laws.embed grade (space ty)) (meaning program programSafe)) witness ∧
          Core.Request.Realizes (Core.Request.Iface request) exhibit witness :=
  Core.Agreement.Answers.iff_of_denotation (Core.Law.lawDenotation program programSafe)

/-- Estimate code answers `Weighted.Estimate.densityEstimateAt` at arbitrary
QBS encoding and result type iff its mean weight reweights `reference` to
`program`'s QBS law at every encoded parameter. -/
@[trust_claim] theorem densityEstimate_answersAt_iff {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade ty} {reference : X.Carrier → SFinite.Law (space ty)}
    {estimate : (context, ty) ⊢ Prob ℝ≥0}
    (programSafe : Safe program Measure.Set.univ)
    (estimateSafe : Safe estimate Measure.Set.univ) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Weighted.Estimate.densityEstimateAt encode ty reference) program estimate ↔
      ∀ x,
        Laws.embed grade (space ty) (meaning program programSafe (encode x)) =
          SFinite.weight
            (Density.Law.sectionWeight
              (Weighted.Estimate.estimatorMean
                (Hom.comp (meaning estimate estimateSafe)
                  (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))) x)
            (reference x) := by
  let estHom : Hom (QuasiBorel.Space.product (space ty) X)
      (Probability.object (space (.real .nonneg))) :=
    Hom.comp (meaning estimate estimateSafe)
      (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
  rw [Core.Agreement.Answers.iff_of_denotation (Core.Law.lawDenotation program programSafe)]
  constructor
  · rintro ⟨witness, satisfied, codeSafe, realized⟩
    obtain ⟨density, isDensity, unbiased⟩ := Weighted.Estimate.sat_densityEstimateAt.mp satisfied
    intro x
    have hSec : Density.Law.sectionWeight density x =
        Density.Law.sectionWeight (Weighted.Estimate.estimatorMean estHom) x := by
      apply Hom.ext
      intro value
      change density (value, x) = Weighted.Estimate.estimatorMean estHom (value, x)
      rw [Weighted.Estimate.estimatorMean_apply, ← unbiased x value, ← realized x value]
      rfl
    exact (isDensity x).trans (congrArg (fun d => SFinite.weight d (reference x)) hSec)
  · intro agreement
    refine ⟨estHom,
      Weighted.Estimate.sat_densityEstimateAt.mpr
        ⟨Weighted.Estimate.estimatorMean estHom, agreement,
          fun x value => (Weighted.Estimate.estimatorMean_apply estHom value x).symm⟩,
      estimateSafe, fun _ _ => rfl⟩

@[algorithm, trust_claim] theorem densityEstimate_answersAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade ty} {reference : X.Carrier → SFinite.Law (space ty)}
    {estimate : (context, ty) ⊢ Prob ℝ≥0}
    (programSafe : Safe program Measure.Set.univ)
    (estimateSafe : Safe estimate Measure.Set.univ)
    (agreement : ∀ x,
      Laws.embed grade (space ty) (meaning program programSafe (encode x)) =
        SFinite.weight
          (Density.Law.sectionWeight
            (Weighted.Estimate.estimatorMean
              (Hom.comp (meaning estimate estimateSafe)
                (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))) x)
          (reference x)) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
      (Weighted.Estimate.densityEstimateAt encode ty reference) program estimate :=
  (densityEstimate_answersAt_iff programSafe estimateSafe).mpr agreement

/-- A weighted sampler answers `Exact.Law.weightedSamplerAt` at arbitrary QBS
encoding and result type iff its weighted lane equals `program`'s QBS law at
every encoded parameter. -/
@[trust_claim] theorem weightedSampler_answersAt_iff {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade ty} {sampler : context ⊢ Prob (Ty.product ty (.real .nonneg))}
    (programSafe : Safe program Measure.Set.univ)
    (samplerSafe : Safe sampler Measure.Set.univ) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
        (Exact.Law.weightedSamplerAt encode ty) program sampler ↔
      ∀ x,
        SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning sampler samplerSafe (encode x)))
            (SFinite.weightedLane (space ty)) =
          Laws.embed grade (space ty) (meaning program programSafe (encode x)) := by
  refine (Core.Agreement.Answers.iff_of_denotation
      (Core.Law.lawDenotation program programSafe)).trans ?_
  constructor
  · rintro ⟨_, satisfied, _, rfl⟩ x
    exact satisfied x
  · intro agreement
    exact ⟨Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
        (meaning sampler samplerSafe), agreement, ⟨samplerSafe, rfl⟩⟩

@[algorithm, trust_claim] theorem weightedSampler_answersAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade ty} {sampler : context ⊢ Prob (Ty.product ty (.real .nonneg))}
    (programSafe : Safe program Measure.Set.univ)
    (samplerSafe : Safe sampler Measure.Set.univ)
    (agreement : ∀ x,
      SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning sampler samplerSafe (encode x)))
          (SFinite.weightedLane (space ty)) =
        Laws.embed grade (space ty) (meaning program programSafe (encode x))) :
    Core.Agreement.Answers (Core.Law.churchLawSubject context grade ty)
      (Exact.Law.weightedSamplerAt encode ty) program sampler :=
  (weightedSampler_answersAt_iff programSafe samplerSafe).mpr agreement

end LawQBS

end RePPL.Inference.Weighted.Estimators.Agreement
