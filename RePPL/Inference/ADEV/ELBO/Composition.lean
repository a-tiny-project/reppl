module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.Density.Log
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Ch.Meaning.FirstOrder.Measure
public import Probability.Measure.Integral.Density.Real
public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Analysis.Exponential
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The ELBO composed from a density answer about the guide.

An ELBO program draws a latent `z` from the guide and returns
`log p(z) - log q(z)`, two log densities written as pure code. A density answer
about the guide delivers the guide's density `q` against a reference measure as
a pure value. `elbo_of_densities` reads the program's mean as the intended ELBO,
`∫ (log p(z) - log q(z)) q(z) dz` against that reference, with `q` the delivered
density. Its two agreement premises are the composition's visible subgoals: the
model's log code exponentiates to the model's density, and the guide's log code
exponentiates to the delivered density.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.ELBO.Composition

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.ADEV.Rules
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis (exp log_exp)
open Probability.Analysis.Logarithm (logIntegral)
open Probability.Inference.Derivative.Continuous (hasRealIntegral_of_map)

variable {α : Type} {source : Space α} {context : Ctx} {latent : Ty}
  {environment : FirstOrderContext context} {latentType : FirstOrder latent}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {guide : context ⊢ Prob latent} {reference : Kernel source latentType.space}

/-- The density a guide's density answer delivers, at a parameter and a point,
read as a real. -/
noncomputable def deliveredDensity
    (answer : ChurchDensityAnswer source environment latentType encode measurable .prob guide
      reference)
    (parameter : α) (value : latent.denote base) : selection.Carrier :=
  NNReal.toReal (answer.exhibit.eval (value, encode parameter))

/-- The guide's law at a parameter is its reference weighted by the delivered
density. -/
@[trust_claim] theorem guide_law
    (answer : ChurchDensityAnswer source environment latentType encode measurable .prob guide
      reference)
    (reading : FirstOrderInterpretation environment latentType guide) (parameter : α) :
    reading.kernel (encode parameter) =
      (reference parameter).withDensity
        (fun value => ENNReal.finite (answer.exhibit.eval (value, encode parameter))) := by
  obtain ⟨_, isDensity⟩ := answer.satisfaction
  exact (law_target_reading_apply answer reading parameter).symm.trans
    ((isDensity parameter).eq_withDensity.trans (congrArg (reference parameter).withDensity
      (funext fun value => (answer.realization parameter value).symm)))

/-- The delivered density is measurable in the point at each parameter: a slice
of the answer's jointly measurable density. -/
@[trust_claim] theorem deliveredDensity_measurable
    (answer : ChurchDensityAnswer source environment latentType encode measurable .prob guide
      reference)
    (parameter : α) :
    ENNRealMeasurable latentType.space
      (fun value => ENNReal.finite (answer.exhibit.eval (value, encode parameter))) := by
  obtain ⟨jointMeasurable, _⟩ := answer.satisfaction
  have slice := ENNRealMeasurable.comp (before := fun value => (parameter, value)) jointMeasurable
    (Space.pair_measurable (MeasurableMap.constant latentType.space source parameter)
      (MeasurableMap.identity latentType.space))
  have same : (fun value => ENNReal.finite (answer.exhibit.eval (value, encode parameter))) =
      fun value => answer.witness parameter value := funext fun value =>
    answer.realization parameter value
  rw [same]
  exact slice

/-- The ELBO program `z ~ guide; return log p(z) - log q(z)` has the intended
ELBO `∫ (log p(z) - log q(z)) q(z) dz` as its mean, with `q` the density the
guide's density answer delivers and the integral against that answer's
reference. The model's density `p` is any function the model's log code
exponentiates to, and the guide's log code must exponentiate to `q`. -/
@[trust_claim] theorem elbo_of_densities
    (answer : ChurchDensityAnswer source environment latentType encode measurable .prob guide
      reference)
    (logModel logGuide : (context, latent) ⊢ ℝ) (modelPure : Pure logModel)
    (guidePure : Pure logGuide) (modelDensity : α → latent.denote base → selection.Carrier)
    (modelAgrees : ∀ parameter value,
      exp (logModel.eval base modelPure (value, encode parameter)).val =
        modelDensity parameter value)
    (guideAgrees : ∀ parameter value,
      exp (logGuide.eval base guidePure (value, encode parameter)).val =
        deliveredDensity answer parameter value)
    (reading : FirstOrderInterpretation environment (.real .all)
      (.bind guide (.ret (.sub logModel logGuide))))
    (parameter : α) {mean : selection.Carrier}
    (integral : HasRealIntegral (reading.kernel (encode parameter)) (fun sample => sample.val)
      mean) :
    HasRealIntegral (reference parameter)
      (fun value =>
        mul
          (sub (logIntegral (modelDensity parameter value))
            (logIntegral (deliveredDensity answer parameter value)))
          (deliveredDensity answer parameter value))
      mean := by
  rw [bind_return_apply latentType (.sub logModel logGuide)
      (Bool.and_eq_true_iff.mpr ⟨modelPure, guidePure⟩) reading (encode parameter)] at integral
  have pulled := hasRealIntegral_of_map _ _ _ integral
  rw [guide_law answer (reading.source (a := latentType)) parameter] at pulled
  refine (HasRealIntegral.of_withDensity
      (density := fun value => answer.exhibit.eval (value, encode parameter))
      (deliveredDensity_measurable answer parameter) pulled).congr
    fun value => ?_
  have logModelIs : (logModel.eval base modelPure (value, encode parameter)).val =
      logIntegral (modelDensity parameter value) := by rw [← modelAgrees parameter value, log_exp]
  have logGuideIs : (logGuide.eval base guidePure (value, encode parameter)).val =
      logIntegral (deliveredDensity answer parameter value) := by
    rw [← guideAgrees parameter value, log_exp]
  simp only [phrase_eval]
  show mul
      (sub (logModel.eval base modelPure (value, encode parameter)).val
        (logGuide.eval base guidePure (value, encode parameter)).val)
      (deliveredDensity answer parameter value) = _
  rw [logModelIs, logGuideIs]

section LogDensityELBO

open Probability.QuasiBorel hiding Space
open RePPL.Ch.Meaning.Space.Types (space environment)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_eq lawMeasure_embed
  lawMeasure_ofMeasure ofAtomicEnvironmentHom toAtomic_measurable ofAtomic_measurable)
open RePPL.Inference.Density.Log (positiveLogDensityAt logDensityAt expPos expLog expPos_apply
  expPos_toReal log_expPos_toReal expLog_inl expLog_inr expLog_ne_zero_iff)
open RePPL.Inference.Density.Kernel (lawReference)

variable {modelGrade : Grade} {model : Code context modelGrade latent}
  {referenceFinite : ∀ a, Measure.SFinite (reference a)}

/-- The real density delivered by a strictly-positive log-density answer at a
parameter and point (`exp(exhibit)`). -/
@[trust_claim] noncomputable def deliveredPositiveLogDensity
    {grade : Grade} {program : Code context grade latent}
    (answer : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      program)
    (parameter : α) (value : latent.denote base) : selection.Carrier :=
  (expPos (answer.exhibit.eval
    (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
      Exact.Encoded.lawEncoding measurable parameter))).toReal

/-- The delivered real density of a `positiveLogDensityAt` answer equals the
exponential of its pure Church exhibit evaluated at `(value, encode parameter)`. -/
@[trust_claim] theorem deliveredPositiveLogDensity_eq_exp
    {grade : Grade} {program : Code context grade latent}
    (answer : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      program)
    (parameter : α) (value : latent.denote base) :
    deliveredPositiveLogDensity answer parameter value =
      exp (answer.exhibit.value.eval base answer.exhibit.executable (value, encode parameter)).val := by
  unfold deliveredPositiveLogDensity
  rw [expPos_toReal]
  let exh : RePPL.Inference.Density.Log.RealScalar (latent :: context) := answer.exhibit
  have rawEq : (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
      Exact.Encoded.lawEncoding measurable parameter) =
      ofAtomicEnvironmentHom (FirstOrderContext.cons latentType environment)
        (value, encode parameter) := rfl
  change exp (exh.eval (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
      Exact.Encoded.lawEncoding measurable parameter)).val = _
  rw [rawEq, RePPL.Inference.Density.Log.Distributions.realScalar_eval_ofAtomic
    (FirstOrderContext.cons latentType environment) exh (value, encode parameter)]

/-- The delivered real density of a `positiveLogDensityAt` answer agrees with
its semantic Radon-Nikodym witness density. -/
@[trust_claim] theorem deliveredPositiveLogDensity_eq_witness
    {grade : Grade} {program : Code context grade latent}
    (answer : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      program)
    (parameter : α) (value : latent.denote base) :
    deliveredPositiveLogDensity answer parameter value =
      (Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal := by
  unfold deliveredPositiveLogDensity
  rw [answer.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value)]

/-- Helper converting a QBS `densityWith` answer on a first-order space into a
first-order `withDensity` identity. -/
private theorem firstOrder_law_of_densityWith
    {delivery : Core.Request.Interface
      (Hom (Probability.QuasiBorel.Space.product (space latent)
          (Probability.QuasiBorel.Space.ofMeasurable borel source)) SFinite.weightSpace)}
    (answer : Core.Law.LawAnswer
      (RePPL.Inference.Density.Law.densityWith delivery (Exact.Encoded.lawEncoding measurable)
        (lawReference latentType reference referenceFinite))
      guide)
    (reading : FirstOrderInterpretation environment latentType guide) (parameter : α) :
    reading.kernel (encode parameter) =
      (reference parameter).withDensity
        (fun value => Hom.apply answer.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)) := by
  obtain ⟨_, denotes⟩ := (Core.Law.sem_churchLaw_iff guide answer.target).mp answer.denotation
  have sat := answer.satisfaction parameter
  rw [denotes] at sat
  rw [FirstOrderInterpretation.kernel_apply, ← lawMeasure_embed]
  have eqLaw : Ch.Meaning.Space.Monad.Laws.embed .prob (space latent)
      (Ch.Meaning.Safe.Meaning.meaning guide reading.safe
        (ofAtomicEnvironmentHom environment (encode parameter))) =
      SFinite.weight (RePPL.Inference.Density.Law.sectionWeight answer.witness parameter)
        (lawReference latentType reference referenceFinite parameter) := sat
  rw [eqLaw]
  have lawRefEq : (lawReference latentType reference referenceFinite parameter).val.map
      (Ch.Meaning.Space.Comparison.toAtomic latentType) (toAtomic_measurable latentType) =
      reference parameter := by
    have h : lawMeasure .sfin latentType
        (lawReference latentType reference referenceFinite parameter) = reference parameter :=
      lawMeasure_ofMeasure latentType (reference parameter) (referenceFinite parameter)
    rw [lawMeasure_eq] at h
    exact h
  have densEq : (fun input => Hom.apply answer.witness (input, parameter)) =
      (fun input => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic latentType
          (Ch.Meaning.Space.Comparison.toAtomic latentType input), parameter)) := by
    funext input
    rw [Ch.Meaning.Space.Comparison.ofAtomic_toAtomic latentType input]
  have densMeas : ENNRealMeasurable latentType.space
      (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)) :=
    (SFinite.weight_measurable
        (RePPL.Inference.Density.Law.sectionWeight answer.witness parameter)).comp
      (ofAtomic_measurable latentType)
  rw [lawMeasure_eq]
  change (SFinite.weight (RePPL.Inference.Density.Law.sectionWeight answer.witness parameter)
      (lawReference latentType reference referenceFinite parameter)).val.map
      (Ch.Meaning.Space.Comparison.toAtomic latentType) (toAtomic_measurable latentType) = _
  rw [SFinite.weight_val]
  change ((lawReference latentType reference referenceFinite parameter).val.withDensity
      (fun input => Hom.apply answer.witness (input, parameter))).map
      (Ch.Meaning.Space.Comparison.toAtomic latentType) (toAtomic_measurable latentType) = _
  rw [densEq]
  exact (Measure.map_withDensity _ _ (toAtomic_measurable latentType) densMeas).trans
    (congrArg (fun m => m.withDensity
      (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter))) lawRefEq)

/-- Exact ELBO theorem from strictly-positive `PositiveLogDensity` answers:
when `model` and `guide` both have `PositiveLogDensity` answers against the
same reference kernel, the program `z ← guide; return (logM z - logGuide z)`
built directly from their exhibits has expectation equal to the exact ELBO
`∫ (log p(z) - log q(z)) q(z) dν(z)`, with zero manual `exp(logCode) = density`
agreement obligations. -/
@[trust_claim] theorem elbo_of_logDensities
    (modelLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      model)
    (guideLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      guide)
    (reading : FirstOrderInterpretation environment (.real .all)
      (.bind guide (.ret (.sub modelLog.exhibit.value guideLog.exhibit.value))))
    (parameter : α) {mean : selection.Carrier}
    (integral : HasRealIntegral (reading.kernel (encode parameter)) (fun sample => sample.val)
      mean) :
    HasRealIntegral (reference parameter)
      (fun value =>
        mul
          (sub (logIntegral (deliveredPositiveLogDensity modelLog parameter value))
            (logIntegral (deliveredPositiveLogDensity guideLog parameter value)))
          (deliveredPositiveLogDensity guideLog parameter value))
      mean := by
  rw [bind_return_apply latentType (.sub modelLog.exhibit.value guideLog.exhibit.value)
      (Bool.and_eq_true_iff.mpr ⟨modelLog.exhibit.executable, guideLog.exhibit.executable⟩)
      reading (encode parameter)] at integral
  have pulled := hasRealIntegral_of_map _ _ _ integral
  let guideNN : latent.denote base → NNReal := fun value =>
    ⟨deliveredPositiveLogDensity guideLog parameter value, by
      rw [deliveredPositiveLogDensity_eq_exp]
      exact (Probability.Analysis.exp_positive _).1⟩
  have densityEq : (fun value => Hom.apply guideLog.witness
      (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)) =
      fun value => ENNReal.finite (guideNN value) := by
    funext value
    rw [← guideLog.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value),
      expPos_apply]
    exact (ENNReal.ofReal_of_nonnegative (Probability.Analysis.exp_positive _).1).trans
      (congrArg ENNReal.finite (NNReal.ext (by
        change exp _ = deliveredPositiveLogDensity guideLog parameter value
        rw [deliveredPositiveLogDensity_eq_exp]
        let guideExh : RePPL.Inference.Density.Log.RealScalar (latent :: context) := guideLog.exhibit
        have rawEq : (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
            Exact.Encoded.lawEncoding measurable parameter) =
            ofAtomicEnvironmentHom (FirstOrderContext.cons latentType environment)
              (value, encode parameter) := rfl
        change exp (guideExh.eval (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
            Exact.Encoded.lawEncoding measurable parameter)).val = _
        rw [rawEq, RePPL.Inference.Density.Log.Distributions.realScalar_eval_ofAtomic
          (FirstOrderContext.cons latentType environment) guideExh (value, encode parameter)])))
  have guideMeas : ENNRealMeasurable latentType.space (fun value => ENNReal.finite (guideNN value)) := by
    rw [← densityEq]
    exact (SFinite.weight_measurable
        (RePPL.Inference.Density.Law.sectionWeight guideLog.witness parameter)).comp
      (ofAtomic_measurable latentType)
  have kerEq : (reading.source (a := latentType)).kernel (encode parameter) =
      (reference parameter).withDensity (fun value => ENNReal.finite (guideNN value)) :=
    (firstOrder_law_of_densityWith guideLog (reading.source (a := latentType)) parameter).trans
      (congrArg (reference parameter).withDensity densityEq)
  rw [kerEq] at pulled
  refine (HasRealIntegral.of_withDensity (density := guideNN) guideMeas pulled).congr fun value => ?_
  have logModelIs : (modelLog.exhibit.value.eval base modelLog.exhibit.executable
      (value, encode parameter)).val =
      logIntegral (deliveredPositiveLogDensity modelLog parameter value) := by
    rw [deliveredPositiveLogDensity_eq_exp, log_exp]
  have logGuideIs : (guideLog.exhibit.value.eval base guideLog.exhibit.executable
      (value, encode parameter)).val =
      logIntegral (deliveredPositiveLogDensity guideLog parameter value) := by
    rw [deliveredPositiveLogDensity_eq_exp, log_exp]
  simp only [phrase_eval]
  show mul
      (sub (modelLog.exhibit.value.eval base modelLog.exhibit.executable
          (value, encode parameter)).val
        (guideLog.exhibit.value.eval base guideLog.exhibit.executable
          (value, encode parameter)).val)
      (deliveredPositiveLogDensity guideLog parameter value) = _
  rw [logModelIs, logGuideIs]

/-- Witness-density form of `elbo_of_logDensities`: expresses the exact ELBO
directly in terms of the semantic Radon-Nikodym density witnesses of `model`
and `guide`. -/
@[trust_claim] theorem elbo_of_logDensities_witness
    (modelLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      model)
    (guideLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      guide)
    (reading : FirstOrderInterpretation environment (.real .all)
      (.bind guide (.ret (.sub modelLog.exhibit.value guideLog.exhibit.value))))
    (parameter : α) {mean : selection.Carrier}
    (integral : HasRealIntegral (reading.kernel (encode parameter)) (fun sample => sample.val)
      mean) :
    HasRealIntegral (reference parameter)
      (fun value =>
        mul
          (sub
            (logIntegral (Hom.apply modelLog.witness
              (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal)
            (logIntegral (Hom.apply guideLog.witness
              (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal))
          (Hom.apply guideLog.witness
            (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal)
      mean :=
  (elbo_of_logDensities modelLog guideLog reading parameter integral).congr fun value => by
    rw [deliveredPositiveLogDensity_eq_witness modelLog parameter value,
      deliveredPositiveLogDensity_eq_witness guideLog parameter value]

/-- Safe ELBO integrand for general extended log-densities (`Unit ⊕ ℝ`):
returns `logM - logGuide` where both are finite, and `0` where either is `-∞`
(zero-density points contribute `0` under support agreement). -/
@[trust_claim] def logRatioOrZero
    (logModel logGuide : Val (latent :: context) (.sum .unit (.real .all))) :
    Val (latent :: context) (.real .all) :=
  ch% match logGuide with
  | none => 0
  | some guide =>
    match logModel with
    | none => 0
    | some model => model - guide

/-- `logRatioOrZero` is pure whenever both extended log-densities are pure. -/
@[trust_claim] theorem logRatioOrZero_pure
    {logModel logGuide : Val (latent :: context) (.sum .unit (.real .all))}
    (modelPure : Pure logModel) (guidePure : Pure logGuide) :
    Pure (logRatioOrZero logModel logGuide) := by
  have modelWeakPure : Core.Pure (logModel.weaken (.real .all)) :=
    (Phrase.admitted_rename _ _).trans modelPure
  simp [logRatioOrZero, Core.Pure, Phrase.admitted, modelWeakPure, guidePure, total_reads]

/-- The real density delivered by a general extended `LogDensity` answer at a
parameter and point (`0` on `inl ()`, `exp l` on `inr l`). -/
@[trust_claim] noncomputable def deliveredLogDensity
    {grade : Grade} {program : Code context grade latent}
    (answer : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      program)
    (parameter : α) (value : latent.denote base) : selection.Carrier :=
  (expLog (answer.exhibit.eval
    (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
      Exact.Encoded.lawEncoding measurable parameter))).toReal

/-- The delivered real density of a `logDensityAt` answer agrees with its
semantic Radon-Nikodym witness density. -/
@[trust_claim] theorem deliveredLogDensity_eq_witness
    {grade : Grade} {program : Code context grade latent}
    (answer : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      program)
    (parameter : α) (value : latent.denote base) :
    deliveredLogDensity answer parameter value =
      (Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal := by
  unfold deliveredLogDensity
  rw [answer.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value)]

/-- Exact ELBO theorem from general extended `LogDensity` (`Unit ⊕ ℝ`) answers
under support agreement (`guideDensity > 0 → modelDensity > 0`): the program
`z ← guide; return (logRatioOrZero logM logGuide)` has expectation equal to the
exact ELBO `∫ (log p(z) - log q(z)) q(z) dν(z)`, with zero manual
`exp(logCode) = density` agreement obligations. -/
@[trust_claim] theorem elbo_of_supportedLogDensities
    (modelLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      model)
    (guideLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      guide)
    (parameter : α)
    (supported : ∀ value : latent.denote base,
      Hom.apply guideLog.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter) ≠ ENNReal.zero →
        Hom.apply modelLog.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter) ≠ ENNReal.zero)
    (reading : FirstOrderInterpretation environment (.real .all)
      (.bind guide (.ret (logRatioOrZero modelLog.exhibit.value guideLog.exhibit.value))))
    {mean : selection.Carrier}
    (integral : HasRealIntegral (reading.kernel (encode parameter)) (fun sample => sample.val)
      mean) :
    HasRealIntegral (reference parameter)
      (fun value =>
        mul
          (sub (logIntegral (deliveredLogDensity modelLog parameter value))
            (logIntegral (deliveredLogDensity guideLog parameter value)))
          (deliveredLogDensity guideLog parameter value))
      mean := by
  have ratioPure := logRatioOrZero_pure modelLog.exhibit.executable guideLog.exhibit.executable
  rw [bind_return_apply latentType (logRatioOrZero modelLog.exhibit.value guideLog.exhibit.value)
      ratioPure reading (encode parameter)] at integral
  have pulled := hasRealIntegral_of_map _ _ _ integral
  let guideNN : latent.denote base → NNReal := fun value =>
    NNReal.ofReal (deliveredLogDensity guideLog parameter value)
  have densityEq : (fun value => Hom.apply guideLog.witness
      (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)) =
      fun value => ENNReal.finite (guideNN value) := by
    funext value
    rw [← guideLog.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value)]
    cases h : guideLog.exhibit.eval
        (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
          Exact.Encoded.lawEncoding measurable parameter) with
    | inl u =>
        cases u
        unfold guideNN deliveredLogDensity
        rw [h, expLog_inl, ENNReal.toReal_zero, NNReal.ofReal_zero]
        rfl
    | inr r =>
        unfold guideNN deliveredLogDensity
        rw [h, expLog_inr, expPos_toReal, expPos_apply]
        rfl
  have guideMeas : ENNRealMeasurable latentType.space (fun value => ENNReal.finite (guideNN value)) := by
    rw [← densityEq]
    exact (SFinite.weight_measurable
        (RePPL.Inference.Density.Law.sectionWeight guideLog.witness parameter)).comp
      (ofAtomic_measurable latentType)
  have kerEq : (reading.source (a := latentType)).kernel (encode parameter) =
      (reference parameter).withDensity (fun value => ENNReal.finite (guideNN value)) :=
    (firstOrder_law_of_densityWith guideLog (reading.source (a := latentType)) parameter).trans
      (congrArg (reference parameter).withDensity densityEq)
  rw [kerEq] at pulled
  refine (HasRealIntegral.of_withDensity (density := guideNN) guideMeas pulled).congr fun value => ?_
  let env := FirstOrderContext.cons latentType environment
  let guideExh : RePPL.Inference.Density.Log.LogScalar (latent :: context) := guideLog.exhibit
  let modelExh : RePPL.Inference.Density.Log.LogScalar (latent :: context) := modelLog.exhibit
  have rawPt : (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
      Exact.Encoded.lawEncoding measurable parameter) =
      ofAtomicEnvironmentHom env (value, encode parameter) := rfl
  have guideEvalEq : Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
      (guideExh.eval (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
        Exact.Encoded.lawEncoding measurable parameter)) =
      guideExh.value.eval base guideExh.executable (value, encode parameter) := by
    rw [rawPt]
    exact RePPL.Inference.Density.Log.Distributions.logScalar_eval_ofAtomic env guideExh
      (value, encode parameter)
  have modelEvalEq : Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
      (modelExh.eval (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
        Exact.Encoded.lawEncoding measurable parameter)) =
      modelExh.value.eval base modelExh.executable (value, encode parameter) := by
    rw [rawPt]
    exact RePPL.Inference.Density.Log.Distributions.logScalar_eval_ofAtomic env modelExh
      (value, encode parameter)
  cases hg : guideExh.eval
      (Ch.Meaning.Space.Comparison.ofAtomic latentType value,
        Exact.Encoded.lawEncoding measurable parameter) with
  | inl u =>
      cases u
      have gZero : deliveredLogDensity guideLog parameter value = zero := by
        unfold deliveredLogDensity
        change (expLog (guideExh.eval _)).toReal = zero
        rw [hg, expLog_inl, ENNReal.toReal_zero]
      have nnZero : (guideNN value).toReal = zero := by
        unfold guideNN
        rw [gZero, NNReal.toReal_ofReal (le_refl zero)]
      rw [gZero, nnZero, mul_zero, mul_zero]
  | inr lq =>
      have gNonzero : Hom.apply guideLog.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter) ≠ ENNReal.zero := by
        rw [← guideLog.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value)]
        change expLog (guideExh.eval _) ≠ ENNReal.zero
        rw [hg, expLog_inr]
        exact RePPL.Inference.Density.Log.expPos_ne_zero lq
      have mNonzero := supported value gNonzero
      rw [← modelLog.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic latentType value)]
        at mNonzero
      obtain ⟨lp, hm⟩ := (expLog_ne_zero_iff (modelExh.eval _)).mp mNonzero
      have gVal : deliveredLogDensity guideLog parameter value = exp lq.val := by
        unfold deliveredLogDensity
        change (expLog (guideExh.eval _)).toReal = _
        rw [hg, expLog_inr, expPos_toReal]
      have mVal : deliveredLogDensity modelLog parameter value = exp lp.val := by
        unfold deliveredLogDensity
        change (expLog (modelExh.eval _)).toReal = _
        rw [hm, expLog_inr, expPos_toReal]
      have nnEq : (guideNN value).toReal = deliveredLogDensity guideLog parameter value := by
        unfold guideNN
        rw [gVal, NNReal.toReal_ofReal (Probability.Analysis.exp_positive lq.val).1]
      rw [hg] at guideEvalEq
      rw [hm] at modelEvalEq
      have guideRaw : guideLog.exhibit.value.eval base guideLog.exhibit.executable
          (value, encode parameter) = .inr lq := guideEvalEq.symm
      have modelRaw : modelLog.exhibit.value.eval base modelLog.exhibit.executable
          (value, encode parameter) = .inr lp := modelEvalEq.symm
      have weakModelRaw : ∀ pure,
          (modelLog.exhibit.value.weaken (.real .all)).eval base pure
            (lq, value, encode parameter) = .inr lp := by
        intro pure
        unfold Phrase.weaken
        rw [Phrase.eval_rename]
        simpa [JDen.comap, Ch.Syntax.Binding.Renaming.eval_weaken] using modelRaw
      have ratioVal : ((logRatioOrZero modelLog.exhibit.value guideLog.exhibit.value).eval
          base ratioPure (value, encode parameter)).val = sub lp.val lq.val := by
        simp only [logRatioOrZero, phrase_eval, guideRaw, weakModelRaw, Var.get]
        rfl
      rw [nnEq, ratioVal, mVal, gVal, log_exp, log_exp]

/-- Witness-density form of `elbo_of_supportedLogDensities`. -/
@[trust_claim] theorem elbo_of_supportedLogDensities_witness
    (modelLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      model)
    (guideLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) latent
        (lawReference latentType reference referenceFinite))
      guide)
    (parameter : α)
    (supported : ∀ value : latent.denote base,
      Hom.apply guideLog.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter) ≠ ENNReal.zero →
        Hom.apply modelLog.witness
          (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter) ≠ ENNReal.zero)
    (reading : FirstOrderInterpretation environment (.real .all)
      (.bind guide (.ret (logRatioOrZero modelLog.exhibit.value guideLog.exhibit.value))))
    {mean : selection.Carrier}
    (integral : HasRealIntegral (reading.kernel (encode parameter)) (fun sample => sample.val)
      mean) :
    HasRealIntegral (reference parameter)
      (fun value =>
        mul
          (sub
            (logIntegral (Hom.apply modelLog.witness
              (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal)
            (logIntegral (Hom.apply guideLog.witness
              (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal))
          (Hom.apply guideLog.witness
            (Ch.Meaning.Space.Comparison.ofAtomic latentType value, parameter)).toReal)
      mean :=
  (elbo_of_supportedLogDensities modelLog guideLog parameter supported reading integral).congr
    fun value => by
      rw [deliveredLogDensity_eq_witness modelLog parameter value,
        deliveredLogDensity_eq_witness guideLog parameter value]

end LogDensityELBO

end RePPL.Inference.ADEV.ELBO.Composition

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
