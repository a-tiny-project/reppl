module
meta import Trust.Claim

public import RePPL.Inference.Weighted.LawEstimate
public import RePPL.Inference.SMC
public import RePPL.Inference.SMC.LawWeighting
public import RePPL.Inference.SMC.Population.Ancestor
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.WeightedMass

open Probability Probability.QuasiBorel Probability.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Weighted.LawEstimate

variable {Γ : Ctx} {g : Grade} {τ : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment Γ)} {p : Code Γ g τ}

def weightProgram (sampler : Code Γ .prob (.product τ (.real .nonneg))) :
    Code Γ .prob (.real .nonneg) :=
  ch% do
    let sample ← sampler
    return sample.2

theorem weightProgram_safe {sampler : Code Γ .prob (.product τ (.real .nonneg))}
    (safe : Safe sampler Measure.Set.univ) : Safe (weightProgram sampler) Measure.Set.univ :=
  Safe.bind safe (Safe.ret (Safe.projectSecond (Safe.var .head)))

theorem weightProgram_law {sampler : Code Γ .prob (.product τ (.real .nonneg))}
    (safe : Safe sampler Measure.Set.univ) (input : (environment Γ).Carrier) :
    SFinite.ofProbability (Safe.Meaning.meaning (weightProgram sampler) (weightProgram_safe safe) input) =
      SFinite.map (Space.second (space τ) (space (.real .nonneg)))
        (SFinite.ofProbability (Safe.Meaning.meaning sampler safe input)) := by
  refine (Safe.Meaning.bind_embed_everywhere sampler
    (.ret (.projectSecond (.var .head))) (weightProgram_safe safe) safe
    (Safe.ret (Safe.projectSecond (Safe.var .head))) input).trans ?_
  change SFinite.bind _ _ = SFinite.bind _ _
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro draw
  change Laws.embed .prob (space (.real .nonneg))
    (Safe.Meaning.meaning (.ret (.projectSecond (.var .head)))
      (Safe.ret (Safe.projectSecond (Safe.var .head))) (draw, input)) = SFinite.pure _ draw.2
  simp only [Safe.Meaning.meaning_eq_comp, Safe.Meaning.ret_eq, Hom.comp_apply]
  rw [Space.Laws.embed_unit]
  apply congrArg (SFinite.pure _)
  rw [Safe.projectSecondOn_apply _ _ (Safe.var .head), Safe.varOn_apply]
  rfl

theorem weightedLane_mass {Y : Core.Law.QSpace} (draw : (SFinite.Lane Y).Carrier) :
    SFinite.mass Y (SFinite.weightedLane Y draw) = ENNReal.finite draw.2 := by
  have tested := SFinite.lintegral_weightedLane
    (Hom.constant Y SFinite.weightSpace ENNReal.one) draw
  simp only [Hom.constant] at tested
  rw [Measure.lintegral_const, ENNReal.one_mul] at tested
  exact tested.trans (ENNReal.mul_one _)

theorem counted_weight_mean {Y : Core.Law.QSpace} {target : SFinite.Law Y}
    {sampler : Probability.Law (SFinite.Lane Y)}
    (proper : SFinite.ProperlyWeightedLaw 1 Nat.one_pos target
      (Probability.map (SFinite.singletonPopulation Y) sampler)) :
    Measure.lintegral sampler.val.val (fun draw => ENNReal.finite draw.2) =
      SFinite.mass Y target := by
  have equal := congrArg (SFinite.mass Y) ((SFinite.properlyWeightedLaw_one_iff _ _).mp proper)
  rw [SFinite.mass_bind] at equal
  exact (Measure.lintegral_congr _ fun draw => (weightedLane_mass draw).symm).trans equal

@[macro_inline, trust_claim] def ofCounted
    (sourceSafe : Safe p Measure.Set.univ)
    (sampler : Code Γ .prob (.product τ (.real .nonneg)))
    (samplerSafe : Safe sampler Measure.Set.univ)
    (proper : ∀ input, SFinite.ProperlyWeightedLaw 1 Nat.one_pos
      (Laws.embed g (space τ) (Safe.Meaning.meaning p sourceSafe (encode input)))
      (Probability.map (SFinite.singletonPopulation (space τ))
        (Safe.Meaning.meaning sampler samplerSafe (encode input)))) :
    MassEstimateAnswer encode p :=
  massEstimateAnswer sourceSafe (e := Hom.comp
      (Safe.Meaning.meaning (weightProgram sampler) (weightProgram_safe samplerSafe)) encode)
    (fun input => by
      have finiteMeasurable : Measure.ENNRealMeasurable
          (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable SFinite.finiteWeight
      change Measure.lintegral
        (SFinite.ofProbability (Safe.Meaning.meaning (weightProgram sampler)
          (weightProgram_safe samplerSafe) (encode input))).val ENNReal.finite = _
      rw [weightProgram_law samplerSafe, SFinite.map_val,
        Measure.lintegral_map _ _ _ finiteMeasurable]
      exact counted_weight_mean (proper input))
    ⟨weightProgram sampler, weightProgram_safe samplerSafe, rfl⟩

@[algorithm, macro_inline, trust_claim] def weightedEverywhere
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Hom.identity (environment Γ)) τ) p) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerEverywhere Γ τ) p :=
  answer

@[macro_inline, trust_claim] noncomputable def ofLawWeighted
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerEverywhere Γ τ) p) : MassEstimateAnswer encode p := by
  let sourceSafe := Classical.choose answer.denotation
  have denotes := Classical.choose_spec answer.denotation
  let samplerSafe := Classical.choose answer.realization
  apply ofCounted sourceSafe answer.exhibit samplerSafe
  intro input
  have counted := Exact.Law.weightedSampler_counted answer samplerSafe
  rw [denotes] at counted
  exact counted (encode input)

/-- An estimate from a weighted sampler at every environment, tried after the
same estimate from a weighted sampler at the goal's own parameters
(`ofWeighted`), which asks less. -/
def everywhereRank : Core.Rules.PolicyRank := { category := .qualified, value := 900 }

attribute [decompose_bridge weighted → pullback Weighted.LawEstimate.parameterView
  (rank := everywhereRank)] ofLawWeighted

open Ch.Carrier.Space Ch.Carrier.Base
open Ch.Meaning.Safe.FirstOrder

variable {α : Type} {source : Measure.Space α} {environmentEvidence : FirstOrderContext Γ}
  {resultEvidence : Syntax.FirstOrder τ}
  {encoding : Exact.Encoded.Encoding source environmentEvidence}

@[macro_inline, trust_claim] def ofFirstOrderMean
    (target : FirstOrderInterpretation environmentEvidence resultEvidence p)
    (estimate : Code Γ .prob (.real .nonneg))
    (reading : FirstOrderInterpretation environmentEvidence (.real .nonneg) estimate)
    (mean : ∀ input, Measure.lintegral (reading.kernel (encoding.encode input)) ENNReal.finite =
      target.kernel (encoding.encode input) Measure.Set.univ) :
    MassEstimateAnswer (Exact.Encoded.lawEncoding encoding.measurable) p :=
  massEstimateAnswer target.safe
    (e := Hom.comp (Safe.Meaning.meaning estimate reading.safe) (Exact.Encoded.lawEncoding encoding.measurable))
    (fun input => by
      have finiteMeasurable : Measure.ENNRealMeasurable
          (Syntax.FirstOrder.real .nonneg).space ENNReal.finite :=
        Inference.finite_weight_measurable (Measure.MeasurableMap.identity _)
      have equal := mean input
      rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
        FirstOrder.Values.lawMeasure_eq, FirstOrder.Values.lawMeasure_eq] at equal
      have mapped := Measure.lintegral_map
        (Laws.embed .prob (space (.real .nonneg))
          (Safe.Meaning.meaning estimate reading.safe
            (FirstOrder.Values.ofAtomicEnvironmentHom environmentEvidence (encoding.encode input)))).val
        (Comparison.toAtomic (.real .nonneg))
        (FirstOrder.Values.toAtomic_measurable (.real .nonneg)) finiteMeasurable
      have mappedMass := Measure.Measure.map_apply
        (Laws.embed g (space τ) (Safe.Meaning.meaning p target.safe
          (FirstOrder.Values.ofAtomicEnvironmentHom environmentEvidence (encoding.encode input)))).val
        (Comparison.toAtomic resultEvidence) (FirstOrder.Values.toAtomic_measurable resultEvidence)
        (by exact resultEvidence.space.univ)
      rw [mapped, mappedMass] at equal
      exact equal)
    ⟨estimate, reading.safe, rfl⟩

@[macro_inline, trust_claim] noncomputable def ofWeighted
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environmentEvidence p
      encoding) :
    MassEstimateAnswer (Exact.Encoded.lawEncoding encoding.measurable) p := by
  let sourceSafe := Classical.choose answer.denotation
  have denotes := Classical.choose_spec answer.denotation
  let samplerSafe := Classical.choose answer.realization
  have realizes := Classical.choose_spec answer.realization
  apply ofCounted sourceSafe answer.exhibit samplerSafe
  intro input
  have satisfied := answer.satisfaction input
  rw [denotes, realizes] at satisfied
  exact (SFinite.properlyWeightedLaw_one_iff _ _).mpr satisfied

def meanWeightProgram (count : Nat) (population : Code Γ .prob
    (SMC.Forms.Population.populationTy count τ)) : Code Γ .prob (.real .nonneg) :=
  ch% do
    let samples ← population
    return SMC.Forms.Population.meanWeightValue count

@[macro_inline, trust_claim] noncomputable def ofPopulation {count : Nat} [NeZero count]
    (answer : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environmentEvidence count p encoding)
    (resultEvidence : Syntax.FirstOrder τ := by first | assumption | first_order) : MassEstimateAnswer (Exact.Encoded.lawEncoding encoding.measurable) p := by
  let answer := SMC.Population.Kernel.toKernel resultEvidence answer
  let target := Exact.Plan.law_meaning answer
  let population := Classical.choose answer.realization
  have populationLaw := Classical.choose_spec answer.realization
  have invariant : SMC.Forms.Population.PopulationLaw
      (SMC.Forms.Population.churchLanes count)
      (target.kernel.precomp encoding.encode encoding.measurable)
      (population.kernel.precomp encoding.encode encoding.measurable) := by
    have satisfied := SMC.Templates.weightedPopulation_law
      (delivery := SMC.Forms.Population.churchPopulationFamily source environmentEvidence
        resultEvidence encoding.encode encoding.measurable count) answer.satisfaction
    rw [answer.target_of (Core.Law.lawDenotation p target.safe),
      Exact.Plan.familyView_meaning] at satisfied
    rw [populationLaw]
    exact satisfied
  let evidence := SMC.Forms.Population.meanWeightEvidence count environmentEvidence resultEvidence
  let estimate : FirstOrderInterpretation environmentEvidence (.real .nonneg)
      (meanWeightProgram count answer.exhibit) :=
    population.bind (FirstOrderInterpretation.ret evidence.pure)
  apply ofFirstOrderMean target (meanWeightProgram count answer.exhibit) estimate
  intro input
  have measurable : Measure.MeasurableMap
      (SMC.Forms.Population.populationType count resultEvidence).space
      (Syntax.FirstOrder.real .nonneg).space
      (fun draws => (SMC.Forms.Population.meanWeightValue count).eval base evidence.pure
        (draws, encoding.encode input)) :=
    Measure.MeasurableMap.comp evidence.measurable
      (Measure.Space.pair_measurable (Measure.MeasurableMap.identity _)
        (Measure.MeasurableMap.constant _ _ (encoding.encode input)))
  have finiteMeasurable : Measure.ENNRealMeasurable
      (Syntax.FirstOrder.real .nonneg).space ENNReal.finite :=
    Inference.finite_weight_measurable (Measure.MeasurableMap.identity _)
  have mapped := FirstOrderInterpretation.kernel_bind_ret
    (SMC.Forms.Population.populationType count resultEvidence) evidence.pure estimate
    (FirstOrderInterpretation.ret evidence.pure) (encoding.encode input) measurable
  refine (congrArg (fun law => Measure.lintegral law ENNReal.finite) mapped).trans ?_
  rw [Measure.lintegral_map _ _ _ finiteMeasurable]
  rw [FirstOrderInterpretation.kernel_congr estimate.source population rfl]
  refine (Measure.lintegral_congr _ fun draws => congrArg ENNReal.finite
    (SMC.Forms.Population.meanWeight_eval count evidence.pure draws
      (encoding.encode input))).trans ?_
  exact Inference.empirical_mass_unbiased (invariant input)

attribute [decompose_bridge weighted → pullback Weighted.LawEstimate.parameterView
  (rank := Core.Rules.Rank.qualifiedGeneral)] ofWeighted

section PopulationAt

open SMC.Population (Resample.mean_safe Resample.mean_meaning Ancestor.ancestor_unbiased)
open SMC.Forms.Population (meanWeightValue churchLanes populationTy)

variable (count : Nat) [NeZero count]

omit [NeZero count] in
theorem meanWeightProgram_safe {population : Code Γ .prob (populationTy count τ)}
    (safe : Safe population Measure.Set.univ) :
    Safe (meanWeightProgram count population) Measure.Set.univ :=
  Safe.bind safe (Safe.ret (Resample.mean_safe count))

omit [NeZero count] in
/-- The mean-weight program's law is the population's law read at its mean
weight. -/
theorem meanWeightProgram_law {population : Code Γ .prob (populationTy count τ)}
    (safe : Safe population Measure.Set.univ) (input : (environment Γ).Carrier) :
    Laws.embed .prob (space (.real .nonneg))
        (Safe.Meaning.meaning (meanWeightProgram count population)
          (meanWeightProgram_safe count safe) input) =
      SFinite.map
        (Hom.comp (Safe.Meaning.meaning (meanWeightValue count) (Resample.mean_safe count))
          (Space.pair (Hom.identity _) (Hom.constant _ (environment Γ) input)))
        (Laws.embed .prob (space (populationTy count τ))
          (Safe.Meaning.meaning population safe input)) := by
  refine (Safe.Meaning.bind_embed_everywhere population _ (meanWeightProgram_safe count safe) safe
    (Safe.ret (Resample.mean_safe count)) input).trans ?_
  refine SFinite.bind_congr rfl fun draws => ?_
  exact MCMC.Invariant.Bind.ret_law (Resample.mean_safe count) _ _

/-- A population's empirical law has the mean weight as its mass. -/
theorem laneEmpirical_mass (draws : (space (populationTy count τ)).Carrier) :
    SFinite.mass (space τ) (SMC.Population.Law.laneEmpirical count τ draws) =
      ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index) := by
  have one : ∀ law : Probability.Law (space (.index [count])),
      (SFinite.ofProbability law).val Measure.Set.univ = ENNReal.one :=
    fun law => law.val.property.univ_eq_one
  rw [← Ancestor.ancestor_unbiased count draws, SFinite.mass_scale, SFinite.mass_map,
    SFinite.mass_apply]
  erw [one]
  exact ENNReal.mul_one _

/-- A weighted population answer at any encoding estimates the target's mass
by its mean weight: the population's expected empirical law is the target,
and an empirical law's mass is its mean weight. It is stated at any result
type. -/
@[macro_inline, trust_claim] noncomputable def ofPopulationAt
    (answer : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode τ count) p) :
    MassEstimateAnswer encode p := by
  let sourceSafe := Classical.choose answer.denotation
  have denotes := Classical.choose_spec answer.denotation
  let populationSafe := Classical.choose answer.realization
  have realizes := Classical.choose_spec answer.realization
  have satisfied := answer.satisfaction
  rw [denotes, realizes] at satisfied
  have empirical := (SMC.Population.Law.sat_weightedPopulationAt_empirical encode τ count
    _ _).mp satisfied
  refine massEstimateAnswer sourceSafe (fun x => ?_)
    ⟨meanWeightProgram count answer.exhibit, meanWeightProgram_safe count populationSafe, rfl⟩
  change Measure.lintegral (Laws.embed .prob (space (.real .nonneg))
      (Safe.Meaning.meaning (meanWeightProgram count answer.exhibit)
        (meanWeightProgram_safe count populationSafe) (encode x))).val ENNReal.finite =
    SFinite.mass (space τ) (Laws.embed g (space τ) (Safe.Meaning.meaning p sourceSafe (encode x)))
  have finiteMeasurable : Measure.ENNRealMeasurable
      (space (.real .nonneg)).toMeasurable ENNReal.finite :=
    SFinite.weight_measurable SFinite.finiteWeight
  rw [meanWeightProgram_law count populationSafe, SFinite.map_val,
    Measure.lintegral_map _ _ _ finiteMeasurable]
  erw [← empirical x]
  rw [SFinite.mass_bind]
  refine Measure.lintegral_congr _ fun draws => ?_
  rw [laneEmpirical_mass]
  exact congrArg ENNReal.finite (Resample.mean_meaning count _ draws)

end PopulationAt

end RePPL.Inference.SMC.WeightedMass
