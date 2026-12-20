module

public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.SMC
public import RePPL.Inference.SMC.Particle.Gibbs
public import RePPL.Inference.SMC.Particle.Selection
public import RePPL.Inference.Weighted.Law
public import Probability.Inference.Selection
public import Probability.Measure.AlmostEverywhere.Transport
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

open Syntax.Core Syntax.Type
open RePPL.Inference.SMC.Forms.Population (populationTy replicateProgram)
open RePPL.Inference.SMC.Population.Conditional.Seed (importanceProgram)

/-- Canonical `count`-particle SIR population: `count` independent draws
`(x_i, w(x_i))` from `proposal` weighted by `weight`. Definitionally matches
the forward population paired with `Gibbs.conditionalImportance`. -/
def Syntax.Core.Code.sirPopulation {context : Ctx} {ty : Ty} (count : Nat)
    (proposal : context ⊢ Prob ty) (weight : (context, ty) ⊢ ℝ≥0) :
    context ⊢ Prob (populationTy count ty) :=
  replicateProgram count (importanceProgram proposal weight)

/-- Canonical `count`-particle weighted SIR sampler: draw an SIR population and
select one lane by categorical weight (falling back uniformly when total weight
vanishes), returning `(x_k, Ẑ)` where `Ẑ` is the population mean weight. -/
def Syntax.Core.Code.sirWeighted {context : Ctx} {ty : Ty} (count : Nat) [NeZero count]
    (proposal : context ⊢ Prob ty) (weight : (context, ty) ⊢ ℝ≥0) :
    context ⊢ Prob (ty × ℝ≥0) :=
  Syntax.Core.Code.selectWeighted count (Syntax.Core.Code.sirPopulation count proposal weight)

/-- Canonical `count`-particle Sampling-Importance-Resampling (SIR) sampler:
draw an SIR population and return the value `x_k` of a lane selected by
categorical weight (uniform fallback when total weight vanishes). -/
def Syntax.Core.Code.sir {context : Ctx} {ty : Ty} (count : Nat) [NeZero count]
    (proposal : context ⊢ Prob ty) (weight : (context, ty) ⊢ ℝ≥0) :
    context ⊢ Prob ty :=
  Syntax.Core.Code.select count (Syntax.Core.Code.sirPopulation count proposal weight)

end RePPL.Ch

namespace RePPL.Inference.SMC.SIR

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Tools
open RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Weighting
open RePPL.Inference.Exact.Forms.MonteCarlo
open RePPL.Inference.SMC.Forms.Population
open RePPL.Inference.SMC.Population.Conditional.Seed
open RePPL.Inference.SMC.Particle
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax
open Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section PositiveWeights

/-- A finite sum of nonnegative reals containing a nonzero entry is nonzero. -/
@[trust_claim] theorem listSum_ne_zero_of_mem {entries : List NNReal} {value : NNReal}
    (member : value ∈ entries) (positive : value ≠ NNReal.zero) :
    NNReal.additiveLaws.listSum entries ≠ NNReal.zero := by
  induction entries with
  | nil => cases member
  | cons head tail rest =>
    intro totalZero
    obtain ⟨headZero, tailZero⟩ := NNReal.add_eq_zero_iff.mp totalZero
    cases member with
    | head => exact positive headZero
    | tail _ memTail => exact rest memTail tailZero

/-- Any population with at least one lane of positive weight has positive total
weight. -/
@[trust_claim] theorem totalWeight_ne_zero_of_lane {α ι : Type} (lanes : Lanes ι)
    {draws : ι → α × NNReal} {lane : ι} (member : lane ∈ lanes.list)
    (positive : (draws lane).2 ≠ NNReal.zero) :
    totalWeight lanes draws ≠ NNReal.zero :=
  listSum_ne_zero_of_mem (List.mem_map_of_mem (f := fun idx => (draws idx).2) member) positive

/-- On `Fin (extent + 1)` lanes, positivity of any single lane implies positive
total weight. -/
@[trust_claim] theorem totalWeight_fin_ne_zero_of_lane {α : Type} {extent : Nat}
    {draws : Fin (extent + 1) → α × NNReal} (lane : Fin (extent + 1))
    (positive : (draws lane).2 ≠ NNReal.zero) :
    totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero :=
  totalWeight_ne_zero_of_lane (Lanes.fin (extent + 1)) (List.mem_finRange lane) positive

/-- Finite conjunction of almost-everywhere predicates over `Fin count`. -/
@[trust_claim] theorem ae_all_fin {α : Type} {space : Space α} {measure : Measure space} :
    ∀ {count : Nat} {predicate : Fin count → α → Prop},
      (∀ lane : Fin count, measure.AE (predicate lane)) →
      measure.AE (fun point => ∀ lane : Fin count, predicate lane point)
  | 0, _, _ => Measure.ae_of_forall fun _ lane => lane.elim0
  | _ + 1, _, held =>
    ((held 0).and (ae_all_fin fun lane => held lane.succ)).mono fun _ ⟨h0, hrest⟩ lane =>
      Fin.cases h0 hrest lane

end PositiveWeights

section Interpretations

variable {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

private theorem importancePair_pure (total : ty.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      Val (.real .nonneg :: ty :: context) (.product ty (.real .nonneg))) := by
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, total]

/-- First-order reading of `Seed.importanceProgram proposal weight.value`. -/
@[trust_claim] theorem importanceProgramFirstOrder
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (importanceProgram proposal weight.value) :=
  proposalMeaning.bind
    ((FirstOrderInterpretation.ret (o := .real .nonneg) weight.evidence.pure).bind
      (FirstOrderInterpretation.ret (importancePair_pure result.total)))

/-- Kernel law of `Seed.importanceProgram`: push the proposal forward along
`x ↦ (x, weight(x, input))`. -/
@[trust_claim] theorem importanceProgram_apply
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) :
    (importanceProgramFirstOrder proposalMeaning weight).kernel input =
      (proposalMeaning.kernel input).map (fun x => (x, weight.eval (x, input)))
        (weighted_pair_measurable environment result weight input) := by
  let tailI : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product result (.real .nonneg))
      (.bind (.ret weight.value) (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
    (FirstOrderInterpretation.ret (o := .real .nonneg) weight.evidence.pure).bind
      (FirstOrderInterpretation.ret (importancePair_pure result.total))
  let retPairI : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.product result (.real .nonneg)) (.ret (.pair (.var (.tail .head)) (.var .head))) :=
    FirstOrderInterpretation.ret (importancePair_pure result.total)
  refine (FirstOrderInterpretation.kernel_bind_apply result
      (importanceProgramFirstOrder proposalMeaning weight) tailI input).trans ?_
  refine (congrArg (Measure.bind (proposalMeaning.kernel input))
      (Kernel.ext fun x => ?_)).trans
    (Measure.bind_deterministic _ _ (weighted_pair_measurable environment result weight input))
  rw [Kernel.precomp_apply]
  change tailI.kernel (x, input) =
    Measure.dirac (FirstOrder.product result (.real .nonneg)).space (x, weight.eval (x, input))
  refine (FirstOrderInterpretation.kernel_ret_bind (.real .nonneg) weight.evidence.pure
      tailI retPairI (x, input)).trans ?_
  refine (FirstOrderInterpretation.kernel_ret_eval (importancePair_pure result.total) retPairI
      (weight.eval (x, input), x, input)).trans ?_
  simp only [phrase_eval, Var.get]

/-- First-order reading of `Code.sirPopulation count proposal weight.value`. -/
@[trust_claim] theorem sirPopulationFirstOrder (count : Nat)
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment (populationType count result)
      (Code.sirPopulation count proposal weight.value) :=
  drawsFirstOrder count (importanceProgramFirstOrder proposalMeaning weight)

/-- First-order reading of `Code.sirWeighted count proposal weight.value`. -/
@[trust_claim] theorem sirWeightedFirstOrder (count : Nat) [NeZero count]
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Code.sirWeighted count proposal weight.value) :=
  Selection.selectWeightedFirstOrder count environment result
    (sirPopulationFirstOrder count proposalMeaning weight)

/-- First-order reading of `Code.sir count proposal weight.value`. -/
@[trust_claim] theorem sirFirstOrder (count : Nat) [NeZero count]
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment result
      (Code.sir count proposal weight.value) :=
  Selection.selectFirstOrder count environment result
    (sirPopulationFirstOrder count proposalMeaning weight)

/-- Each `Fin` lane of `Code.sirPopulation` has the importance-weighted proposal
marginal `x ↦ (x, weight(x, input))`. -/
@[trust_claim] theorem sirPopulation_lane_apply (count : Nat) [NeZero count]
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) (lane : Fin count) :
    (Lanes.finPopulation
        ((sirPopulationFirstOrder count proposalMeaning weight).kernel input)).map
        (fun draws => draws lane)
        (Space.coordinate_measurable
          (fun _ : Fin count => Space.product result.space nonnegativeBorel) lane) =
      (proposalMeaning.kernel input).map (fun x => (x, weight.eval (x, input)))
        (weighted_pair_measurable environment result weight input) := by
  unfold Lanes.finPopulation
  rw [Measure.map_comp]
  have coordEq :
      ((fun draws : Fin count → ty.denote base × NNReal => draws lane) ∘ Lanes.tableFin) =
        fun table : Shape.Index [count] → ty.denote base × NNReal => table (lane, ()) :=
    rfl
  refine (Measure.map_congr_function _ _
      (Space.coordinate_measurable
        (fun _ : Shape.Index [count] => Space.product result.space nonnegativeBorel) (lane, ()))
      coordEq).trans ?_
  have laneK := draws_lane_kernel count (sirPopulationFirstOrder count proposalMeaning weight)
    (importanceProgramFirstOrder proposalMeaning weight) (lane, ()) input
  exact laneK.trans (importanceProgram_apply proposalMeaning weight input)

/-- Every lane of `Code.sirPopulation` carries a positive weight almost surely
whenever `weight` is positive almost surely under `proposal`. -/
@[trust_claim] theorem sirPopulation_lane_positive (count : Nat) [NeZero count]
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context)
    (weightPosAe : (proposalMeaning.kernel input).AE fun x => weight.eval (x, input) ≠ NNReal.zero)
    (lane : Fin count) :
    (Lanes.finPopulation
        ((sirPopulationFirstOrder count proposalMeaning weight).kernel input)).AE fun draws =>
      (draws lane).2 ≠ NNReal.zero := by
  have lanePosMeas : (Space.product result.space nonnegativeBorel).Measurable
      (fun draw : ty.denote base × NNReal => draw.2 ≠ NNReal.zero) :=
    Space.second_measurable result.space nonnegativeBorel
      (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
  refine (Measure.ae_map_iff (fun draws : Fin count → ty.denote base × NNReal => draws lane)
      (Space.coordinate_measurable
        (fun _ : Fin count => Space.product result.space nonnegativeBorel) lane)
      lanePosMeas).mp ?_
  erw [sirPopulation_lane_apply count proposalMeaning weight input lane]
  exact (Measure.ae_map_iff (fun x => (x, weight.eval (x, input))) _ lanePosMeas).mpr weightPosAe

/-- All `count` lanes of `Code.sirPopulation` are simultaneously positive almost
surely when `weight` is positive `proposal`-almost surely. -/
@[trust_claim] theorem sirPopulation_allLanes_positive (count : Nat) [NeZero count]
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context)
    (weightPosAe : (proposalMeaning.kernel input).AE fun x => weight.eval (x, input) ≠ NNReal.zero) :
    (Lanes.finPopulation
        ((sirPopulationFirstOrder count proposalMeaning weight).kernel input)).AE fun draws =>
      ∀ lane : Fin count, (draws lane).2 ≠ NNReal.zero :=
  ae_all_fin fun lane =>
    sirPopulation_lane_positive count proposalMeaning weight input weightPosAe lane

/-- For `extent + 1` particles, `Code.sirPopulation` has almost surely positive
total weight whenever `weight` is positive `proposal`-almost surely. -/
@[trust_claim] theorem sirPopulation_totalWeight_positive (extent : Nat)
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context)
    (weightPosAe : (proposalMeaning.kernel input).AE fun x => weight.eval (x, input) ≠ NNReal.zero) :
    (Lanes.finPopulation
        ((sirPopulationFirstOrder (extent + 1) proposalMeaning weight).kernel input)).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero :=
  (sirPopulation_lane_positive (extent + 1) proposalMeaning weight input weightPosAe 0).mono
    fun _ h0 => totalWeight_fin_ne_zero_of_lane 0 h0

/-- Interpretation-independent form of `sirPopulation_totalWeight_positive`,
matching the `positive` obligation of `Selection.strictSelectionReciprocal` and
`Selection.selectionDensity`. -/
@[trust_claim] theorem sirPopulation_totalWeight_positive_any (extent : Nat)
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context)
    (weightPosAe : (proposalMeaning.kernel input).AE fun x => weight.eval (x, input) ≠ NNReal.zero)
    (meaning : FirstOrderInterpretation environment (populationType (extent + 1) result)
      (Code.sirPopulation (extent + 1) proposal weight.value)) :
    (Lanes.finPopulation (meaning.kernel input)).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero := by
  have same := FirstOrderInterpretation.kernel_congr meaning
    (sirPopulationFirstOrder (extent + 1) proposalMeaning weight) rfl
  rw [same]
  exact sirPopulation_totalWeight_positive extent proposalMeaning weight input weightPosAe

/-- Total-weight positivity of `Code.sirPopulation` from pointwise positivity
of the importance weight. -/
@[trust_claim] theorem sirPopulation_totalWeight_positive_of_forall (extent : Nat)
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (weight : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context)
    (weightPos : ∀ x, weight.eval (x, input) ≠ NNReal.zero)
    (meaning : FirstOrderInterpretation environment (populationType (extent + 1) result)
      (Code.sirPopulation (extent + 1) proposal weight.value)) :
    (Lanes.finPopulation (meaning.kernel input)).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero :=
  sirPopulation_totalWeight_positive_any extent proposalMeaning weight input
    (Measure.ae_of_forall weightPos) meaning

end Interpretations

section Answers

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- `Code.sirPopulation` answers `WeightedPopulationAnswer` unconditionally
(without requiring positive total weight). -/
@[macro_inline, trust_claim] def sirPopulationAnswer (count : Nat) [NeZero count]
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding) :
    Exact.Encoded.WeightedPopulationAnswer source environment count target encoding :=
  Templates.populationOfWeighted (Templates.importanceStep proposalMeaning density)

/-- Canonical Conditional Importance Sampling (CIS) conditional population for
`Code.sirPopulation (extent + 1) proposal density.exhibit.value`. -/
@[macro_inline, trust_claim] def sirConditional (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    Gibbs.Encoded.ChurchConditionalAnswer extent source environment
      (Code.sirPopulation (extent + 1) proposal density.exhibit.value) target encoding :=
  Gibbs.conditionalImportance proposalMeaning density targetSafe

/-- Unconditional proper-weighting guarantee for `Code.sirWeighted`: drawing an
`extent + 1`-particle SIR population and selecting one lane by weight with the
mean weight `Ẑ` is properly weighted for `target` WITHOUT requiring almost
surely positive total weight (at `∑ w_i = 0`, both `Ẑ` and the weighted law
vanish consistently). -/
@[macro_inline, trust_claim] def sirWeightedSampler (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetMeaning : FirstOrderInterpretation environment result target) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer source environment target encoding := by
  let popMeaning := sirPopulationFirstOrder (extent + 1) proposalMeaning density.exhibit
  let weightedMeaning := sirWeightedFirstOrder (extent + 1) proposalMeaning density.exhibit
  let kernelAnswer : Weighted.Answer.ChurchWeightedSamplerAnswer source environment result
      encoding.encode encoding.measurable target :=
    { exhibit := Code.sirWeighted (extent + 1) proposal density.exhibit.value
      holds := by
        apply law_view_of targetMeaning
        refine ⟨weightedMeaning.kernel.precomp encoding.encode encoding.measurable,
          fun parameter => ?_, ⟨weightedMeaning, rfl⟩⟩
        rw [Kernel.precomp_apply, Kernel.precomp_apply]
        change ProperlyWeighted (targetMeaning.kernel (encoding.encode parameter))
          ((Selection.selectWeightedFirstOrder (extent + 1) environment result popMeaning).kernel
            (encoding.encode parameter))
        rw [Selection.selectWeighted_fin extent environment result popMeaning
          (encoding.encode parameter)]
        have targetIsDensity : Measure.IsDensity (targetMeaning.kernel (encoding.encode parameter))
            (proposalMeaning.kernel (encoding.encode parameter))
            (fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter))) := by
          obtain ⟨_, isDensity⟩ := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
          have atParam := isDensity parameter
          rw [law_target_reading_apply density targetMeaning parameter, Kernel.precomp_apply] at atParam
          have witnessEq : density.witness parameter =
              fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
            funext fun point => (density.realization parameter point).symm
          rw [← witnessEq]
          exact atParam
        have impProper : ProperlyWeighted (targetMeaning.kernel (encoding.encode parameter))
            ((importanceProgramFirstOrder proposalMeaning density.exhibit).kernel
              (encoding.encode parameter)) := by
          rw [importanceProgram_apply proposalMeaning density.exhibit (encoding.encode parameter)]
          refine ⟨(proposalMeaning.kernel_isProbability (encoding.encode parameter)).map _ _, ?_⟩
          refine (Measure.eq_iff_lintegral _ _).mpr fun f mf => ?_
          rw [lintegral_barycenter _ mf,
            lintegral_map _ _ (weighted_pair_measurable environment result density.exhibit
              (encoding.encode parameter)) (weighted_integrand_measurable mf),
            targetIsDensity,
            lintegral_withDensity _
              (finite_weight_measurable (density_value_measurable environment result
                density.exhibit (encoding.encode parameter))) mf]
          rfl
        have empFin : EmpiricalInvariant (Lanes.fin (extent + 1))
            (targetMeaning.kernel (encoding.encode parameter))
            (Lanes.finPopulation (popMeaning.kernel (encoding.encode parameter))) :=
          empirical_replicate
            ((popMeaning.kernel_isProbability (encoding.encode parameter)).map _
              (Lanes.tableFin_measurable (extent + 1)))
            (fun lane =>
              (sirPopulation_lane_apply (extent + 1) proposalMeaning density.exhibit
                (encoding.encode parameter) lane).trans
                (importanceProgram_apply proposalMeaning density.exhibit
                  (encoding.encode parameter)).symm)
            impProper
        exact selected_properlyWeighted empFin
          (Lanes.uniformFallback extent result.space)
          (Lanes.uniformFallback_markov extent result.space) }
  exact Weighted.Law.toLaw kernelAnswer

end Answers

end RePPL.Inference.SMC.SIR
