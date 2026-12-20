module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.SMC
public import Probability.Inference.Population.Consistency
meta import Trust.Claim

@[expose] public section

/-! # Consistent populations from a family of target moves

A family of moves run from `N` independent weighted draws gives a
population whose self-normalized estimate converges in probability to the
normalized model's expectation as `N` grows. The route is probability's population
L² law (`EmpiricalL2`): each step carries it to the next target, and the
constant it reaches never reads `N`.

Each step consumes one landed theorem, and RePPL supplies its certificates
from the Church code:

| step         | theorem                          | certificate                                  |
|--------------|----------------------------------|----------------------------------------------|
| initial      | `initial_l2`                     | `draws_lane_law`, `draws_lane_pair`          |
| `propagate`  | `propagation_l2`                 | `lane_marginals`, `lane_pairwise`            |
| `smcp3`      | `propagation_l2`, `lanewise_l2`  | the same, on the extended draw               |
| `rejuvenate` | `propagation_l2` at `unitWeight` | `rejuvenate_lane_apply`                      |
| `resample`   | `resampling_l2`                  | `resample_law`, `ancestors_independent`      |
| `final`      | `lanewise_l2`                    | `lanewise_apply`                             |

`lane_pairwise` and `ancestors_independent` read independence off `vmap`
through `lintegral_vmap_pair`. The increment bounds are the caller's
(`StepBounds`), almost surely under each step's proposal and read at every
encoded parameter. `StepBounds.andThen` composes them, and `smcConsistentAnswer`
answers the consistent expectation request for the normalized model with the
ratio `(Σ_j f(x_j) w_j) / (Σ_j w_j)` at every size.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Consistency

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open Probability.Inference
open Probability.Analysis (categorical)
open Probability.Analysis.Real (abs)
open RePPL.Inference.Core
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Kernel Ch.Carrier.Reduce Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Independent lanes -/

section Lanes

variable (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next)

/-- Given the population, distinct lanes of a lane program are independent. -/
@[trust_claim] theorem lane_pairwise (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) lane)
    (input : Env base context) :
    PairwiseProduct (ι := Shape.Index [count]) (space := currentType.space)
      (result := nextType.space)
      (Exact.Weighting.sectionAt
        (SMC.Forms.Population.laneProgramFirstOrder environment currentType nextType count
          laneMeaning).kernel
        input) := by
  let reading := SMC.Forms.Population.laneProgramFirstOrder environment currentType nextType
    count laneMeaning
  let renamed := laneMeaning.rename
    (Renaming.lift (Renaming.weaken (SMC.Forms.Population.populationTy count current)))
    (FirstOrderContext.cons (.product currentType (.real .nonneg))
      (FirstOrderContext.cons (SMC.Forms.Population.populationType count currentType)
        environment))
  intro draws first second distinct function measurable
  rw [SMC.Forms.Population.lane_marginals_reading environment currentType nextType count
      reading laneMeaning input draws first,
    SMC.Forms.Population.lane_marginals_reading environment currentType nextType count reading
      laneMeaning input draws second]
  have native : IndependentPair (reading.kernel (draws, input)) (fun table => table first)
      (fun table => table second) (laneMeaning.kernel (draws first, input))
      (laneMeaning.kernel (draws second, input)) := by
    intro function measurable
    refine (congrArg (fun law => lintegral law fun table => function (table first, table second))
        (FirstOrderInterpretation.kernel_vmap_apply (.product currentType (.real .nonneg)) reading
          renamed (SMC.Forms.Population.populationType count currentType).total
          (draws, input))).trans
      ?_
    refine (GradedKernel.lintegral_product_pair [count] _ first second distinct (draws, input)
        function measurable).trans
      ?_
    simp only [phrase_eval, Var.get]
    change lintegral (renamed.kernel (draws first, draws, input)) (fun value =>
      lintegral (renamed.kernel (draws second, draws, input)) (fun other => function (value, other))) = _
    simp only [FirstOrderInterpretation.kernel_rename_apply renamed laneMeaning, Renaming.eval_lift,
      Renaming.eval_weaken]
  exact native function measurable

variable {environment}

/-- Distinct lanes of replicated draws are independent, each with the
sampler's law. -/
@[trust_claim] theorem draws_lane_pair (count : Nat) {result : FirstOrder ty}
    {program : context ⊢ Prob ty} (sampler : FirstOrderInterpretation environment result program)
    (first second : Shape.Index [count]) (distinct : first ≠ second) (input : Env base context) :
    IndependentPair ((Exact.Forms.MonteCarlo.drawsFirstOrder count sampler).kernel input)
      (fun table => table first) (fun table => table second) ((sampler).kernel input)
      ((sampler).kernel input) := by
  intro function measurable
  rw [Exact.Forms.MonteCarlo.draws_kernel count _ sampler input]
  exact GradedKernel.lintegral_product_pair [count] (fun _ => sampler.graded) first second distinct
    input function measurable

/-- At positive total weight, distinct children draw their ancestors
independently, each from the categorical law of the weights. -/
@[trust_claim] theorem ancestors_independent (count : Nat) [NeZero count] (result : FirstOrder ty)
    (input : Env base context) :
    IndependentAncestors (SMC.Forms.Population.churchLanes count)
      (SMC.Forms.Population.ancestorKernel count environment result input) where
  marginal draws positive child := SMC.Forms.Population.ancestors_marginal count environment
    result input draws child positive
  pair draws positive first second distinct function measurable := by
    let reading := SMC.Forms.Population.ancestorsFirstOrder count environment result
    let guarded := FirstOrderContext.cons .unit
      (FirstOrderContext.cons (SMC.Forms.Population.populationType count result) environment)
    let lane := (SMC.Forms.Population.ancestorDrawFirstOrder count environment result).rename
      (Renaming.lift (Renaming.weaken .unit)) (FirstOrderContext.cons (.index [count]) guarded)
    have drawn : ∀ child,
        lane.kernel (child, (), draws, input) =
          categorical (SMC.Forms.Population.churchLanes count).list fun position =>
            (draws position).2 := by
      intro child
      rw [FirstOrderInterpretation.kernel_rename_apply lane
          (SMC.Forms.Population.ancestorDrawFirstOrder count environment result),
        Renaming.eval_lift, Renaming.eval_weaken]
      exact SMC.Forms.Population.ancestorDraw_apply count environment result input draws child
        positive
    let identity : FirstOrderInterpretation guarded (.tensor [count] (.index [count]))
        (.ret (.tabulate (.var .head))) :=
      .ret (value := _)
        (show ValueEvidence guarded (.tensor [count] (.index [count])) (.tabulate (.var .head))
          from ⟨_,
            Exact.Forms.MonteCarlo.index_tensor_measurable (environment := guarded) count⟩).pure
    let sampled : FirstOrderInterpretation guarded (.tensor [count] (.index [count]))
        (.vmap (.tabulate (.var .head))
          ((SMC.Forms.Population.ancestorDraw count).rename
            (Renaming.lift (Renaming.weaken .unit)))) :=
      .vmap (.index [count]) (FirstOrder.index [count]).total lane
    refine (congrArg (fun measure => lintegral measure _)
        ((Exact.Weighting.sectionAt_apply _ input draws).trans
          (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit reading identity sampled
            (SMC.Forms.Population.positiveTotalEvidence count environment result).pure
            (draws, input)))).trans
      ?_
    rw [SMC.Forms.Population.positiveTotal_eval_positive count _ draws input positive]
    change lintegral (sampled.kernel ((), draws, input)) _ = _
    rw [FirstOrderInterpretation.kernel_vmap_apply (.index [count]) _ lane (show Core.Pure
          (.tabulate (.var .head) :
            (context, SMC.Forms.Population.populationTy count ty, Ty.unit) ⊢ (Fin [count])^[count])
          from rfl)]
    refine (GradedKernel.lintegral_product_pair [count] _ first second distinct ((), draws, input)
        function measurable).trans
      ?_
    simp only [phrase_eval, Var.get]
    change lintegral (lane.kernel (first, (), draws, input)) (fun value =>
      lintegral (lane.kernel (second, (), draws, input)) (fun other => function (value, other))) = _
    rw [drawn first, drawn second]
    rfl

end Lanes

/-! ### Step laws -/

section Steps

variable (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next) (count : Nat) [NeZero count]
  {population : Measure (populationSpace (Shape.Index [count]) currentType.space)}
  {constant weight bound : NNReal}

/-- A propagation step whose increment is a sequential Radon-Nikodym weight at
most `bound` carries the L² law to the next target. It multiplies the constant
by `bound²` after adding the square of the incoming weight bound, and
multiplies the weight bound by `bound`. -/
@[trust_claim] theorem propagate_l2 {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (incrementSafe : Meaning.Safe increment.value Set.univ) (input : Env base context)
    {sourceTarget : Measure currentType.space} {nextTarget : Measure nextType.space}
    (rn : SeqRN sourceTarget nextTarget
      (Exact.Weighting.sectionAt (proposalMeaning).kernel input)
      (SMC.Forms.Population.incrementAt environment currentType nextType increment input))
    (bounded : ∀ value,
      (Exact.Weighting.sectionAt (proposalMeaning).kernel input value).AE fun proposed =>
        NNReal.le
          (SMC.Forms.Population.incrementAt environment currentType nextType increment input
            (value, proposed))
          bound)
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (SMC.Forms.Population.churchLanes count) population sourceTarget
      constant) :
    EmpiricalL2 (SMC.Forms.Population.churchLanes count)
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.laneProgramFirstOrder environment currentType nextType count
            (SMC.Forms.Population.propagateLaneFirstOrder environment currentType nextType
              proposalMeaning increment incrementSafe)).kernel
          input))
        nextTarget
        (NNReal.mul (NNReal.mul bound bound) (NNReal.add constant (NNReal.mul weight weight))) ∧
      WeightBounded
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.laneProgramFirstOrder environment currentType nextType count
            (SMC.Forms.Population.propagateLaneFirstOrder environment currentType nextType
              proposalMeaning increment incrementSafe)).kernel
          input))
        (NNReal.mul weight bound) := by
  let lane := SMC.Forms.Population.propagateLaneFirstOrder environment currentType nextType
    proposalMeaning increment incrementSafe
  have marginals := SMC.Forms.Population.laneMarginals_congr
    (SMC.Forms.Population.lane_marginals_reading environment currentType nextType count
      (SMC.Forms.Population.laneProgramFirstOrder environment currentType nextType count lane)
      lane input)
    (SMC.Forms.Population.propagate_lane_apply environment currentType nextType proposalMeaning
      increment incrementSafe input)
  have incrementBounded : ∀ value,
      (incrementKernel (Exact.Weighting.sectionAt (proposalMeaning).kernel input)
          (Exact.Weighting.sectionAtFinite proposalMeaning.kernel_isSFinite input)
          (SMC.Forms.Population.incrementAt environment currentType nextType increment input)
          (SMC.Forms.Population.incrementAt_measurable environment currentType nextType
            increment input)
          value).AE
        fun draw => NNReal.le draw.2 bound := fun value => by
    rw [incrementKernel_apply]
    exact ae_map_weight_le _ (bounded value)
  have incrementMarkov := incrementKernel_markov (fun value => by
      rw [Exact.Weighting.sectionAt_apply]
      exact proposalMeaning.kernel_isProbability (value, input))
    (Exact.Weighting.sectionAtFinite proposalMeaning.kernel_isSFinite input)
    (SMC.Forms.Population.incrementAt_measurable environment currentType nextType increment
      input)
  have propagated := propagation_l2 probability incrementMarkov incrementBounded
    (SMC.Forms.Population.lane_markov environment currentType nextType count
      (SMC.Forms.Population.propagateLaneFirstOrder environment currentType nextType
        proposalMeaning increment incrementSafe)
      input)
    marginals
    (lane_pairwise environment currentType nextType count
      (SMC.Forms.Population.propagateLaneFirstOrder environment currentType nextType
        proposalMeaning increment incrementSafe)
      input)
    weights l2
  rw [(seq_rn_iff_bind (Exact.Weighting.sectionAtFinite proposalMeaning.kernel_isSFinite input)
        (SMC.Forms.Population.incrementAt_measurable environment currentType nextType increment
          input)).mp
      rn] at propagated
  exact ⟨propagated,
    propagation_weight_bounded (SMC.Forms.Population.churchLanes count) incrementBounded
      marginals weights⟩

/-- An SMCP3 step whose density at the transformed point is at most `bound`
carries the L² law to the next target with propagation's constant: it
propagates to the extended target, then forgets the reverse auxiliary lane by
lane. -/
@[trust_claim] theorem smcp3_l2 {auxiliary reverse : Ty} (auxiliaryType : FirstOrder auxiliary)
    (reverseType : FirstOrder reverse) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ)
    (density : Exact.Plan.ChurchValue
      (FirstOrderContext.cons (.product nextType reverseType) environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) (input : Env base context)
    {sourceTarget : Measure currentType.space} {nextTarget : Measure nextType.space}
    {backward : Kernel nextType.space reverseType.space}
    (backwardMarkov : ∀ value, Measure.IsProbability (backward value))
    (backwardFinite : Kernel.IsSFinite backward)
    (answer : nextTarget.semiproduct backward backwardFinite =
      ((sourceTarget.semiproduct (Exact.Weighting.sectionAt (forwardMeaning).kernel input)
            (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)).map
          (SMC.Forms.Population.transformAt environment currentType nextType auxiliaryType
            reverseType transform input)
          (SMC.Forms.Population.transformAt_measurable environment currentType nextType
            auxiliaryType reverseType transform input)).withDensity
        (fun pair =>
          ENNReal.finite (SMC.Forms.Population.densityAt environment nextType reverseType
            density input pair)))
    (bounded : ∀ value,
      (Exact.Weighting.sectionAt (forwardMeaning).kernel input value).AE fun auxiliaryValue =>
        NNReal.le
          (SMC.Forms.Population.densityAt environment nextType reverseType density input
            (SMC.Forms.Population.transformAt environment currentType nextType auxiliaryType
              reverseType transform input (value, auxiliaryValue)))
          bound)
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (SMC.Forms.Population.churchLanes count) population sourceTarget
      constant) :
    EmpiricalL2 (SMC.Forms.Population.churchLanes count)
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.smcp3FirstOrder environment currentType nextType auxiliaryType
            reverseType count forwardMeaning transform transformSafe density densitySafe).kernel
          input))
        nextTarget
        (NNReal.mul (NNReal.mul bound bound) (NNReal.add constant (NNReal.mul weight weight))) ∧
      WeightBounded
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.smcp3FirstOrder environment currentType nextType auxiliaryType
            reverseType count forwardMeaning transform transformSafe density densitySafe).kernel
          input))
        (NNReal.mul weight bound) := by
  refine (congrArg
      (fun kernel =>
        EmpiricalL2 (SMC.Forms.Population.churchLanes count) (population.bind kernel)
            nextTarget _ ∧ WeightBounded (population.bind kernel) _)
      (SMC.Forms.Population.smcp3_apply environment currentType nextType auxiliaryType
        reverseType count forwardMeaning transform transformSafe density densitySafe input)).mpr
    ?_
  refine (congrArg
      (fun measure =>
        EmpiricalL2 (SMC.Forms.Population.churchLanes count) measure nextTarget _ ∧
          WeightBounded measure _)
      ((Measure.bind_assoc _ _ _).symm.trans (Measure.bind_deterministic _ _ _))).mpr
    ?_
  have marginals : LaneMarginals
      (Exact.Weighting.sectionAt
        (SMC.Forms.Population.laneProgramFirstOrder environment currentType
          (.product nextType reverseType) count
          (SMC.Forms.Population.propagateLaneFirstOrder environment currentType
            (.product nextType reverseType)
            (SMC.Forms.Population.smcp3ProposalFirstOrder environment currentType nextType
              auxiliaryType reverseType forwardMeaning transform transformSafe)
            (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType
              reverseType density)
            (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType
              reverseType density densitySafe))).kernel
        input)
      (reweight
        (incrementKernel
          (smcp3Proposal (Exact.Weighting.sectionAt (forwardMeaning).kernel input)
            (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
            (SMC.Forms.Population.transformAt environment currentType nextType auxiliaryType
              reverseType transform input)
            (SMC.Forms.Population.transformAt_measurable environment currentType nextType
              auxiliaryType reverseType transform input))
          (smcp3ProposalFinite
            (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
            (SMC.Forms.Population.transformAt_measurable environment currentType nextType
              auxiliaryType reverseType transform input))
          (fun pair =>
            SMC.Forms.Population.densityAt environment nextType reverseType density input
              pair.2)
          (smcStep_density_measurable (SMC.Forms.Population.densityAt_measurable environment
            nextType reverseType density input)))
        (incrementKernelFinite _ _)) :=
    SMC.Forms.Population.laneMarginals_congr
      (SMC.Forms.Population.lane_marginals_reading environment currentType
        (.product nextType reverseType) count
        (SMC.Forms.Population.laneProgramFirstOrder environment currentType
          (.product nextType reverseType) count
          (SMC.Forms.Population.propagateLaneFirstOrder environment currentType
            (.product nextType reverseType)
            (SMC.Forms.Population.smcp3ProposalFirstOrder environment currentType nextType
              auxiliaryType reverseType forwardMeaning transform transformSafe)
            (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType
              reverseType density)
            (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType
              reverseType density densitySafe)))
        (SMC.Forms.Population.propagateLaneFirstOrder environment currentType
          (.product nextType reverseType)
          (SMC.Forms.Population.smcp3ProposalFirstOrder environment currentType nextType
            auxiliaryType reverseType forwardMeaning transform transformSafe)
          (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType
            reverseType density)
          (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType
            reverseType density densitySafe))
        input)
      ((SMC.Forms.Population.propagate_lane_apply environment currentType
          (.product nextType reverseType) _
          (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType
            reverseType density)
          (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType
            reverseType density densitySafe)
          input).trans
        (SMC.Forms.Population.reweight_increment_congr
          (SMC.Forms.Population.smcp3ProposalFirstOrder_section environment currentType
            nextType auxiliaryType reverseType forwardMeaning transform transformSafe input)
          (SMC.Forms.Population.smcp3_increment_eval environment currentType nextType
            reverseType density input)))
  have incrementBounded : ∀ value,
      (incrementKernel
          (smcp3Proposal (Exact.Weighting.sectionAt (forwardMeaning).kernel input)
            (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
            (SMC.Forms.Population.transformAt environment currentType nextType auxiliaryType
              reverseType transform input)
            (SMC.Forms.Population.transformAt_measurable environment currentType nextType
              auxiliaryType reverseType transform input))
          (smcp3ProposalFinite
            (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
            (SMC.Forms.Population.transformAt_measurable environment currentType nextType
              auxiliaryType reverseType transform input))
          (fun pair =>
            SMC.Forms.Population.densityAt environment nextType reverseType density input
              pair.2)
          (smcStep_density_measurable (SMC.Forms.Population.densityAt_measurable environment
            nextType reverseType density input))
          value).AE
        fun draw => NNReal.le draw.2 bound := fun value => by
    rw [incrementKernel_apply, smcp3Proposal_apply, Measure.map_comp]
    exact ae_map_weight_le _ (bounded value)
  have incrementMarkov := incrementKernel_markov (smcp3Proposal_markov (fun value => by
        rw [Exact.Weighting.sectionAt_apply]
        exact forwardMeaning.kernel_isProbability (value, input))
      (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
      (SMC.Forms.Population.transformAt_measurable environment currentType nextType
        auxiliaryType reverseType transform input))
    (smcp3ProposalFinite (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
      (SMC.Forms.Population.transformAt_measurable environment currentType nextType
        auxiliaryType reverseType transform input))
    (smcStep_density_measurable (SMC.Forms.Population.densityAt_measurable environment nextType
      reverseType density input))
  have propagated := propagation_l2 probability incrementMarkov incrementBounded
    (SMC.Forms.Population.lane_markov environment currentType (.product nextType reverseType)
      count
      (SMC.Forms.Population.propagateLaneFirstOrder environment currentType
        (.product nextType reverseType)
        (SMC.Forms.Population.smcp3ProposalFirstOrder environment currentType nextType
          auxiliaryType reverseType forwardMeaning transform transformSafe)
        (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType reverseType
          density)
        (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType reverseType
          density densitySafe))
      input)
    marginals
    (lane_pairwise environment currentType (.product nextType reverseType) count
      (SMC.Forms.Population.propagateLaneFirstOrder environment currentType
        (.product nextType reverseType)
        (SMC.Forms.Population.smcp3ProposalFirstOrder environment currentType nextType
          auxiliaryType reverseType forwardMeaning transform transformSafe)
        (SMC.Forms.Population.smcp3IncrementValue environment currentType nextType reverseType
          density)
        (SMC.Forms.Population.smcp3Increment_safe environment currentType nextType reverseType
          density densitySafe))
      input)
    weights l2
  rw [(seq_rn_iff_bind _ _).mp (seq_rn_of_extended_density
    (Exact.Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input) backwardFinite
    (SMC.Forms.Population.transformAt_measurable environment currentType nextType auxiliaryType
      reverseType transform input)
    (SMC.Forms.Population.densityAt_measurable environment nextType reverseType density input)
    answer)] at propagated
  have mapped := lanewise_l2
    (SMC.Forms.Population.mapAt_measurable environment (.product nextType reverseType) nextType
      (SMC.Forms.Population.forgetReverse environment nextType reverseType) input)
    propagated
  have forgotten : (nextTarget.semiproduct backward backwardFinite).map
        (SMC.Forms.Population.mapAt environment (.product nextType reverseType) nextType
          (SMC.Forms.Population.forgetReverse environment nextType reverseType) input)
        (SMC.Forms.Population.mapAt_measurable environment (.product nextType reverseType)
          nextType (SMC.Forms.Population.forgetReverse environment nextType reverseType)
          input) = nextTarget :=
    (Exact.Weighting.map_congr_fun _ Prod.fst _ (Space.first_measurable _ _) rfl
        fun _ => by simp only [SMC.Forms.Population.mapAt_forgetReverse]).trans
      (semiproduct_map_fst nextTarget backwardFinite backwardMarkov)
  exact ⟨(congrArg
        (fun target => EmpiricalL2 (SMC.Forms.Population.churchLanes count) _ target _)
        forgotten).mp
      mapped,
    lanewise_weight_bounded (SMC.Forms.Population.churchLanes count)
      (SMC.Forms.Population.mapAt_measurable environment (.product nextType reverseType)
        nextType (SMC.Forms.Population.forgetReverse environment nextType reverseType) input)
      (propagation_weight_bounded (SMC.Forms.Population.churchLanes count) incrementBounded
        marginals weights)⟩

/-- A rejuvenation by a kernel that leaves the target invariant keeps the L²
law at its target. It adds the square of the weight bound to the constant and
keeps the weight bound. -/
@[trust_claim] theorem rejuvenate_l2 {move : (context, current) ⊢ Prob current}
    (moveMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      currentType move)
    (input : Env base context) {target : Measure currentType.space}
    (invariant : KernelInvariant target (Exact.Weighting.sectionAt (moveMeaning).kernel input))
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (SMC.Forms.Population.churchLanes count) population target constant) :
    EmpiricalL2 (SMC.Forms.Population.churchLanes count)
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.laneProgramFirstOrder environment currentType currentType count
            (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType
              moveMeaning)).kernel
          input))
        target (NNReal.add constant (NNReal.mul weight weight)) ∧
      WeightBounded
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.laneProgramFirstOrder environment currentType currentType count
            (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType
              moveMeaning)).kernel
          input))
        weight := by
  have marginals : LaneMarginals
      (Exact.Weighting.sectionAt
        (SMC.Forms.Population.laneProgramFirstOrder environment currentType currentType count
          (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType
            moveMeaning)).kernel
        input)
      (reweight (unitWeight (Exact.Weighting.sectionAt (moveMeaning).kernel input))
        (unitWeightFinite
          (Exact.Weighting.sectionAtFinite moveMeaning.kernel_isSFinite input))) :=
    SMC.Forms.Population.laneMarginals_congr
      (SMC.Forms.Population.lane_marginals_reading environment currentType currentType count
        (SMC.Forms.Population.laneProgramFirstOrder environment currentType currentType count
          (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType moveMeaning))
        (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType moveMeaning)
        input)
      (SMC.Forms.Population.rejuvenate_lane_apply environment currentType moveMeaning input)
  have unitBounded : ∀ value,
      (unitWeight (Exact.Weighting.sectionAt (moveMeaning).kernel input) value).AE fun draw =>
        NNReal.le draw.2 NNReal.one := fun value => by
    rw [unitWeight_apply]
    exact ae_map_weight_le _ (Measure.ae_of_forall fun _ => NNReal.le_refl NNReal.one)
  have unitMarkov :=
    unitWeight_markov (kernel := Exact.Weighting.sectionAt (moveMeaning).kernel input)
      fun value => by
        rw [Exact.Weighting.sectionAt_apply]
        exact moveMeaning.kernel_isProbability (value, input)
  have propagated := propagation_l2 probability unitMarkov unitBounded
    (SMC.Forms.Population.lane_markov environment currentType currentType count
      (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType moveMeaning)
      input)
    marginals
    (lane_pairwise environment currentType currentType count
      (SMC.Forms.Population.rejuvenateLaneFirstOrder environment currentType moveMeaning)
      input)
    weights l2
  have kept := propagation_weight_bounded (SMC.Forms.Population.churchLanes count) unitBounded
    marginals weights
  rw [barycenterKernel_unitWeight, invariant, NNReal.mul_one, NNReal.one_mul] at propagated
  rw [NNReal.mul_one] at kept
  exact ⟨propagated, kept⟩

/-- Resampling keeps the L² law at its target. Its ancestors are independent, so
it adds the square of the weight bound to the constant, and it keeps the weight
bound. -/
@[trust_claim] theorem resample_l2 (input : Env base context) {target : Measure currentType.space}
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (SMC.Forms.Population.churchLanes count) population target constant) :
    EmpiricalL2 (SMC.Forms.Population.churchLanes count)
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.resampleFirstOrder count environment currentType).kernel
          input))
        target (NNReal.add constant (NNReal.mul weight weight)) ∧
      WeightBounded
        (population.bind (Exact.Weighting.sectionAt
          (SMC.Forms.Population.resampleFirstOrder count environment currentType).kernel
          input))
        weight := by
  obtain ⟨equal, unbiased, _⟩ := SMC.Forms.Population.resample_law count environment currentType input
  have markov : ∀ draws,
      Measure.IsProbability (Exact.Weighting.sectionAt
        (SMC.Forms.Population.resampleFirstOrder count environment currentType).kernel input
        draws) := fun draws =>
          ((SMC.Forms.Population.resampleFirstOrder count environment
              currentType).kernel_isProbability
            (draws, input))
  have ancestorsMarkov : ∀ draws,
      Measure.IsProbability (SMC.Forms.Population.ancestorKernel count environment currentType
        input draws) := fun draws => by
    change Measure.IsProbability ((SMC.Forms.Population.ancestorsFirstOrder count environment currentType).kernel
      (draws, input))
    exact (SMC.Forms.Population.ancestorsFirstOrder count environment
        currentType).kernel_isProbability
      (draws, input)
  rw [equal] at markov
  refine (congrArg
      (fun kernel =>
        EmpiricalL2 (SMC.Forms.Population.churchLanes count) (population.bind kernel) target
            _ ∧ WeightBounded (population.bind kernel) weight)
      equal).mpr
    ?_
  have resampled := resampling_l2 probability markov (empirical_resample unbiased)
    (resampling_error_of_independent (SMC.Forms.Population.churchLanes count) ancestorsMarkov
      (ancestors_independent count currentType input))
    weights l2
  rw [NNReal.one_mul] at resampled
  exact ⟨resampled, resampling_weight_bounded (SMC.Forms.Population.churchLanes count) weights⟩

end Steps

/-! ### Bounds on a family of moves -/

section Bounds

open Probability.QuasiBorel (Hom)

variable {environment : FirstOrderContext context} {current middle next : Ty}
  {currentType : FirstOrder current} {middleType : FirstOrder middle} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}

/-- Extract a first-order reading of a population move program from a law-level
`MoveAnswer`. -/
@[trust_claim] theorem moveReading {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {count : Nat} [NeZero count]
    (move : SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count first second) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (SMC.Forms.Population.populationType count currentType)
        environment)
      (SMC.Forms.Population.populationType count nextType) move.exhibit :=
  ⟨by obtain ⟨_, _, _, _, stepSafe, _⟩ := move.holds; exact stepSafe⟩

/-- Resampling move as a law-level `MoveAnswer`. -/
@[macro_inline, trust_claim] def resampleMove {grade : Grade}
    {target : Code context grade current} {count : Nat} [NeZero count]
    (targetMeaning : FirstOrderInterpretation environment currentType target) :
    SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count target target :=
  Templates.resample (encoding := ⟨encode, measurable⟩) (count := count) targetMeaning.safe

/-- Propagation move with `propagateProgram` exhibit as a law-level `MoveAnswer`. -/
@[macro_inline, trust_claim] def propagateMove {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {count : Nat} [NeZero count]
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (proposal : (context, current) ⊢ Prob next)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) nextType proposal,
      ∀ parameter,
        SeqRN (firstMeaning.kernel (encode parameter)) (secondMeaning.kernel (encode parameter))
          (Exact.Weighting.sectionAt reading.kernel (encode parameter))
          (SMC.Forms.Population.incrementAt environment currentType nextType increment
            (encode parameter))) :
    SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count first second :=
  Templates.propagateProgramMove (encoding := ⟨encode, measurable⟩) (count := count)
    firstMeaning secondMeaning proposal increment law

/-- Rejuvenation move with `rejuvenateProgram` exhibit as a law-level `MoveAnswer`. -/
@[macro_inline, trust_claim] def rejuvenateMove {grade : Grade}
    {target : Code context grade current} {count : Nat} [NeZero count]
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (move : (context, current) ⊢ Prob current)
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) currentType move,
      ∀ parameter,
        KernelInvariant (targetMeaning.kernel (encode parameter))
          (Exact.Weighting.sectionAt reading.kernel (encode parameter))) :
    SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count target target :=
  let step := SMC.Population.Rejuvenate.kernelStepAt (count := count)
    (encode := Exact.Encoded.lawEncoding measurable) law.choose.safe
  SMC.Population.Target.ofStepAt step ⟨targetMeaning.safe, rfl⟩ ⟨targetMeaning.safe, rfl⟩
    fun x => by
      obtain ⟨stepSafe, stepReads⟩ :=
        (Core.Law.sem_churchLaw_iff move step.target).mp step.denotation
      rw [stepReads]
      apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin currentType
      have rhs :
          Ch.Meaning.FirstOrder.Values.lawMeasure .sfin currentType
              (Ch.Meaning.Space.Monad.Laws.embed grade (Ch.Meaning.Space.Types.space current)
                (Ch.Meaning.Safe.Meaning.meaning target targetMeaning.safe
                  (Exact.Encoded.lawEncoding measurable x))) =
            targetMeaning.kernel (encode x) := by
        rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
        exact (FirstOrderInterpretation.kernel_apply targetMeaning (encode x)).symm
      rw [Hom.comp_apply, rhs, ← law.choose_spec x]
      refine (Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading currentType currentType
          (Ch.Meaning.Space.Monad.Laws.embed grade (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning target targetMeaning.safe
              (Exact.Encoded.lawEncoding measurable x)))
          (MCMC.Invariant.Law.sectionLaw
            (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob _)
              (Ch.Meaning.Safe.Meaning.meaning move stepSafe))
            (Exact.Encoded.lawEncoding measurable x))
          (Exact.Weighting.sectionAt law.choose.kernel (encode x))
          fun value => ?_).trans ?_
      · rw [Exact.Weighting.sectionAt_apply, FirstOrderInterpretation.kernel_apply]
        symm
        change Ch.Meaning.FirstOrder.Values.lawMeasure .sfin currentType
            (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space current)
              (Ch.Meaning.Safe.Meaning.meaning move stepSafe
                (Ch.Meaning.Space.Comparison.ofAtomic currentType value,
                  Exact.Encoded.lawEncoding measurable x))) = _
        rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
        rfl
      · rw [rhs]

/-- Lanewise return move with `lanewiseProgram` exhibit as a law-level `MoveAnswer`. -/
@[macro_inline, trust_claim] def returnsMove {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {count : Nat} [NeZero count]
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (ret : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (presents : ∀ parameter,
      (firstMeaning.kernel (encode parameter)).map
          (SMC.Forms.Population.mapAt environment currentType nextType ret (encode parameter))
          (SMC.Forms.Population.mapAt_measurable environment currentType nextType ret
            (encode parameter)) = secondMeaning.kernel (encode parameter)) :
    SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count first second :=
  let retSafe := Meaning.Safe.of_pure ret.evidence.pure (region := Set.univ)
  let step := SMC.Population.Map.stepAt (encode := Exact.Encoded.lawEncoding measurable)
    count retSafe
  SMC.Population.Target.ofStepAt step ⟨firstMeaning.safe, rfl⟩ ⟨secondMeaning.safe, rfl⟩
    fun x => by
      obtain ⟨stepSafe, stepReads⟩ :=
        (Core.Law.sem_churchLaw_iff (Phrase.ret ret.value) step.target).mp step.denotation
      rw [stepReads]
      apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin nextType
      have lhsFirst :
          Ch.Meaning.FirstOrder.Values.lawMeasure .sfin currentType
              (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
                (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
                  (Exact.Encoded.lawEncoding measurable x))) =
            firstMeaning.kernel (encode x) := by
        rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
        exact (FirstOrderInterpretation.kernel_apply firstMeaning (encode x)).symm
      have rhsSecond :
          Ch.Meaning.FirstOrder.Values.lawMeasure .sfin nextType
              (Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
                (Ch.Meaning.Safe.Meaning.meaning second secondMeaning.safe
                  (Exact.Encoded.lawEncoding measurable x))) =
            secondMeaning.kernel (encode x) := by
        rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
        exact (FirstOrderInterpretation.kernel_apply secondMeaning (encode x)).symm
      rw [Hom.comp_apply, Hom.comp_apply, rhsSecond, ← presents x, ← Measure.bind_deterministic]
      refine (Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading currentType nextType
          (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
              (Exact.Encoded.lawEncoding measurable x)))
          (MCMC.Invariant.Law.sectionLaw
            (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob _)
              (Ch.Meaning.Safe.Meaning.meaning (Phrase.ret ret.value) stepSafe))
            (Exact.Encoded.lawEncoding measurable x))
          (Kernel.deterministic
            (SMC.Forms.Population.mapAt environment currentType nextType ret (encode x))
            (SMC.Forms.Population.mapAt_measurable environment currentType nextType ret
              (encode x)))
          fun value => ?_).trans ?_
      · symm
        change Ch.Meaning.FirstOrder.Values.lawMeasure .sfin nextType
            (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space next)
              (Ch.Meaning.Safe.Meaning.meaning (Phrase.ret ret.value) stepSafe
                (Ch.Meaning.Space.Comparison.ofAtomic currentType value,
                  Exact.Encoded.lawEncoding measurable x))) = _
        rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
        let retInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
            nextType (Phrase.ret ret.value) := ⟨stepSafe⟩
        have kEq := FirstOrderInterpretation.kernel_apply retInterp (value, encode x)
        have evalEq := FirstOrderInterpretation.kernel_ret_eval ret.evidence.pure retInterp
          (value, encode x)
        exact kEq.symm.trans evalEq
      · rw [lhsFirst]

/-- SMCP3 move with `smcp3Program` exhibit as a law-level `MoveAnswer`. -/
@[macro_inline, trust_claim] def smcp3Move {auxiliary reverse : Ty}
    {auxiliaryType : FirstOrder auxiliary} {reverseType : FirstOrder reverse}
    {left right : Grade} {first : Code context left current} {second : Code context right next}
    {count : Nat} [NeZero count]
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (backward : Kernel (FirstOrderContext.cons nextType environment).space reverseType.space)
    (backwardFinite : Kernel.IsSFinite backward) (forward : (context, current) ⊢ Prob auxiliary)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (density : Exact.Plan.ChurchValue
      (FirstOrderContext.cons (.product nextType reverseType) environment) (.real .nonneg))
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) auxiliaryType forward,
      (∀ parameter value, Measure.IsProbability (backward (value, encode parameter))) ∧
        ∀ parameter,
          (secondMeaning.kernel (encode parameter)).semiproduct
              (Exact.Weighting.sectionAt backward (encode parameter))
              (Exact.Weighting.sectionAtFinite backwardFinite (encode parameter)) =
            (((firstMeaning.kernel (encode parameter)).semiproduct
                  (Exact.Weighting.sectionAt reading.kernel (encode parameter))
                  (Exact.Weighting.sectionAtFinite reading.kernel_isSFinite
                    (encode parameter))).map
                (SMC.Forms.Population.transformAt environment currentType nextType
                  auxiliaryType reverseType transform (encode parameter))
                (SMC.Forms.Population.transformAt_measurable environment currentType nextType
                  auxiliaryType reverseType transform (encode parameter))).withDensity
              (fun pair =>
                ENNReal.finite (SMC.Forms.Population.densityAt environment nextType reverseType
                  density (encode parameter) pair))) :
    SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
      count count first second where
  exhibit := SMC.Forms.Population.smcp3Program count forward transform.value density.value
  holds := by
    obtain ⟨reading, markov, equation⟩ := law
    have transformSafe := Meaning.Safe.of_pure transform.evidence.pure (region := Set.univ)
    have densitySafe := Meaning.Safe.of_pure density.evidence.pure (region := Set.univ)
    let proposal := SMC.Forms.Population.smcp3ProposalProgram forward transform.value
    let proposalMeaning := SMC.Forms.Population.smcp3ProposalFirstOrder environment
      currentType nextType auxiliaryType reverseType reading transform transformSafe
    let increment := SMC.Forms.Population.smcp3IncrementValue environment currentType nextType
      reverseType density
    have incSafe := SMC.Forms.Population.smcp3Increment_safe environment currentType nextType
      reverseType density densitySafe
    let laneSafe := Templates.propagateLane_safe proposalMeaning.safe incSafe
    let samplerSafe := Templates.propagateSampler_safe proposalMeaning.safe incSafe
    let samplerMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment)
        (.product (.product nextType reverseType) (.real .nonneg))
        (Templates.propagateSampler proposal increment.value) := ⟨samplerSafe⟩
    let firstStepSafe := SMC.Population.Bind.laneProgram_safe count laneSafe
    let fstSafe : Meaning.Safe
        (Phrase.projectFirst (.var .head) :
          Val (.product next reverse :: context) next) Set.univ :=
      Meaning.Safe.projectFirst (Meaning.Safe.var .head)
    let secondStepSafe := SMC.Population.Map.lanewise_safe count fstSafe
    refine ⟨(Hom.comp (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current))
        (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe),
      Hom.comp (Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next))
        (Ch.Meaning.Safe.Meaning.meaning second secondMeaning.safe)),
      _, ⟨⟨firstMeaning.safe, rfl⟩, ⟨secondMeaning.safe, rfl⟩⟩,
      fun x population proper => ?_,
      ⟨MCMC.Invariant.Then.thenProgram_safe firstStepSafe secondStepSafe, rfl⟩⟩
    let forwardStep := Probability.QuasiBorel.SFinite.stepBarycenter
      (Weighted.ComposeQBS.weightedSteps samplerSafe
        (Exact.Encoded.lawEncoding measurable x))
    let forgetStep := Hom.comp (Probability.QuasiBorel.SFinite.unit _)
      (SMC.Population.Map.valueAt fstSafe (Exact.Encoded.lawEncoding measurable x))
    have pasted := Ch.Meaning.Square.Carries.Commutes.under population
      (SMC.Population.Move.thenProgram_square firstStepSafe secondStepSafe
        forwardStep forgetStep (Exact.Encoded.lawEncoding measurable x)
        (fun draws => SMC.Population.Bind.lane_square count laneSafe samplerSafe
          (Exact.Encoded.lawEncoding measurable x)
          (Templates.propagateLane_law proposalMeaning.safe incSafe
            (Exact.Encoded.lawEncoding measurable x))
          draws)
        (fun draws => SMC.Population.Map.lanewise_square count fstSafe
          (Exact.Encoded.lawEncoding measurable x) draws))
    rw [proper] at pasted
    refine pasted.symm.trans ?_
    apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin nextType
    have rhsSecond :
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin nextType
            (Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
              (Ch.Meaning.Safe.Meaning.meaning second secondMeaning.safe
                (Exact.Encoded.lawEncoding measurable x))) =
          secondMeaning.kernel (encode x) := by
      rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      exact (FirstOrderInterpretation.kernel_apply secondMeaning (encode x)).symm
    dsimp only
    rw [Hom.comp_apply, Hom.comp_apply, rhsSecond, ← Probability.QuasiBorel.SFinite.bind_assoc]
    have innerLaw :
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin (.product nextType reverseType)
            (Probability.QuasiBorel.SFinite.bind
              (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
                (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
                  (Exact.Encoded.lawEncoding measurable x)))
              forwardStep) =
          (secondMeaning.kernel (encode x)).semiproduct
            (Exact.Weighting.sectionAt backward (encode x))
            (Exact.Weighting.sectionAtFinite backwardFinite (encode x)) := by
      have innerBind :
          Ch.Meaning.FirstOrder.Values.lawMeasure .sfin (.product nextType reverseType)
              (Probability.QuasiBorel.SFinite.bind
                (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
                  (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
                    (Exact.Encoded.lawEncoding measurable x)))
                forwardStep) =
            (firstMeaning.kernel (encode x)).bind
              (barycenterKernel (Exact.Weighting.sectionAt samplerMeaning.kernel (encode x))) := by
        refine (Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading currentType
            (.product nextType reverseType)
            (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
              (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
                (Exact.Encoded.lawEncoding measurable x)))
            forwardStep
            (barycenterKernel (Exact.Weighting.sectionAt samplerMeaning.kernel (encode x)))
            fun value => ?_).trans ?_
        · refine (Measure.eq_iff_lintegral _ _).mpr fun integrand integrandM => ?_
          erw [barycenterKernel_apply, lintegral_barycenter _ integrandM,
            Exact.Weighting.sectionAt_apply, FirstOrderInterpretation.kernel_apply,
            Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob,
            lintegral_map _ _ _ (weighted_integrand_measurable integrandM),
            Ch.Meaning.FirstOrder.Values.lawMeasure_eq .sfin,
            lintegral_map _ _ _ integrandM]
          let lifted := Probability.QuasiBorel.SFinite.measurableTest
            (integrandM.comp (Ch.Meaning.FirstOrder.Values.toAtomic_measurable
              (.product nextType reverseType)))
          change _ = lintegral
              (Probability.QuasiBorel.SFinite.bind
                (Probability.QuasiBorel.SFinite.ofProbability
                  (Ch.Meaning.Safe.Meaning.meaning _ samplerSafe
                    (Ch.Meaning.Space.Comparison.ofAtomic currentType value,
                      Exact.Encoded.lawEncoding measurable x)))
                (Probability.QuasiBorel.SFinite.weightedLane _)).val lifted
          rw [Probability.QuasiBorel.SFinite.bind_val,
            Measure.lintegral_bind _ _ (Probability.QuasiBorel.SFinite.weight_measurable lifted)]
          exact lintegral_congr _ fun draw =>
            (Probability.QuasiBorel.SFinite.lintegral_weightedLane lifted draw).symm
        · rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
          exact congrArg (fun m => Measure.bind m _)
            (FirstOrderInterpretation.kernel_apply firstMeaning (encode x)).symm
      rw [innerBind,
        Templates.propagateSampler_section (environment := environment) currentType
          (.product nextType reverseType) proposalMeaning increment (encode x)]
      have sameInc :
          incrementKernel (Exact.Weighting.sectionAt proposalMeaning.kernel (encode x))
              (Exact.Weighting.sectionAtFinite proposalMeaning.kernel_isSFinite (encode x))
              (SMC.Forms.Population.incrementAt environment currentType
                (.product nextType reverseType) increment (encode x))
              (SMC.Forms.Population.incrementAt_measurable environment currentType
                (.product nextType reverseType) increment (encode x)) =
            incrementKernel
              (smcp3Proposal (Exact.Weighting.sectionAt reading.kernel (encode x))
                (Exact.Weighting.sectionAtFinite reading.kernel_isSFinite (encode x))
                (SMC.Forms.Population.transformAt environment currentType nextType
                  auxiliaryType reverseType transform (encode x))
                (SMC.Forms.Population.transformAt_measurable environment currentType nextType
                  auxiliaryType reverseType transform (encode x)))
              (smcp3ProposalFinite
                (Exact.Weighting.sectionAtFinite reading.kernel_isSFinite (encode x))
                (SMC.Forms.Population.transformAt_measurable environment currentType nextType
                  auxiliaryType reverseType transform (encode x)))
              (fun pair =>
                SMC.Forms.Population.densityAt environment nextType reverseType density
                  (encode x) pair.2)
              (smcStep_density_measurable (SMC.Forms.Population.densityAt_measurable
                environment nextType reverseType density (encode x))) := by
        have pEq := SMC.Forms.Population.smcp3ProposalFirstOrder_section environment
          currentType nextType auxiliaryType reverseType reading transform transformSafe (encode x)
        have iEq := SMC.Forms.Population.smcp3_increment_eval environment currentType nextType
          reverseType density (encode x)
        apply Kernel.ext
        intro v
        rw [incrementKernel_apply, incrementKernel_apply, pEq]
        exact Exact.Weighting.map_congr_fun _ _ _ _ rfl fun p =>
          congrArg (Prod.mk p) (congrFun iEq (v, p))
      rw [sameInc]
      exact (seq_rn_iff_bind _ _).mp (seq_rn_of_extended_density
        (Exact.Weighting.sectionAtFinite reading.kernel_isSFinite (encode x))
        (Exact.Weighting.sectionAtFinite backwardFinite (encode x))
        (SMC.Forms.Population.transformAt_measurable environment currentType nextType
          auxiliaryType reverseType transform (encode x))
        (SMC.Forms.Population.densityAt_measurable environment nextType reverseType density
          (encode x))
        (equation x))
    refine (Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading (.product nextType reverseType) nextType
        _ forgetStep
        (Kernel.deterministic Prod.fst (Space.first_measurable nextType.space reverseType.space))
        fun pair => ?_).trans ?_
    · symm
      change Ch.Meaning.FirstOrder.Values.lawMeasure .sfin nextType
          (Probability.QuasiBorel.SFinite.pure (Ch.Meaning.Space.Types.space next)
            (SMC.Population.Map.valueAt fstSafe (Exact.Encoded.lawEncoding measurable x)
              (Ch.Meaning.Space.Comparison.ofAtomic (.product nextType reverseType) pair))) = _
      have fstVal :
          Ch.Meaning.Space.Comparison.toAtomic nextType
              (SMC.Population.Map.valueAt fstSafe (Exact.Encoded.lawEncoding measurable x)
                (Ch.Meaning.Space.Comparison.ofAtomic (.product nextType reverseType) pair)) =
            pair.1 := by
        change Ch.Meaning.Space.Comparison.toAtomic nextType
            (Ch.Meaning.Safe.Meaning.meaning (Phrase.projectFirst (.var .head)) fstSafe
              (Ch.Meaning.Space.Comparison.ofAtomic (.product nextType reverseType) pair,
                Exact.Encoded.lawEncoding measurable x)) = _
        erw [Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var .head),
          Ch.Meaning.Safe.Values.var_apply]
        exact Ch.Meaning.Space.Comparison.toAtomic_ofAtomic nextType pair.1
      erw [Ch.Meaning.FirstOrder.Values.lawMeasure_eq .sfin,
        Probability.QuasiBorel.SFinite.pure_val, Measure.map_dirac, fstVal]
      rfl
    · rw [innerLaw, Measure.bind_deterministic]
      exact semiproduct_map_fst _ _ (markov x)

@[trust_claim] structure StepBounds {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (measurable : MeasurableMap source environment.space encode)
    (moves : (count : Nat) → [NeZero count] →
      SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
        count count first second) : Type where
  advance : α → NNReal × NNReal → NNReal × NNReal
  keeps : ∀ (count : Nat) [NeZero count] (parameter : α)
      {population : Measure (populationSpace (Shape.Index [count]) currentType.space)}
      {incoming : NNReal × NNReal},
    Measure.IsProbability population → WeightBounded population incoming.2 →
    EmpiricalL2 (SMC.Forms.Population.churchLanes count) population
      (firstMeaning.kernel (encode parameter)) incoming.1 →
    EmpiricalL2 (SMC.Forms.Population.churchLanes count)
        (population.bind (Exact.Weighting.sectionAt
          (moveReading (environment := environment) (currentType := currentType)
            (nextType := nextType) (moves count)).kernel
          (encode parameter)))
        (secondMeaning.kernel (encode parameter)) (advance parameter incoming).1 ∧
      WeightBounded (population.bind (Exact.Weighting.sectionAt
          (moveReading (environment := environment) (currentType := currentType)
            (nextType := nextType) (moves count)).kernel
          (encode parameter)))
        (advance parameter incoming).2

namespace StepBounds

@[trust_claim] noncomputable def andThen {left betweenGrade right : Grade}
    {first : Code context left current} {between : Code context betweenGrade middle}
    {last : Code context right next}
    {firstMeaning : FirstOrderInterpretation environment currentType first}
    {betweenMeaning : FirstOrderInterpretation environment middleType between}
    {lastMeaning : FirstOrderInterpretation environment nextType last}
    {moves : (count : Nat) → [NeZero count] →
      SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
        count count first between}
    {rests : (count : Nat) → [NeZero count] →
      SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
        count count between last}
    (move : StepBounds firstMeaning betweenMeaning measurable moves)
    (rest : StepBounds betweenMeaning lastMeaning measurable rests) :
    StepBounds firstMeaning lastMeaning measurable fun count _ =>
      SMC.Population.Target.andThen (moves count) (rests count) where
  advance parameter incoming := rest.advance parameter (move.advance parameter incoming)
  keeps count _ parameter population incoming probability weights l2 := by
    have step := move.keeps count parameter probability weights l2
    have markov : ∀ draws,
        Measure.IsProbability (Exact.Weighting.sectionAt
          (moveReading (environment := environment) (currentType := currentType)
            (nextType := middleType) (moves count)).kernel
          (encode parameter) draws) := fun draws =>
            (moveReading (environment := environment) (currentType := currentType)
              (nextType := middleType) (moves count)).kernel_isProbability
              (draws, encode parameter)
    have continued := rest.keeps count parameter (probability.bind _ markov) step.2 step.1
    have bound : population.bind (Exact.Weighting.sectionAt
          (moveReading (environment := environment) (currentType := currentType)
            (nextType := nextType)
            (SMC.Population.Target.andThen (moves count) (rests count))).kernel
          (encode parameter)) =
        (population.bind
            (Exact.Weighting.sectionAt
              (moveReading (environment := environment) (currentType := currentType)
                (nextType := middleType) (moves count)).kernel
              (encode parameter))).bind
          (Exact.Weighting.sectionAt
            (moveReading (environment := environment) (currentType := middleType)
              (nextType := nextType) (rests count)).kernel
            (encode parameter)) :=
      (congrArg (Measure.bind population)
          (SMC.Forms.Population.then_kernel environment
            (SMC.Forms.Population.populationType count currentType)
            (middleType := SMC.Forms.Population.populationType count middleType)
            (finalType := SMC.Forms.Population.populationType count nextType)
            (moveReading (environment := environment) (currentType := currentType)
              (nextType := nextType)
              (SMC.Population.Target.andThen (moves count) (rests count)))
            (moveReading (environment := environment) (currentType := currentType)
              (nextType := middleType) (moves count))
            (moveReading (environment := environment) (currentType := middleType)
              (nextType := nextType) (rests count)) (encode parameter))).trans
        (Measure.bind_assoc _ _ _).symm
    exact ⟨(congrArg
          (fun measure => EmpiricalL2 (SMC.Forms.Population.churchLanes count) measure _ _)
          bound).mpr
        continued.1,
      (congrArg (fun measure => WeightBounded measure _) bound).mpr continued.2⟩

@[trust_claim] noncomputable def propagate {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (proposal : (context, current) ⊢ Prob next)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) nextType proposal,
      ∀ parameter,
        SeqRN (firstMeaning.kernel (encode parameter)) (secondMeaning.kernel (encode parameter))
          (Exact.Weighting.sectionAt reading.kernel (encode parameter))
          (SMC.Forms.Population.incrementAt environment currentType nextType increment
            (encode parameter)))
    (bound : α → NNReal)
    (bounded :
      ∀ (reading : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
        nextType proposal)
        parameter value,
        (Exact.Weighting.sectionAt reading.kernel (encode parameter) value).AE fun proposed =>
          NNReal.le
            (SMC.Forms.Population.incrementAt environment currentType nextType increment
              (encode parameter) (value, proposed))
            (bound parameter)) :
    StepBounds firstMeaning secondMeaning measurable fun _count _ =>
      propagateMove (measurable := measurable) firstMeaning secondMeaning proposal increment
        law where
  advance parameter incoming :=
    (NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
        (NNReal.add incoming.1 (NNReal.mul incoming.2 incoming.2)),
      NNReal.mul incoming.2 (bound parameter))
  keeps count _ parameter population incoming probability weights l2 := by
    obtain ⟨reading, equation⟩ := law
    exact propagate_l2 environment currentType nextType count reading increment
      (Meaning.Safe.of_pure increment.evidence.pure (region := Set.univ)) (encode parameter)
      (equation parameter) (bounded reading parameter) probability weights l2

@[trust_claim] noncomputable def smcp3 {auxiliary reverse : Ty}
    {auxiliaryType : FirstOrder auxiliary} {reverseType : FirstOrder reverse}
    {left right : Grade} {first : Code context left current} {second : Code context right next}
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (backward : Kernel (FirstOrderContext.cons nextType environment).space reverseType.space)
    (backwardFinite : Kernel.IsSFinite backward) (forward : (context, current) ⊢ Prob auxiliary)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (density : Exact.Plan.ChurchValue
      (FirstOrderContext.cons (.product nextType reverseType) environment) (.real .nonneg))
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) auxiliaryType forward,
      (∀ parameter value, Measure.IsProbability (backward (value, encode parameter))) ∧
        ∀ parameter,
          (secondMeaning.kernel (encode parameter)).semiproduct
              (Exact.Weighting.sectionAt backward (encode parameter))
              (Exact.Weighting.sectionAtFinite backwardFinite (encode parameter)) =
            (((firstMeaning.kernel (encode parameter)).semiproduct
                  (Exact.Weighting.sectionAt reading.kernel (encode parameter))
                  (Exact.Weighting.sectionAtFinite reading.kernel_isSFinite
                    (encode parameter))).map
                (SMC.Forms.Population.transformAt environment currentType nextType
                  auxiliaryType reverseType transform (encode parameter))
                (SMC.Forms.Population.transformAt_measurable environment currentType nextType
                  auxiliaryType reverseType transform (encode parameter))).withDensity
              (fun pair =>
                ENNReal.finite (SMC.Forms.Population.densityAt environment nextType reverseType
                  density (encode parameter) pair)))
    (bound : α → NNReal)
    (bounded :
      ∀ (reading : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
        auxiliaryType forward)
        parameter value,
        (Exact.Weighting.sectionAt reading.kernel (encode parameter) value).AE
          fun auxiliaryValue =>
            NNReal.le
              (SMC.Forms.Population.densityAt environment nextType reverseType density
                (encode parameter)
                (SMC.Forms.Population.transformAt environment currentType nextType
                  auxiliaryType reverseType transform (encode parameter) (value, auxiliaryValue)))
              (bound parameter)) :
    StepBounds firstMeaning secondMeaning measurable fun _count _ =>
      smcp3Move (measurable := measurable) firstMeaning secondMeaning backward backwardFinite
        forward transform density law where
  advance parameter incoming :=
    (NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
        (NNReal.add incoming.1 (NNReal.mul incoming.2 incoming.2)),
      NNReal.mul incoming.2 (bound parameter))
  keeps count _ parameter population incoming probability weights l2 := by
    obtain ⟨reading, markov, equation⟩ := law
    exact smcp3_l2 environment currentType nextType count auxiliaryType reverseType reading
      transform (Meaning.Safe.of_pure transform.evidence.pure (region := Set.univ)) density
      (Meaning.Safe.of_pure density.evidence.pure (region := Set.univ)) (encode parameter)
      (markov parameter) (Exact.Weighting.sectionAtFinite backwardFinite (encode parameter))
      (equation parameter) (bounded reading parameter) probability weights l2

@[trust_claim] noncomputable def resample {grade : Grade}
    {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target) :
    StepBounds targetMeaning targetMeaning measurable fun _count _ =>
      resampleMove (measurable := measurable) targetMeaning where
  advance _ incoming := (NNReal.add incoming.1 (NNReal.mul incoming.2 incoming.2), incoming.2)
  keeps count _ parameter _population _incoming probability weights l2 := resample_l2 environment
    currentType count (encode parameter) probability weights l2

@[trust_claim] noncomputable def rejuvenate {grade : Grade}
    {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (move : (context, current) ⊢ Prob current)
    (law : ∃ reading : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) currentType move,
      ∀ parameter,
        KernelInvariant (targetMeaning.kernel (encode parameter))
          (Exact.Weighting.sectionAt reading.kernel (encode parameter))) :
    StepBounds targetMeaning targetMeaning measurable fun _count _ =>
      rejuvenateMove (measurable := measurable) targetMeaning move law where
  advance _ incoming := (NNReal.add incoming.1 (NNReal.mul incoming.2 incoming.2), incoming.2)
  keeps count _ parameter population incoming probability weights l2 := by
    obtain ⟨reading, invariant⟩ := law
    exact rejuvenate_l2 environment currentType count reading (encode parameter)
      (invariant parameter) probability weights l2

@[trust_claim] noncomputable def returns {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (firstMeaning : FirstOrderInterpretation environment currentType first)
    (secondMeaning : FirstOrderInterpretation environment nextType second)
    (ret : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (presents : ∀ parameter,
      (firstMeaning.kernel (encode parameter)).map
          (SMC.Forms.Population.mapAt environment currentType nextType ret (encode parameter))
          (SMC.Forms.Population.mapAt_measurable environment currentType nextType ret
            (encode parameter)) = secondMeaning.kernel (encode parameter)) :
    StepBounds firstMeaning secondMeaning measurable fun _count _ =>
      returnsMove (measurable := measurable) firstMeaning secondMeaning ret presents where
  advance _ incoming := incoming
  keeps count _ parameter population incoming probability weights l2 := by
    have bound : population.bind (Exact.Weighting.sectionAt
          (moveReading (environment := environment) (currentType := currentType)
            (nextType := nextType)
            (returnsMove (measurable := measurable) (count := count) firstMeaning secondMeaning
              ret presents)).kernel
          (encode parameter)) =
        population.map
          (lanewise (SMC.Forms.Population.mapAt environment currentType nextType ret
            (encode parameter)))
          (lanewise_measurable (SMC.Forms.Population.mapAt_measurable environment currentType
            nextType ret (encode parameter))) :=
      (congrArg (Measure.bind population)
          (SMC.Forms.Population.lanewise_apply environment currentType nextType count ret
            (moveReading (environment := environment) (currentType := currentType)
              (nextType := nextType)
              (returnsMove (measurable := measurable) (count := count) firstMeaning
                secondMeaning ret presents))
            (encode parameter))).trans
        (Measure.bind_deterministic _ _ _)
    have image := lanewise_l2
      (SMC.Forms.Population.mapAt_measurable environment currentType nextType ret
        (encode parameter))
      l2
    rw [presents parameter] at image
    exact ⟨(congrArg
          (fun measure => EmpiricalL2 (SMC.Forms.Population.churchLanes count) measure _ _)
          bound).mpr
        image,
      (congrArg (fun measure => WeightBounded measure _) bound).mpr (lanewise_weight_bounded
        (SMC.Forms.Population.churchLanes count)
        (SMC.Forms.Population.mapAt_measurable environment currentType nextType ret
          (encode parameter))
        weights)⟩

end StepBounds

end Bounds

/-! ### The self-normalized population estimate -/

/-- The self-normalized estimate over a population, `(Σ_j f(x_j) w_j) / (Σ_j w_j)`,
as Church code. It is the importance estimate read at the population's lanes. -/
@[trust_claim] abbrev populationRatio (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, SMC.Forms.Population.populationTy count ty) ⊢ ℝ :=
  Exact.Forms.MonteCarlo.importanceSelfNormalized count integrand

/-- The Church ratio is the ratio of probability's unnormalized estimates of the
integrand and of one, at every population. At total weight zero both sides
divide by zero. -/
@[trust_claim] theorem populationRatio_eval (count : Nat) [NeZero count]
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (weightedPure : Pure (Exact.Forms.MonteCarlo.weightedIntegrand integrand))
    (weightPure : Pure (Exact.Forms.MonteCarlo.drawnWeight (context := context) (ty := ty)))
    (pure : Pure (populationRatio count integrand))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    ((populationRatio count integrand).eval base pure (draws, input)).val =
      Dedekind.div
        (unnormalizedEstimate (SMC.Forms.Population.churchLanes count)
          (fun value => (integrand.eval base integrandPure (value, input)).val) draws)
        (unnormalizedEstimate (SMC.Forms.Population.churchLanes count) (fun _ => Dedekind.one)
          draws) := by
  have total :
      ((Exact.Forms.MonteCarlo.monteCarloEstimate count
              Exact.Forms.MonteCarlo.drawnWeight).eval
            base
            (Exact.Forms.MonteCarlo.monteCarloEstimate_pure count environment
              (.product result (.real .nonneg)) weightPure)
            (draws, input)).val =
          unnormalizedEstimate (SMC.Forms.Population.churchLanes count) (fun _ => Dedekind.one)
            draws := by
    refine (Exact.Forms.MonteCarlo.monteCarloEstimate_eval count weightPure _ draws input).trans
      ?_
    refine (congrArg (base.mul (base.rat (Shape.reciprocalCount [count])))
        (reduceAt_sum_eq_listSum (domain := .all) rfl (fun index =>
          Exact.Forms.MonteCarlo.drawnWeight.eval base weightPure (draws index, input)))).trans
      ?_
    unfold unnormalizedEstimate Lanes.realAverage
    rw [← SMC.Forms.Population.reciprocalCount_share count]
    change Dedekind.mul (base.rat (Shape.reciprocalCount [count])) _ =
      Dedekind.mul (base.rat (Shape.reciprocalCount [count])) _
    apply congrArg (Dedekind.mul (base.rat (Shape.reciprocalCount [count])))
    apply congrArg Dedekind.additiveLaws.listSum
    apply List.map_congr_left
    intro index _
    exact (Exact.Forms.MonteCarlo.drawnWeight_eval weightPure (draws index) input).trans
      (Dedekind.one_mul _).symm
  exact (Exact.Forms.MonteCarlo.selfNormalizedEstimate_eval count environment
      (.product result (.real .nonneg)) weightedPure weightPure draws input).trans
    ((congrArg (fun numerator => Dedekind.div numerator _)
        (SMC.Forms.Population.populationEstimate_eval count integrandPure weightedPure _ draws
          input)).trans
      (congrArg (Dedekind.div _) total))

/-! ### The consistent answer -/

@[trust_claim] structure InitialSampler {source : Space α} {environment : FirstOrderContext context}
    (encode : α → Env base context)
    {first : Ty} {firstType : FirstOrder first}
    (target : Kernel source firstType.space) : Type where
  program : context ⊢ Prob (first × ℝ≥0)
  bound : α → NNReal
  law : ∃ interpretation : FirstOrderInterpretation environment (.product firstType (.real .nonneg)) program,
    ∀ parameter, ProperlyWeighted (target parameter)
        ((interpretation.kernel) (encode parameter)) ∧
      ((interpretation.kernel) (encode parameter)).AE
        fun draw => NNReal.le draw.2 (bound parameter)

section Consistent

variable (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)

/-- At every parameter, the population ratio of the family of moves run from
`N` draws of the sampler converges in probability to the normalized model's
expectation. Every size has the L² law for the scored law with one constant
(`StepBounds.keeps`), and `population_consistent` divides the two estimates. -/
@[trust_claim] theorem smc_consistent (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) {first : Ty}
    {firstType : FirstOrder first} {firstGrade : Grade}
    {initialProgram : Code context firstGrade first}
    (initialMeaning : FirstOrderInterpretation environment firstType initialProgram)
    (model : FirstOrderInterpretation environment result (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : FirstOrderInterpretation environment result scored)
    (mass : Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (initial : InitialSampler (environment := environment) encode
      (initialMeaning.kernel.precomp encode measurable))
    (sampler : FirstOrderInterpretation environment (.product firstType (.real .nonneg))
      initial.program)
    (law : ∀ parameter,
      ProperlyWeighted (initialMeaning.kernel (encode parameter)) ((sampler.kernel) (encode parameter)) ∧
        ((sampler.kernel) (encode parameter)).AE fun draw =>
          NNReal.le draw.2 (initial.bound parameter))
    (moves : (count : Nat) → [NeZero count] →
      SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
        count count initialProgram scored)
    (steps : StepBounds initialMeaning scoredInterpretation measurable moves)
    (size : (size : α → NNReal) ×' ∀ parameter sample,
      Dedekind.le (abs (integrand.eval base integrandPure (sample, encode parameter)).val)
        (size parameter).toReal)
    (expectation : Exact.Forms.MonteCarlo.ChurchExpectation model integrand integrandPure) :
    Exact.Forms.MonteCarlo.ConsistentInProbability
      (fun count =>
        ((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).bind
            (moveReading (environment := environment) (currentType := firstType)
              (nextType := result) (moves (count + 1)))).kernel.precomp
          encode measurable)
      (fun count parameter table =>
        ((populationRatio (count + 1) integrand).eval base
          (Exact.Forms.MonteCarlo.importanceSelfNormalized_pure (count + 1) environment result
            integrandPure)
          (table, encode parameter)).val)
      (fun parameter => expectation.value (encode parameter)) := fun parameter => by
  have nonzero : NNReal.toReal (mass.mass parameter) ≠ Dedekind.zero := fun vanished =>
    mass.positive parameter (NNReal.ext (vanished.trans NNReal.toReal_zero.symm))
  have normalizedLaw : (model.kernel.precomp encode measurable) parameter =
      Measure.normalize ((scoredInterpretation.kernel.precomp encode measurable) parameter)
        (mass.normalizable parameter) := by
    refine (Kernel.precomp_apply _ _ _ _).trans ?_
    refine (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply model scoredInterpretation
        (encode parameter) (mass.normalizable parameter)).trans
      ?_
    exact Measure.normalize_congr (Kernel.precomp_apply _ _ _ _).symm _ _
  have integral : HasRealIntegral ((model.kernel.precomp encode measurable) parameter)
      (fun sample => (integrand.eval base integrandPure (sample, encode parameter)).val)
      (expectation.value (encode parameter)) := expectation.integral (encode parameter)
  have unit : HasRealIntegral ((model.kernel.precomp encode measurable) parameter)
      (fun _ => Dedekind.one) Dedekind.one :=
    HasRealIntegral.const (model.kernel_isProbability (encode parameter)) Dedekind.one
  rw [normalizedLaw] at integral unit
  have scaled := smul_hasRealIntegral _ _ (mass.mass parameter) integral
  have total := smul_hasRealIntegral _ _ (mass.mass parameter) unit
  rw [← mass.total parameter, Measure.smul_normalize] at scaled total
  have l2 : ∀ count,
      EmpiricalL2 (SMC.Forms.Population.churchLanes (count + 1))
        ((((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).bind
            (moveReading (environment := environment) (currentType := firstType)
              (nextType := result) (moves (count + 1)))).kernel)
          (encode parameter))
        ((scoredInterpretation.kernel.precomp encode measurable) parameter)
        (steps.advance parameter
          (NNReal.mul (initial.bound parameter) (initial.bound parameter),
            initial.bound parameter)).1 := fun count => by
    obtain ⟨properlyWeighted, bounded⟩ := law parameter
    have lanes : ∀ index,
        (((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).kernel)
              (encode parameter)).map
            (fun draws => draws index) (lane_measurable firstType.space index) =
          (sampler.kernel) (encode parameter) := fun index => by
      exact SMC.Forms.Population.draws_lane_kernel (count + 1)
        (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler) sampler index
        (encode parameter)
    have probability :=
      (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).kernel_isProbability
        (encode parameter)
    have drawn := initial_l2 (lanes := SMC.Forms.Population.churchLanes (count + 1))
      probability properlyWeighted bounded lanes (fun first second distinct =>
        draws_lane_pair (count + 1) sampler first second distinct (encode parameter))
    have run :=
      (steps.keeps (count + 1) parameter probability
        (incoming := (NNReal.mul (initial.bound parameter) (initial.bound parameter),
          initial.bound parameter))
        (initial_weight_bounded (SMC.Forms.Population.churchLanes (count + 1)) bounded lanes)
        drawn).1
    rw [SMC.Forms.Population.population_bind_kernel environment firstType result (count + 1)
        (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler)
        (moveReading (environment := environment) (currentType := firstType)
          (nextType := result) (moves (count + 1)))
        (encode parameter)]
    exact run
  have converges := population_consistent
    (fun count => SMC.Forms.Population.churchLanes (count + 1))
    (fun count => Exact.Forms.MonteCarlo.enumerate_length (count + 1)) l2 total
    (fun vanished => nonzero ((Dedekind.mul_one _).symm.trans vanished)) (size.2 parameter) scaled
  have limit : Dedekind.div
        (Dedekind.mul (NNReal.toReal (mass.mass parameter)) (expectation.value (encode parameter)))
        (Dedekind.mul (NNReal.toReal (mass.mass parameter)) Dedekind.one) =
      expectation.value (encode parameter) := by
    rw [Dedekind.mul_one, Dedekind.mul_comm, Dedekind.mul_div_assoc, Dedekind.div_eq_mul_inverse,
      Dedekind.mul_inverse_cancel nonzero, Dedekind.mul_one]
  rw [limit] at converges
  refine (congrArg (fun estimate => ConvergesInProbability _ estimate _)
      (funext fun count =>
        funext fun table =>
          populationRatio_eval (count + 1) environment result integrandPure
            (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure)
            (Exact.Forms.MonteCarlo.drawnWeight_pure result) _ table (encode parameter))).mpr
    ?_
  intro tolerance positive bound boundPositive
  obtain ⟨stage, bounded⟩ := converges tolerance positive bound boundPositive
  exact ⟨stage, bounded⟩

/-- The consistent answer the premises give. The exhibit is Church code at
every size: `N` runs of the sampler, the move at `N`, and the population ratio.
The interpretations and bounds only prove it. -/
@[macro_inline, trust_claim] def smcConsistentAnswer (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) {first : Ty}
    {firstType : FirstOrder first} {firstGrade : Grade}
    {initialProgram : Code context firstGrade first}
    (initialMeaning : FirstOrderInterpretation environment firstType initialProgram)
    (model : FirstOrderInterpretation environment result (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : FirstOrderInterpretation environment result scored)
    (mass : Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (initial : InitialSampler (environment := environment) encode
      (initialMeaning.kernel.precomp encode measurable))
    (moves : (count : Nat) → [NeZero count] →
      SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable)
        count count initialProgram scored)
    (steps : StepBounds initialMeaning scoredInterpretation measurable moves)
    (size : (size : α → NNReal) ×' ∀ parameter sample,
      Dedekind.le (abs (integrand.eval base integrandPure (sample, encode parameter)).val)
        (size parameter).toReal)
    (evidence : ValueEvidence (FirstOrderContext.cons result environment) (.real .all) integrand)
    (expectation : Exact.Forms.MonteCarlo.ChurchExpectation model integrand integrandPure) :
    Exact.Forms.MonteCarlo.ChurchConsistentAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored))
      (fun count => SMC.Forms.Population.populationType (count + 1) result) integrand
      integrandPure where
  exhibit :=
    ⟨fun count =>
        let move : Code (SMC.Forms.Population.populationTy (count + 1) first :: context) .prob
            (SMC.Forms.Population.populationTy (count + 1) ty) := (moves (count + 1)).exhibit
        (ch% do
          let draws ← SMC.Forms.Population.replicateProgram (count + 1) initial.program
          move : context ⊢ Prob (SMC.Forms.Population.populationTy (count + 1) ty)),
      fun count =>
        ⟨populationRatio (count + 1) integrand,
          ⟨Exact.Forms.MonteCarlo.importanceSelfNormalized_pure (count + 1) environment result
              integrandPure,
            Exact.Forms.MonteCarlo.importanceSelfNormalized_measurable
              (environment := environment) (result := result) (count + 1) evidence.measurable⟩⟩⟩
  holds := by
    obtain ⟨sampler, law⟩ := initial.law
    exact (Core.Answer.ofView (Exact.Plan.familyView source environment result encode measurable)
      (Exact.Plan.familyView_safe source environment result encode measurable
        (.promote (Code.normalizeOk scored)) model.safe)
      (Core.Answer.ofGuarantee
        (anchor := Exact.Requests.realIntegralRequest
          (Exact.Plan.churchRealScalarFamily environment encode) fun parameter sample =>
            (integrand.eval base integrandPure (sample, encode parameter)).val)
        (interface := Exact.Forms.MonteCarlo.churchEstimatorSequence source environment
          (fun count => SMC.Forms.Population.populationType (count + 1) result) encode
          measurable)
        (g := Exact.Forms.MonteCarlo.consistentInProbability)
        (S := Core.Answer.identitySubject _) (target := model.kernel.precomp encode measurable) rfl
        (exact := fun parameter => expectation.value (encode parameter))
        (candidate := ⟨fun count =>
            ((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).bind
                (moveReading (environment := environment) (currentType := firstType)
                  (nextType := result) (moves (count + 1)))).kernel.precomp
              encode measurable,
          fun count parameter table =>
            ((populationRatio (count + 1) integrand).eval base
              (Exact.Forms.MonteCarlo.importanceSelfNormalized_pure (count + 1) environment
                result integrandPure)
              (table, encode parameter)).val⟩)
        (fun parameter => expectation.integral (encode parameter))
        (smc_consistent source environment result encode measurable scored integrand integrandPure
          initialMeaning model scoredInterpretation mass initial sampler law moves steps size
          expectation)
        ⟨⟨fun count =>
              .bind (SMC.Forms.Population.replicateProgram (count + 1) initial.program)
                (moves (count + 1)).exhibit,
            fun count =>
              ⟨populationRatio (count + 1) integrand,
                ⟨Exact.Forms.MonteCarlo.importanceSelfNormalized_pure (count + 1) environment
                    result integrandPure,
                  Exact.Forms.MonteCarlo.importanceSelfNormalized_measurable
                    (environment := environment) (result := result) (count + 1)
                    evidence.measurable⟩⟩⟩,
          fun count =>
            ⟨⟨(Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).bind
                  (moveReading (environment := environment) (currentType := firstType)
                    (nextType := result) (moves (count + 1))),
                rfl⟩,
              fun _ _ => rfl⟩⟩)).holds

end Consistent

end RePPL.Inference.SMC.Consistency
