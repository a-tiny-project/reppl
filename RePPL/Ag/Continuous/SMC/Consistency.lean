import RePPL.Ag.Reflection.Sequential
import Problib.Inference.Population.Consistency
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Consistent populations from supplied target sequences

A supplied target sequence run from `N` independent weighted draws gives a
population whose self-normalized estimate converges in probability to the
normalized model's expectation as `N` grows. The route is problib's population
L² law (`EmpiricalL2`): each stage carries it to the next target, and the
constant it reaches never reads `N`.

Each stage consumes one landed theorem, and RePPL supplies its certificates
from the Church code:

| stage        | theorem                          | certificate                                  |
|--------------|----------------------------------|----------------------------------------------|
| initial      | `initial_l2`                     | `draws_lane_law`, `draws_lane_pair`          |
| `propagate`  | `propagation_l2`                 | `lane_marginals`, `lane_pairwise`            |
| `smcp3`      | `propagation_l2`, `lanewise_l2`  | the same, on the extended draw               |
| `rejuvenate` | `propagation_l2` at `unitWeight` | `rejuvenate_lane_apply`                      |
| `resample`   | `resampling_l2`                  | `resample_law`, `ancestors_independent`      |
| `final`      | `lanewise_l2`                    | `lanewise_apply`                             |

`lane_pairwise` and `ancestors_independent` read independence off `vmap`
through `lintegral_vmap_pair`. The increment bounds are the caller's
(`StageBounds`), almost surely under each stage's proposal and read at every
encoded parameter. `sequential_l2` folds the stages, and `smcConsistentPlan`
answers the consistent expectation request for the normalized model with the
ratio `(Σ_j f(x_j) w_j) / (Σ_j w_j)` at every size.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction
open Problib.Inference
open Problib.Analysis (categorical)
open Problib.Analysis.Real (abs)
open RePPL.Ag.Reflection
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Independent lanes -/

section Lanes

variable (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next)

/-- Given the population, distinct lanes of a lane program are independent. -/
@[trust_claim] theorem lane_pairwise (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane) (input : Env base context) :
    PairwiseProduct (ι := Shape.Index [count]) (space := currentType.space)
      (result := nextType.space)
      (sectionAt ⟦laneInterpretation environment currentType nextType count laneMeaning⟧
        input) := by
  intro draws first second distinct function measurable
  rw [lane_marginals environment currentType nextType count laneMeaning input draws first,
    lane_marginals environment currentType nextType count laneMeaning input draws second]
  refine (congrArg (fun measure => lintegral measure _) (sectionAt_apply _ input draws)).trans ?_
  refine (Meaning.lintegral_vmap_pair (result := .product nextType .nnreal)
    (.product currentType .nnreal) (.var .head)
    (ValueMeasurable.var (FirstOrderContext.cons (populationType count currentType) environment)
      .head) _ first second distinct (draws, input) function measurable).trans ?_
  simp only [Interpretation.rename_apply, Renaming.eval_lift, Renaming.eval_weaken,
    sectionAt_apply]
  rfl

variable {environment}

/-- Distinct lanes of replicated draws are independent, each with the
sampler's law. -/
@[trust_claim] theorem draws_lane_pair (count : Nat) {result : FirstOrder ty} {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) (first second : Shape.Index [count])
    (distinct : first ≠ second) (input : Env base context) :
    IndependentPair (⟦drawsInterpretation count sampler⟧ input) (fun table => table first)
      (fun table => table second) (⟦sampler⟧ input) (⟦sampler⟧ input) := by
  intro function measurable
  refine (Meaning.lintegral_vmap_pair (environment := environment) (.index [count])
    (.tabulate (.var .head)) (index_tensor_measurable count) _ first second distinct input
    function measurable).trans ?_
  simp only [Interpretation.rename_apply, Renaming.eval_weaken]

/-- At positive total weight, distinct children draw their ancestors
independently, each from the categorical law of the weights. -/
@[trust_claim] theorem ancestors_independent (count : Nat) [NeZero count] (result : FirstOrder ty)
    (input : Env base context) :
    IndependentAncestors (churchLanes count) (ancestorKernel count environment result input) where
  marginal draws positive child :=
    ancestors_marginal count environment result input draws child positive
  pair draws positive first second distinct function measurable := by
    have drawn : ∀ child, ((ancestorDrawInterpretation count environment result).rename
        (FirstOrderContext.cons (.index [count]) (FirstOrderContext.cons .unit
          (FirstOrderContext.cons (populationType count result) environment)))
        (Renaming.lift (Renaming.weaken .unit))).meaning.kernel (child, (), draws, input) =
        categorical (churchLanes count).list fun lane => (draws lane).2 := fun child =>
      (congrArg (fun environmentValue =>
        ⟦ancestorDrawInterpretation count environment result⟧ environmentValue)
        ((Renaming.eval_lift base (bound := .index [count])
          (Renaming.weaken (context := populationTy count ty :: context) .unit)
          child ((), draws, input)).trans
          (congrArg _ (Renaming.eval_weaken base (context := populationTy count ty :: context)
            (bound := .unit) () (draws, input))))).trans
      (ancestorDraw_apply count environment result input draws child positive)
    refine (congrArg (fun measure => lintegral measure _) ((sectionAt_apply _ input draws).trans
      (Meaning.sumCases_apply .unit .unit (positiveTotalValue count)
        (positiveTotalEvidence count environment result).measurable _ _ (draws, input)))).trans ?_
    rw [positiveTotal_eval_positive count _ draws input positive]
    refine (Meaning.lintegral_vmap_pair (result := .index [count]) (.index [count])
      (.tabulate (.var .head)) (index_tensor_measurable (environment := FirstOrderContext.cons .unit
        (FirstOrderContext.cons (populationType count result) environment)) count) _ first second
      distinct ((), draws, input) function measurable).trans ?_
    refine (congrArg (fun measure => lintegral measure _) (drawn first)).trans ?_
    exact congrArg (lintegral _) (funext fun _ =>
      congrArg (fun measure => lintegral measure _) (drawn second))

end Lanes

/-! ### Stage laws -/

section Stages

variable (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next) (count : Nat) [NeZero count]
  {population : Measure (populationSpace (Shape.Index [count]) currentType.space)}
  {constant weight bound : NNReal}

/-- A propagation stage whose increment is a sequential Radon-Nikodym weight at
most `bound` carries the L² law to the next target. It multiplies the constant
by `bound²` after adding the square of the incoming weight bound, and
multiplies the weight bound by `bound`. -/
@[trust_claim] theorem propagate_l2 {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) {sourceTarget : Measure currentType.space}
    {nextTarget : Measure nextType.space}
    (rn : SeqRN sourceTarget nextTarget (sectionAt ⟦proposalMeaning⟧ input)
      (incrementAt environment currentType nextType increment input))
    (bounded : ∀ value, (sectionAt ⟦proposalMeaning⟧ input value).AE fun proposed =>
      NNReal.le (incrementAt environment currentType nextType increment input (value, proposed))
        bound)
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (churchLanes count) population sourceTarget constant) :
    EmpiricalL2 (churchLanes count)
        (population.bind (sectionAt ⟦laneInterpretation environment currentType nextType count
          (propagateLaneInterpretation environment currentType nextType proposalMeaning
            increment)⟧ input))
        nextTarget (NNReal.mul (NNReal.mul bound bound)
          (NNReal.add constant (NNReal.mul weight weight))) ∧
      WeightBounded (population.bind (sectionAt ⟦laneInterpretation environment currentType
          nextType count (propagateLaneInterpretation environment currentType nextType
            proposalMeaning increment)⟧ input))
        (NNReal.mul weight bound) := by
  have marginals := laneMarginals_congr (lane_marginals environment currentType nextType count
      (propagateLaneInterpretation environment currentType nextType proposalMeaning increment)
      input)
    (propagate_lane_apply environment currentType nextType proposalMeaning increment input)
  have incrementBounded : ∀ value, (incrementKernel (sectionAt ⟦proposalMeaning⟧ input)
      (sectionAtFinite proposalMeaning.meaning.sfinite input)
      (incrementAt environment currentType nextType increment input)
      (incrementAt_measurable environment currentType nextType increment input) value).AE
      fun draw => NNReal.le draw.2 bound := fun value => by
    rw [incrementKernel_apply]
    exact ae_map_weight_le _ (bounded value)
  have incrementMarkov := incrementKernel_markov (fun value => by
      rw [sectionAt_apply]
      exact proposalMeaning.probability (value, input))
    (sectionAtFinite proposalMeaning.meaning.sfinite input)
    (incrementAt_measurable environment currentType nextType increment input)
  have propagated := propagation_l2 probability incrementMarkov incrementBounded
    (lane_markov environment currentType nextType count _ input) marginals
    (lane_pairwise environment currentType nextType count _ input) weights l2
  rw [(seq_rn_iff_bind (sectionAtFinite proposalMeaning.meaning.sfinite input)
    (incrementAt_measurable environment currentType nextType increment input)).mp rn]
    at propagated
  exact ⟨propagated,
    propagation_weight_bounded (churchLanes count) incrementBounded marginals weights⟩

/-- An SMCP3 stage whose density at the transformed point is at most `bound`
carries the L² law to the next target with propagation's constant: it
propagates to the extended target, then forgets the reverse auxiliary lane by
lane. -/
@[trust_claim] theorem smcp3_l2 {auxiliary reverse : Ty} (auxiliaryType : FirstOrder auxiliary)
    (reverseType : FirstOrder reverse) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal)
    (input : Env base context) {sourceTarget : Measure currentType.space}
    {nextTarget : Measure nextType.space} {backward : Kernel nextType.space reverseType.space}
    (backwardMarkov : ∀ value, Measure.IsProbability (backward value))
    (backwardFinite : Kernel.IsSFinite backward)
    (answer : nextTarget.semiproduct backward backwardFinite =
      ((sourceTarget.semiproduct (sectionAt ⟦forwardMeaning⟧ input)
          (sectionAtFinite forwardMeaning.meaning.sfinite input)).map
        (transformAt environment currentType nextType auxiliaryType reverseType transform input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
          transform input)).withDensity
        (fun pair => ENNReal.finite (densityAt environment nextType reverseType density input
          pair)))
    (bounded : ∀ value, (sectionAt ⟦forwardMeaning⟧ input value).AE fun auxiliaryValue =>
      NNReal.le (densityAt environment nextType reverseType density input
        (transformAt environment currentType nextType auxiliaryType reverseType transform input
          (value, auxiliaryValue))) bound)
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (churchLanes count) population sourceTarget constant) :
    EmpiricalL2 (churchLanes count)
        (population.bind (sectionAt ⟦smcp3Interpretation environment currentType nextType
          auxiliaryType reverseType count forwardMeaning transform density⟧ input))
        nextTarget (NNReal.mul (NNReal.mul bound bound)
          (NNReal.add constant (NNReal.mul weight weight))) ∧
      WeightBounded (population.bind (sectionAt ⟦smcp3Interpretation environment currentType
          nextType auxiliaryType reverseType count forwardMeaning transform density⟧ input))
        (NNReal.mul weight bound) := by
  refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      nextTarget _ ∧ WeightBounded (population.bind kernel) _)
    (smcp3_apply environment currentType nextType auxiliaryType reverseType count forwardMeaning
      transform density input)).mpr ?_
  refine (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure nextTarget _ ∧
      WeightBounded measure _)
    ((Measure.bind_assoc _ _ _).symm.trans (Measure.bind_deterministic _ _ _))).mpr ?_
  have marginals : LaneMarginals (sectionAt ⟦laneInterpretation environment currentType
      (.product nextType reverseType) count (propagateLaneInterpretation environment currentType
        (.product nextType reverseType) (smcp3ProposalInterpretation environment currentType
          nextType auxiliaryType reverseType forwardMeaning transform)
        (smcp3IncrementValue environment currentType nextType reverseType density))⟧ input)
      (reweight (incrementKernel (smcp3Proposal (sectionAt ⟦forwardMeaning⟧ input)
          (sectionAtFinite forwardMeaning.meaning.sfinite input)
          (transformAt environment currentType nextType auxiliaryType reverseType transform input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
            transform input))
        (smcp3ProposalFinite (sectionAtFinite forwardMeaning.meaning.sfinite input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
            transform input))
        (fun pair => densityAt environment nextType reverseType density input pair.2)
        (stage_density_measurable (densityAt_measurable environment nextType reverseType density
          input)))
        (incrementKernelFinite _ _)) :=
    laneMarginals_congr
      (lane_marginals environment currentType (.product nextType reverseType) count
        (propagateLaneInterpretation environment currentType (.product nextType reverseType)
          (smcp3ProposalInterpretation environment currentType nextType auxiliaryType reverseType
            forwardMeaning transform)
          (smcp3IncrementValue environment currentType nextType reverseType density)) input)
      ((propagate_lane_apply environment currentType (.product nextType reverseType) _ _
          input).trans
        (reweight_increment_congr
          (smcp3ProposalInterpretation_section environment currentType nextType auxiliaryType
            reverseType forwardMeaning transform input)
          (smcp3_increment_eval environment currentType nextType reverseType density input)))
  have incrementBounded : ∀ value, (incrementKernel
        (smcp3Proposal (sectionAt ⟦forwardMeaning⟧ input)
          (sectionAtFinite forwardMeaning.meaning.sfinite input)
          (transformAt environment currentType nextType auxiliaryType reverseType transform input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
            transform input))
        (smcp3ProposalFinite (sectionAtFinite forwardMeaning.meaning.sfinite input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
            transform input))
        (fun pair => densityAt environment nextType reverseType density input pair.2)
        (stage_density_measurable (densityAt_measurable environment nextType reverseType density
          input)) value).AE fun draw => NNReal.le draw.2 bound := fun value => by
    rw [incrementKernel_apply, smcp3Proposal_apply, Measure.map_comp]
    exact ae_map_weight_le _ (bounded value)
  have incrementMarkov := incrementKernel_markov
    (smcp3Proposal_markov (fun value => by
        rw [sectionAt_apply]
        exact forwardMeaning.probability (value, input))
      (sectionAtFinite forwardMeaning.meaning.sfinite input)
      (transformAt_measurable environment currentType nextType auxiliaryType reverseType
        transform input))
    (smcp3ProposalFinite (sectionAtFinite forwardMeaning.meaning.sfinite input)
      (transformAt_measurable environment currentType nextType auxiliaryType reverseType
        transform input))
    (stage_density_measurable (densityAt_measurable environment nextType reverseType density
      input))
  have propagated := propagation_l2 probability incrementMarkov incrementBounded
    (lane_markov environment currentType (.product nextType reverseType) count _ input) marginals
    (lane_pairwise environment currentType (.product nextType reverseType) count _ input) weights
    l2
  rw [(seq_rn_iff_bind _ _).mp (seq_rn_of_extended_density
    (sectionAtFinite forwardMeaning.meaning.sfinite input) backwardFinite
    (transformAt_measurable environment currentType nextType auxiliaryType reverseType transform
      input)
    (densityAt_measurable environment nextType reverseType density input) answer)] at propagated
  have mapped := lanewise_l2 (mapAt_measurable environment (.product nextType reverseType)
    nextType (forgetReverse environment nextType reverseType) input) propagated
  have forgotten : (nextTarget.semiproduct backward backwardFinite).map
      (mapAt environment (.product nextType reverseType) nextType
        (forgetReverse environment nextType reverseType) input)
      (mapAt_measurable environment (.product nextType reverseType) nextType
        (forgetReverse environment nextType reverseType) input) = nextTarget :=
    (map_congr_fun _ Prod.fst _ (Space.first_measurable _ _) rfl fun _ => rfl).trans
      (semiproduct_map_fst nextTarget backwardFinite backwardMarkov)
  exact ⟨(congrArg (fun target => EmpiricalL2 (churchLanes count) _ target _) forgotten).mp mapped,
    lanewise_weight_bounded (churchLanes count)
    (mapAt_measurable environment (.product nextType reverseType) nextType
      (forgetReverse environment nextType reverseType) input)
    (propagation_weight_bounded (churchLanes count) incrementBounded marginals weights)⟩

/-- A rejuvenation by a kernel that leaves the target invariant keeps the L²
law at its target. It adds the square of the weight bound to the constant and
keeps the weight bound. -/
@[trust_claim] theorem rejuvenate_l2 {move : (context, current) ⊢ Prob current}
    (moveMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) currentType move)
    (input : Env base context) {target : Measure currentType.space}
    (invariant : KernelInvariant target (sectionAt ⟦moveMeaning⟧ input))
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (churchLanes count) population target constant) :
    EmpiricalL2 (churchLanes count)
        (population.bind (sectionAt ⟦laneInterpretation environment currentType currentType count
          (rejuvenateLaneInterpretation environment currentType moveMeaning)⟧ input))
        target (NNReal.add constant (NNReal.mul weight weight)) ∧
      WeightBounded (population.bind (sectionAt ⟦laneInterpretation environment currentType
          currentType count (rejuvenateLaneInterpretation environment currentType moveMeaning)⟧
          input)) weight := by
  have marginals : LaneMarginals (sectionAt ⟦laneInterpretation environment currentType
      currentType count (rejuvenateLaneInterpretation environment currentType moveMeaning)⟧ input)
      (reweight (unitWeight (sectionAt ⟦moveMeaning⟧ input))
        (unitWeightFinite (sectionAtFinite moveMeaning.meaning.sfinite input))) :=
    laneMarginals_congr (lane_marginals environment currentType currentType count
        (rejuvenateLaneInterpretation environment currentType moveMeaning) input)
      (rejuvenate_lane_apply environment currentType moveMeaning input)
  have unitBounded : ∀ value, (unitWeight (sectionAt ⟦moveMeaning⟧ input) value).AE
      fun draw => NNReal.le draw.2 NNReal.one := fun value => by
    rw [unitWeight_apply]
    exact ae_map_weight_le _ (Measure.ae_of_forall fun _ => NNReal.le_refl NNReal.one)
  have unitMarkov := unitWeight_markov (kernel := sectionAt ⟦moveMeaning⟧ input) fun value => by
    rw [sectionAt_apply]
    exact moveMeaning.probability (value, input)
  have propagated := propagation_l2 probability unitMarkov unitBounded
    (lane_markov environment currentType currentType count _ input) marginals
    (lane_pairwise environment currentType currentType count _ input) weights l2
  have kept := propagation_weight_bounded (churchLanes count) unitBounded marginals weights
  rw [barycenterKernel_unitWeight, invariant, NNReal.mul_one, NNReal.one_mul] at propagated
  rw [NNReal.mul_one] at kept
  exact ⟨propagated, kept⟩

/-- Resampling keeps the L² law at its target. Its ancestors are independent, so
it adds the square of the weight bound to the constant, and it keeps the weight
bound. -/
@[trust_claim] theorem resample_l2 (input : Env base context) {target : Measure currentType.space}
    (probability : Measure.IsProbability population) (weights : WeightBounded population weight)
    (l2 : EmpiricalL2 (churchLanes count) population target constant) :
    EmpiricalL2 (churchLanes count)
        (population.bind (sectionAt ⟦resampleInterpretation count environment currentType⟧ input))
        target (NNReal.add constant (NNReal.mul weight weight)) ∧
      WeightBounded
        (population.bind (sectionAt ⟦resampleInterpretation count environment currentType⟧ input))
        weight := by
  obtain ⟨equal, unbiased, _⟩ := resample_law count environment currentType input
  have markov : ∀ draws, Measure.IsProbability
      (sectionAt ⟦resampleInterpretation count environment currentType⟧ input draws) :=
    fun draws => by
      rw [sectionAt_apply]
      exact (resampleInterpretation count environment currentType).probability (draws, input)
  have ancestorsMarkov : ∀ draws, Measure.IsProbability
      (ancestorKernel count environment currentType input draws) := fun draws => by
    unfold ancestorKernel
    rw [sectionAt_apply]
    exact (ancestorsInterpretation count environment currentType).probability (draws, input)
  rw [equal] at markov
  refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
    target _ ∧ WeightBounded (population.bind kernel) weight) equal).mpr ?_
  have resampled := resampling_l2 probability markov (empirical_resample unbiased)
    (resampling_error_of_independent (churchLanes count) ancestorsMarkov
      (ancestors_independent count currentType input)) weights l2
  rw [NNReal.one_mul] at resampled
  exact ⟨resampled, resampling_weight_bounded (churchLanes count) weights⟩

end Stages

/-! ### The sequence -/

section Sequence

variable {environment : FirstOrderContext context} {result : FirstOrder ty} {count : Nat}

-- Index promotion would lift the first type out of the sequence index and leave
-- its `Ty` behind, so the indices stay indices.
set_option inductive.autoPromoteIndices false in
/-- One bound per weighted stage: the increment of a `propagate` stage, and the
density of an `smcp3` stage at the transformed point, almost surely under the
stage's proposal at every encoded parameter. `resample`, `rejuvenate` and
`final` carry none. -/
@[trust_claim] inductive StageBounds (encode : α → Env base context) {last : Ty} {lastType : FirstOrder last} :
    {first : Ty} → {firstType : FirstOrder first} →
    ChurchTargetSequence environment result count firstType lastType → Type
  | propagate {current next : Ty} {currentType : FirstOrder current}
      {nextType : FirstOrder next}
      {target : Kernel environment.space nextType.space}
      {proposal : (context, current) ⊢ Prob next}
      {increment : ChurchValue
        (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal}
      {rest : ChurchTargetSequence environment result count nextType lastType}
      (bound : α → NNReal)
      (bounded : ∀ (proposalMeaning :
          Interpretation (FirstOrderContext.cons currentType environment) nextType proposal)
        (parameter : α) value,
        (sectionAt ⟦proposalMeaning⟧ (encode parameter) value).AE fun proposed =>
          NNReal.le (incrementAt environment currentType nextType increment (encode parameter)
            (value, proposed)) (bound parameter))
      (restBounds : StageBounds encode rest) :
      StageBounds encode (firstType := currentType)
        (.propagate (currentType := currentType) target proposal increment rest)
  | smcp3 {current auxiliary next reverse : Ty} {currentType : FirstOrder current}
      {auxiliaryType : FirstOrder auxiliary} {nextType : FirstOrder next}
      {reverseType : FirstOrder reverse}
      {target : Kernel environment.space nextType.space}
      {backward : Kernel (FirstOrderContext.cons nextType environment).space reverseType.space}
      {backwardFinite : Kernel.IsSFinite backward}
      {forward : (context, current) ⊢ Prob auxiliary}
      {transform : ChurchValue (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)}
      {density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
        .nnreal}
      {rest : ChurchTargetSequence environment result count nextType lastType}
      (bound : α → NNReal)
      (bounded : ∀ (forwardMeaning :
          Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
        (parameter : α) value,
        (sectionAt ⟦forwardMeaning⟧ (encode parameter) value).AE fun auxiliaryValue =>
          NNReal.le (densityAt environment nextType reverseType density (encode parameter)
            (transformAt environment currentType nextType auxiliaryType reverseType transform
              (encode parameter) (value, auxiliaryValue))) (bound parameter))
      (restBounds : StageBounds encode rest) :
      StageBounds encode (firstType := currentType)
        (.smcp3 (currentType := currentType) (auxiliaryType := auxiliaryType) target backward
          backwardFinite forward transform density rest)
  | resample {current : Ty} {currentType : FirstOrder current}
      {rest : ChurchTargetSequence environment result count currentType lastType}
      (restBounds : StageBounds encode rest) :
      StageBounds encode (firstType := currentType) (.resample rest)
  | rejuvenate {current : Ty} {currentType : FirstOrder current}
      {move : (context, current) ⊢ Prob current}
      {rest : ChurchTargetSequence environment result count currentType lastType}
      (restBounds : StageBounds encode rest) :
      StageBounds encode (firstType := currentType) (.rejuvenate move rest)
  | final {ret : ChurchValue (FirstOrderContext.cons lastType environment) result} :
      StageBounds encode (firstType := lastType) (.final lastType ret)

namespace StageBounds

variable {encode : α → Env base context}

/-- The L² constant a sequence reaches from an incoming constant and weight
bound, at each parameter. A weighted stage at bound `b` sends `(c, w)` to
`(b²(c + w²), w·b)`, and `resample` and `rejuvenate` send it to `(c + w², w)`.
It never reads the count. -/
@[trust_claim] noncomputable def constant {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    {sequence : ChurchTargetSequence environment result count firstType lastType} :
    StageBounds encode sequence → (α → NNReal) → (α → NNReal) → α → NNReal
  | .propagate bound _ rest, incoming, weight =>
      rest.constant
        (fun parameter => NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
          (NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter))))
        (fun parameter => NNReal.mul (weight parameter) (bound parameter))
  | .smcp3 bound _ rest, incoming, weight =>
      rest.constant
        (fun parameter => NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
          (NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter))))
        (fun parameter => NNReal.mul (weight parameter) (bound parameter))
  | .resample rest, incoming, weight =>
      rest.constant
        (fun parameter =>
          NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter)))
        weight
  | .rejuvenate rest, incoming, weight =>
      rest.constant
        (fun parameter =>
          NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter)))
        weight
  | .final, incoming, _ => incoming

/-- The bounds of a sequence bound its relabeled stages. -/
@[trust_claim] def relabel (other : Nat) {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    {sequence : ChurchTargetSequence environment result count firstType lastType} :
    StageBounds encode sequence → StageBounds encode (sequence.relabel other)
  | .propagate bound bounded rest => .propagate bound bounded (rest.relabel other)
  | .smcp3 bound bounded rest => .smcp3 bound bounded (rest.relabel other)
  | .resample rest => .resample (rest.relabel other)
  | .rejuvenate rest => .rejuvenate (rest.relabel other)
  | .final => .final

/-- Relabeling keeps the constant: no stage reads the count. -/
@[trust_claim] theorem constant_relabel (other : Nat) {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    {sequence : ChurchTargetSequence environment result count firstType lastType} :
    (bounds : StageBounds encode sequence) → (incoming weight : α → NNReal) →
    (bounds.relabel other).constant incoming weight = bounds.constant incoming weight
  | .propagate _ _ rest, _, _ => constant_relabel other rest _ _
  | .smcp3 _ _ rest, _, _ => constant_relabel other rest _ _
  | .resample rest, _, _ => constant_relabel other rest _ _
  | .rejuvenate rest, _, _ => constant_relabel other rest _ _
  | .final, _, _ => rfl

end StageBounds

variable [NeZero count] {source : Space α} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}
  {scored : Kernel source result.space}

/-- `sequential_l2`: a sequence run from a population with the L² law for its
first target has the L² law for the scored law, with the constant its bounds
reach. It never reads the count. -/
@[trust_claim] theorem sequential_l2 (parameter : α) :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    (sequence : ChurchTargetSequence environment result count firstType lastType) →
    (bounds : StageBounds encode sequence) → {current : Kernel environment.space firstType.space} →
    (obligations : sequence.Obligations encode measurable scored current) →
    {population : Measure (populationSpace (Shape.Index [count]) firstType.space)} →
    Measure.IsProbability population → {incoming weight : α → NNReal} →
    WeightBounded population (weight parameter) →
    EmpiricalL2 (churchLanes count) population (current (encode parameter)) (incoming parameter) →
    EmpiricalL2 (churchLanes count)
      (population.bind (sectionAt ⟦sequence.interpretation obligations⟧ (encode parameter)))
      (scored parameter) (bounds.constant incoming weight parameter)
  | _, _, currentType, _, .propagate (nextType := nextType) _ _ increment rest,
      .propagate bound bounded restBounds, _, obligations, population, probability, incoming,
      weight, weights, l2 => by
    have stage := propagate_l2 environment currentType nextType count
      (Classical.choose obligations.1) increment (encode parameter)
      (Classical.choose_spec obligations.1 parameter) (bounded _ parameter) probability weights l2
    have markov : ∀ draws, Measure.IsProbability
        (sectionAt ⟦laneInterpretation environment currentType nextType count
          (propagateLaneInterpretation environment currentType nextType
            (Classical.choose obligations.1) increment)⟧ (encode parameter) draws) :=
      lane_markov environment currentType nextType count _ (encode parameter)
    have continued := sequential_l2 parameter rest restBounds obligations.2
      (probability.bind _ markov)
      (incoming := fun parameter => NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
        (NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter))))
      (weight := fun parameter => NNReal.mul (weight parameter) (bound parameter))
      stage.2 stage.1
    refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      (scored parameter) _) (then_apply environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        _ _ (encode parameter))).mpr ?_
    exact (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure (scored parameter) _)
      (Measure.bind_assoc _ _ _)).mp continued
  | _, _, currentType, _,
      .smcp3 (auxiliaryType := auxiliaryType) (nextType := nextType) (reverseType := reverseType)
        _ _ backwardFinite _ transform density rest,
      .smcp3 bound bounded restBounds, _, obligations, population, probability, incoming,
      weight, weights, l2 => by
    have stage := smcp3_l2 environment currentType nextType count auxiliaryType reverseType
      (Classical.choose obligations.1) transform density (encode parameter)
      ((Classical.choose_spec obligations.1).1 parameter)
      (sectionAtFinite backwardFinite (encode parameter))
      ((Classical.choose_spec obligations.1).2 parameter) (bounded _ parameter) probability weights
      l2
    have markov : ∀ draws, Measure.IsProbability
        (sectionAt ⟦smcp3Interpretation environment currentType nextType auxiliaryType
          reverseType count (Classical.choose obligations.1) transform density⟧
          (encode parameter) draws) := fun draws => by
      rw [sectionAt_apply]
      exact (smcp3Interpretation environment currentType nextType auxiliaryType reverseType count
        (Classical.choose obligations.1) transform density).probability (draws, encode parameter)
    have continued := sequential_l2 parameter rest restBounds obligations.2
      (probability.bind _ markov)
      (incoming := fun parameter => NNReal.mul (NNReal.mul (bound parameter) (bound parameter))
        (NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter))))
      (weight := fun parameter => NNReal.mul (weight parameter) (bound parameter))
      stage.2 stage.1
    refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      (scored parameter) _) (then_apply environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        _ _ (encode parameter))).mpr ?_
    exact (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure (scored parameter) _)
      (Measure.bind_assoc _ _ _)).mp continued
  | _, _, currentType, _, .resample rest, .resample bounds, _, obligations, population,
      probability, incoming, weight, weights, l2 => by
    have stage := resample_l2 environment currentType count (encode parameter) probability weights
      l2
    have markov : ∀ draws, Measure.IsProbability
        (sectionAt ⟦resampleInterpretation count environment currentType⟧ (encode parameter)
          draws) := fun draws => by
      rw [sectionAt_apply]
      exact (resampleInterpretation count environment currentType).probability
        (draws, encode parameter)
    have continued := sequential_l2 parameter rest bounds obligations
      (probability.bind _ markov)
      (incoming := fun parameter =>
        NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter)))
      (weight := weight) stage.2 stage.1
    refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      (scored parameter) _) (then_apply environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result) _ _ (encode parameter))).mpr ?_
    exact (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure (scored parameter) _)
      (Measure.bind_assoc _ _ _)).mp continued
  | _, _, currentType, _, .rejuvenate _ rest, .rejuvenate bounds, _, obligations, population,
      probability, incoming, weight, weights, l2 => by
    have stage := rejuvenate_l2 environment currentType count (Classical.choose obligations.1)
      (encode parameter) (Classical.choose_spec obligations.1 parameter) probability weights l2
    have markov : ∀ draws, Measure.IsProbability
        (sectionAt ⟦laneInterpretation environment currentType currentType count
          (rejuvenateLaneInterpretation environment currentType
            (Classical.choose obligations.1))⟧ (encode parameter) draws) :=
      lane_markov environment currentType currentType count _ (encode parameter)
    have continued := sequential_l2 parameter rest bounds obligations.2
      (probability.bind _ markov)
      (incoming := fun parameter =>
        NNReal.add (incoming parameter) (NNReal.mul (weight parameter) (weight parameter)))
      (weight := weight) stage.2 stage.1
    refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      (scored parameter) _) (then_apply environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result) _ _ (encode parameter))).mpr ?_
    exact (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure (scored parameter) _)
      (Measure.bind_assoc _ _ _)).mp continued
  | _, _, _, _, .final lastType ret, .final, _, obligations, population, _, _, _, _, l2 => by
    have presents := (ChurchTargetSequence.final (count := count) lastType ret).terminal_presents
      obligations parameter
    refine (congrArg (fun kernel => EmpiricalL2 (churchLanes count) (population.bind kernel)
      (scored parameter) _) (lanewise_apply environment lastType result count ret
        (encode parameter))).mpr ?_
    refine (congrArg (fun measure => EmpiricalL2 (churchLanes count) measure (scored parameter) _)
      (Measure.bind_deterministic _ _ _)).mpr ?_
    exact (congrArg (fun target => EmpiricalL2 (churchLanes count) _ target _) presents).mp
      (lanewise_l2 (mapAt_measurable environment lastType result ret (encode parameter)) l2)

end Sequence

/-! ### The self-normalized population estimate -/

/-- The self-normalized estimate over a population, `(Σ_j f(x_j) w_j) / (Σ_j w_j)`,
as Church code. It is the importance estimate read at the population's lanes. -/
@[trust_claim] abbrev populationRatio (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, populationTy count ty) ⊢ ℝ :=
  importanceSelfNormalized count integrand

/-- The Church ratio is the ratio of problib's unnormalized estimates of the
integrand and of one, at every population. At total weight zero both sides
divide by zero. -/
@[trust_claim] theorem populationRatio_eval (count : Nat) [NeZero count] {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (weightedPure : Pure (weightedIntegrand integrand))
    (weightPure : Pure (drawnWeight (context := context) (ty := ty)))
    (pure : Pure (populationRatio count integrand))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (populationRatio count integrand).eval base pure (draws, input) =
      Dedekind.div (unnormalizedEstimate (churchLanes count)
          (fun value => integrand.eval base integrandPure (value, input)) draws)
        (unnormalizedEstimate (churchLanes count) (fun _ => Dedekind.one) draws) := by
  have parts := Bool.and_eq_true_iff.mp pure
  have total : (monteCarloEstimate count drawnWeight).eval base parts.2 (draws, input) =
      unnormalizedEstimate (churchLanes count) (fun _ => Dedekind.one) draws := by
    rw [monteCarloEstimate_eval count weightPure, realReduce_sum_eq_listSum]
    unfold unnormalizedEstimate Lanes.realAverage
    rw [← reciprocalCount_share count]
    simp only [drawnWeight_eval, Dedekind.one_mul]
    rfl
  exact (congrArg (fun numerator => Dedekind.div numerator _)
    (populationEstimate_eval count integrandPure weightedPure parts.1 draws input)).trans
    (congrArg (Dedekind.div _) total)

/-! ### The plan -/

/-- A weighted sampler for the first target whose weights are almost surely at
most `bound`. Every lane of the initial population runs it once, at every
population size. -/
@[trust_claim] structure InitialSampler {source : Space α} {environment : FirstOrderContext context}
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {first : Ty} {firstType : FirstOrder first}
    (target : Kernel environment.space firstType.space) : Type where
  program : context ⊢ Prob (first × ℝ≥0)
  bound : α → NNReal
  law : ∃ interpretation : Interpretation environment (.product firstType .nnreal) program,
    ∀ parameter, ProperlyWeighted (target (encode parameter)) (⟦interpretation⟧ (encode parameter)) ∧
      (⟦interpretation⟧ (encode parameter)).AE fun draw => NNReal.le draw.2 (bound parameter)

section Plan

variable (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)

/-- At every parameter, the population ratio of the relabeled sequence run from
`N` draws of the sampler converges in probability to the normalized model's
expectation. Every size has the L² law for the scored law with one constant
(`sequential_l2`), and `population_consistent` divides the two estimates. -/
@[trust_claim] theorem smc_consistent (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result 1 firstType lastType)
    (model : Nonempty (Interpretation environment result (.normalize scored)))
    (scoredInterpretation : Nonempty (Interpretation environment result scored))
    (mass : MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    {initialTarget : Kernel environment.space firstType.space}
    (initial : InitialSampler encode measurable initialTarget)
    (sampler : Interpretation environment (.product firstType .nnreal) initial.program)
    (law : ∀ parameter,
      ProperlyWeighted (initialTarget (encode parameter)) (⟦sampler⟧ (encode parameter)) ∧
        (⟦sampler⟧ (encode parameter)).AE fun draw => NNReal.le draw.2 (initial.bound parameter))
    (obligations : sequence.Obligations encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) initialTarget)
    (stages : StageBounds encode sequence)
    (size : (size : α → NNReal) ×' ∀ parameter sample,
      Dedekind.le (abs (integrand.eval base integrandPure (sample, encode parameter)))
        (size parameter).toReal)
    (expectation : ChurchExpectation (chosen model) integrand integrandPure) :
    ConsistentInProbability
      (fun count => ⟦(drawsInterpretation (count + 1) sampler).bind
        ((sequence.relabel (count + 1)).interpretation
          ((ChurchTargetSequence.obligations_relabel encode measurable
            (⟦chosen scoredInterpretation⟧.precomp encode measurable) (count + 1) sequence
            initialTarget).mpr obligations))⟧.precomp encode measurable)
      (fun count parameter table => (populationRatio (count + 1) integrand).eval base
        (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
        (table, encode parameter))
      (fun parameter => expectation.value (encode parameter)) := fun parameter => by
  have relabeled := fun count : Nat =>
    (ChurchTargetSequence.obligations_relabel encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) (count + 1) sequence
      initialTarget).mpr obligations
  have nonzero : NNReal.toReal (mass.mass parameter) ≠ Dedekind.zero := fun vanished =>
    mass.positive parameter (NNReal.ext (vanished.trans NNReal.toReal_zero.symm))
  have normalizedLaw := normalized_precomp encode measurable (chosen model)
    (chosen scoredInterpretation) mass parameter
  have integral : HasRealIntegral ((⟦chosen model⟧.precomp encode measurable) parameter)
      (fun sample => integrand.eval base integrandPure (sample, encode parameter))
      (expectation.value (encode parameter)) := expectation.integral (encode parameter)
  have unit : HasRealIntegral ((⟦chosen model⟧.precomp encode measurable) parameter)
      (fun _ => Dedekind.one) Dedekind.one :=
    HasRealIntegral.const ((chosen model).probability (encode parameter)) Dedekind.one
  rw [normalizedLaw] at integral unit
  have scaled := smul_hasRealIntegral _ _ (mass.mass parameter) integral
  have total := smul_hasRealIntegral _ _ (mass.mass parameter) unit
  rw [← mass.total parameter, Measure.smul_normalize] at scaled total
  have l2 : ∀ count, EmpiricalL2 (churchLanes (count + 1))
      ((⟦(drawsInterpretation (count + 1) sampler).bind
        ((sequence.relabel (count + 1)).interpretation (relabeled count))⟧.precomp encode
          measurable) parameter)
      ((⟦chosen scoredInterpretation⟧.precomp encode measurable) parameter)
      (stages.constant (fun parameter => NNReal.mul (initial.bound parameter)
        (initial.bound parameter)) initial.bound parameter) := fun count => by
    obtain ⟨properlyWeighted, bounded⟩ := law parameter
    have lanes := fun index =>
      draws_lane_law (count + 1) sampler index (encode parameter)
    have drawn := initial_l2 (lanes := churchLanes (count + 1))
      ((drawsInterpretation (count + 1) sampler).probability (encode parameter)) properlyWeighted
      bounded lanes
      (fun first second distinct =>
        draws_lane_pair (count + 1) sampler first second distinct (encode parameter))
    have run := sequential_l2 (measurable := measurable) parameter
      (sequence.relabel (count + 1)) (stages.relabel (count + 1)) (relabeled count)
      ((drawsInterpretation (count + 1) sampler).probability (encode parameter))
      (incoming := fun parameter => NNReal.mul (initial.bound parameter)
        (initial.bound parameter))
      (weight := initial.bound)
      (initial_weight_bounded (churchLanes (count + 1)) bounded lanes) drawn
    rw [StageBounds.constant_relabel] at run
    exact (congrArg (fun measure => EmpiricalL2 (churchLanes (count + 1)) measure _ _)
      ((Kernel.precomp_apply _ _ _ _).trans (Meaning.bind_apply _ _ _))).mpr run
  have converges := population_consistent (fun count => churchLanes (count + 1))
    (fun count => enumerate_length (count + 1)) l2 total
    (fun vanished => nonzero ((Dedekind.mul_one _).symm.trans vanished))
    (size.2 parameter) scaled
  have limit : Dedekind.div (Dedekind.mul (NNReal.toReal (mass.mass parameter))
      (expectation.value (encode parameter)))
      (Dedekind.mul (NNReal.toReal (mass.mass parameter)) Dedekind.one) =
      expectation.value (encode parameter) := by
    rw [Dedekind.mul_one, Dedekind.mul_comm, Dedekind.mul_div_assoc,
      Dedekind.div_eq_mul_inverse, Dedekind.mul_inverse_cancel nonzero, Dedekind.mul_one]
  rw [limit] at converges
  refine (congrArg (fun estimate => ConvergesInProbability _ estimate _)
    (funext fun count => funext fun table => populationRatio_eval (count + 1) integrandPure
      (weightedIntegrand_pure environment result integrandPure) (drawnWeight_pure result) _
      table (encode parameter))).mpr ?_
  exact converges

/-- The consistent answer the premises give. The exhibit is Church code at
every size: `N` runs of the sampler, the sequence relabeled to `N`, and the
population ratio. The interpretations and bounds only prove it. -/
@[macro_inline, trust_claim] def smcConsistentAnswer (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result 1 firstType lastType)
    (model : Nonempty (Interpretation environment result (.normalize scored)))
    (scoredInterpretation : Nonempty (Interpretation environment result scored))
    (mass : MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    {initialTarget : Kernel environment.space firstType.space}
    (initial : InitialSampler encode measurable initialTarget)
    (obligations : sequence.Obligations encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) initialTarget)
    (stages : StageBounds encode sequence)
    (size : (size : α → NNReal) ×' ∀ parameter sample,
      Dedekind.le (abs (integrand.eval base integrandPure (sample, encode parameter)))
        (size parameter).toReal)
    (evidence : ValueEvidence (FirstOrderContext.cons result environment) .real integrand)
    (expectation : ChurchExpectation (chosen model) integrand integrandPure) :
    ChurchConsistentAnswer source environment result encode measurable (.normalize scored)
      (fun count => populationType (count + 1) result) integrand integrandPure where
  exhibit :=
    ⟨fun count => sequentialProgram environment result (count + 1) (sequence.relabel (count + 1))
        (replicateProgram (count + 1) initial.program),
      fun count => ⟨populationRatio (count + 1) integrand,
        ⟨importanceSelfNormalized_pure (count + 1) environment result integrandPure,
          importanceSelfNormalized_measurable (environment := environment)
            (result := result) (count + 1) evidence.measurable⟩⟩⟩
  ledger := .nil
  holds := by
    obtain ⟨sampler, law⟩ := initial.law
    exact (Answer.ofView (familyView source environment result encode measurable)
      (lawFamilyDenotation source environment result encode measurable (chosen model))
      (Answer.ofGuarantee
      (anchor := realIntegralRequest (churchRealScalarFamily environment encode)
        fun parameter sample => integrand.eval base integrandPure (sample, encode parameter))
      (interface := churchEstimatorSequence source environment
        (fun count => populationType (count + 1) result) encode measurable)
      (g := consistentInProbability)
      (S := identitySubject _)
      (target := ⟦chosen model⟧.precomp encode measurable) rfl
      (exact := fun parameter => expectation.value (encode parameter))
      (candidate := ⟨fun count => ⟦(drawsInterpretation (count + 1) sampler).bind
          ((sequence.relabel (count + 1)).interpretation
            ((ChurchTargetSequence.obligations_relabel encode measurable
              (⟦chosen scoredInterpretation⟧.precomp encode measurable) (count + 1) sequence
              initialTarget).mpr obligations))⟧.precomp encode measurable,
        fun count parameter table => (populationRatio (count + 1) integrand).eval base
          (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
          (table, encode parameter)⟩)
      (fun parameter => expectation.integral (encode parameter))
      (smc_consistent source environment result encode measurable scored integrand integrandPure
        sequence model scoredInterpretation mass initial sampler law obligations stages size
        expectation)
      ⟨⟨fun count => sequentialProgram environment result (count + 1)
          (sequence.relabel (count + 1)) (replicateProgram (count + 1) initial.program),
        fun count => ⟨populationRatio (count + 1) integrand,
          ⟨importanceSelfNormalized_pure (count + 1) environment result integrandPure,
            importanceSelfNormalized_measurable (environment := environment)
            (result := result) (count + 1) evidence.measurable⟩⟩⟩,
        fun count => ⟨⟨(drawsInterpretation (count + 1) sampler).bind
            ((sequence.relabel (count + 1)).interpretation
              ((ChurchTargetSequence.obligations_relabel encode measurable
                (⟦chosen scoredInterpretation⟧.precomp encode measurable) (count + 1) sequence
                initialTarget).mpr obligations)), rfl⟩,
          fun _ _ => rfl⟩⟩)).holds

/-- `smcConsistentPlan`: a supplied target sequence, run from independent draws
of one bounded sampler, answers the consistent expectation request for the
normalized scored model with the population ratio. Its premises are
`sequentialTargetsPlan`'s, with the initial population replaced by an
`InitialSampler`, then the stages' increment bounds, a bound on the integrand,
the integrand's measurability and its expectation under the normalized model.
It adds no request. -/
@[trust_claim] def smcConsistentPlan (scored : context ⊢ Measure ty) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result 1 firstType lastType) :
    Refinement (ChurchConsistentAnswer source environment result encode measurable
      (.normalize scored) (fun count => populationType (count + 1) result) integrand
      integrandPure) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Kernel environment.space firstType.space)
    fun initialTarget =>
  Refinement.dependent (InitialSampler encode measurable initialTarget)
    fun initial =>
  Refinement.dependent (sequence.Obligations encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) initialTarget)
    fun obligations =>
  Refinement.dependent (StageBounds encode sequence)
    fun stages =>
  Refinement.dependent ((size : α → NNReal) ×' ∀ parameter sample,
      Dedekind.le (abs (integrand.eval base integrandPure (sample, encode parameter)))
        (size parameter).toReal)
    fun size =>
  Refinement.dependent (ValueEvidence (FirstOrderContext.cons result environment) .real
      integrand) fun evidence =>
  Refinement.dependent (ChurchExpectation (chosen model) integrand integrandPure)
    fun expectation =>
  Refinement.solved (smcConsistentAnswer source environment result encode measurable scored
    integrand integrandPure sequence model scoredInterpretation mass initial obligations stages
    size evidence expectation)

end Plan

end RePPL.Ag.Continuous
