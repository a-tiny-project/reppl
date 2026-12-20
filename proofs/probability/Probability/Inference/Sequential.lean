module

public import Probability.Inference.Population
public import Probability.Inference.Reciprocal
public import Probability.Measure.Kernel.Composition.Transport
public import Probability.Measure.Integral.Density.Ratio
public import Probability.Measure.Integral.Density.AlmostEverywhere
public import Probability.Measure.Decomposition.ZeroInfinity.Density
public import Probability.Measure.Integral.Lebesgue.Zero
public import Probability.Measure.Kernel.RadonNikodym.StandardBorel
open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! Sequential extension of properly weighted draws.

A step moves a source measure `μ` on one space to a target `μ'` on another. It
draws `y` from a proposal kernel `q(x, ·)` and multiplies the weight by an
increment `ω(x, y)`. The step is sound when
`∫ μ(dx) ∫ q(x, dy) ω(x, y) f(y) = ∫ f dμ'` for every nonnegative measurable
`f` (`SeqRN`). That is the same statement as `μ'` being `μ` bound through the
barycenters of the weighted proposal (`seq_rn_iff_bind`). So a step extends a
properly weighted draw (`weighted_extend`), extends it with an unbiased estimate
of the increment (`weighted_extend_estimated`), and moves an invariant
population (`step_invariant_of_seq_rn`). A step can only reach targets that the
proposal charges (`seq_rn_absolutely_continuous`).

A step with stochastic factors draws an auxiliary value `u` with a weight `r`
from a pair kernel, multiplies by a numerator estimate `e` read at the input and
`u` (never at `r`), and returns `G(x, u)` with weight `r · e` (`smcStepKernel`).
Its barycenter is the pair's, weighted by the numerator's mean and pushed
through `G` (`barycenterKernel_smcStep`), so it extends a properly weighted draw
under `SeqRN`'s integral form (`weighted_smcStep`). The increment kernels above
are its instances: the estimated one at a unit-weight proposal draw
(`estimatedIncrementKernel_smcStep`), and the exact one at a Dirac estimate
(`incrementKernel_estimated`).

A proposal with density `q` against a reference, and a target with density `p`
against the same reference, give a step with increment `p/q`
(`seq_rn_of_densityRatio`).

An SMCP3 step draws `u` from a forward kernel `Q(x, ·)`, applies a measurable
map `(y, v) = F(x, u)`, and weighs the result by a density `ρ(y, v)`. It is
sound when `μ' ⊗ L = ρ · F∗(μ ⊗ Q)` for a Markov reverse kernel `L`. The step
is then a `SeqRN` step onto the extended target `μ' ⊗ L`
(`seq_rn_of_extended_density`), and forgetting `v` gives `μ'`
(`smcp3_weighted`, `step_invariant_of_smcp3`). The equation needs the reverse
law to be zero-infinity absolutely continuous against the forward law
(`SMCStepSupport`, `smcStep_support_of_answer`).

A supplied target sequence chains invariant population steps across step
spaces that may all differ (`TargetSequence`). Running it keeps invariance from
the first target to the last (`target_sequence_invariant`), and mapping the last
step's values returns invariance for the output measure
(`sequential_targets_sound`). -/

namespace Probability.Inference

open Probability.Real Probability.Measure

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

public section

/-! ### The sequential equation -/

/-- SeqRN: `∫ μ(dx) ∫ q(x, dy) ω(x, y) f(y) = ∫ f dμ'` for every nonnegative
measurable `f`. -/
@[expose] def SeqRN {space : Space α} {result : Space β} (source : Measure space)
    (target : Measure result) (proposal : Kernel space result)
    (increment : α × β → NNReal) : Prop :=
  ∀ function : β → ENNReal, ENNRealMeasurable result function →
    lintegral source (fun input => lintegral (proposal input) (fun value =>
      ENNReal.mul (ENNReal.finite (increment (input, value))) (function value))) =
      lintegral target function

/-- The proposal's draw, paired with the increment. -/
theorem increment_pair_measurable {space : Space α} {result : Space β}
    {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment) :
    MeasurableMap (Space.product space result) (Space.product result nonnegativeBorel)
      (fun pair => (pair.2, increment pair)) :=
  Space.pair_measurable (Space.second_measurable space result) incrementMeasurable

/-- The proposal's draw at one input, paired with the increment. -/
theorem increment_value_measurable {space : Space α} {result : Space β}
    {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (input : α) :
    MeasurableMap result (Space.product result nonnegativeBorel)
      (fun value => (value, increment (input, value))) :=
  MeasurableMap.comp (increment_pair_measurable incrementMeasurable)
    (Kernel.pair_left_measurable input)

/-- Draw from the proposal and carry the increment as the weight. -/
@[expose] noncomputable def incrementKernel {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (increment : α × β → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment) :
    Kernel space (Space.product result nonnegativeBorel) :=
  (proposal.attach proposalFinite).map (fun pair => (pair.2, increment pair))
    (increment_pair_measurable incrementMeasurable)

theorem incrementKernel_apply {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (increment : α × β → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (input : α) :
    incrementKernel proposal proposalFinite increment incrementMeasurable input =
      (proposal input).map (fun value => (value, increment (input, value)))
        (increment_value_measurable incrementMeasurable input) := by
  rw [incrementKernel, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]
  exact increment_pair_measurable incrementMeasurable

/-- The increment kernel is s-finite when the proposal is. -/
@[expose] noncomputable def incrementKernelFinite {space : Space α} {result : Space β}
    {proposal : Kernel space result} (proposalFinite : Kernel.IsSFinite proposal)
    {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment) :
    Kernel.IsSFinite (incrementKernel proposal proposalFinite increment incrementMeasurable) :=
  (Kernel.IsSFinite.attach proposalFinite).map _ (increment_pair_measurable incrementMeasurable)

theorem incrementKernel_markov {space : Space α} {result : Space β}
    {proposal : Kernel space result} (markov : ∀ input, Measure.IsProbability (proposal input))
    (proposalFinite : Kernel.IsSFinite proposal) {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (input : α) :
    Measure.IsProbability
      (incrementKernel proposal proposalFinite increment incrementMeasurable input) := by
  rw [incrementKernel_apply]
  exact (markov input).map _ _

/-- The barycenter of the increment kernel weighs the proposal by the increment. -/
theorem lintegral_barycenter_increment {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (increment : α × β → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (input : α) {function : β → ENNReal} (measurable : ENNRealMeasurable result function) :
    lintegral (barycenterKernel
        (incrementKernel proposal proposalFinite increment incrementMeasurable) input) function =
      lintegral (proposal input) (fun value =>
        ENNReal.mul (ENNReal.finite (increment (input, value))) (function value)) := by
  rw [barycenterKernel_apply, lintegral_barycenter _ measurable, incrementKernel_apply,
    lintegral_map _ _ _ (weighted_integrand_measurable measurable)]
  rfl

/-- SeqRN says exactly that the target is the source bound through the
increment kernel's barycenters. -/
theorem seq_rn_iff_bind {space : Space α} {result : Space β} {source : Measure space}
    {target : Measure result} {proposal : Kernel space result}
    (proposalFinite : Kernel.IsSFinite proposal) {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment) :
    SeqRN source target proposal increment ↔
      source.bind (barycenterKernel
        (incrementKernel proposal proposalFinite increment incrementMeasurable)) = target := by
  constructor
  · intro rn
    refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
    rw [Measure.lintegral_bind _ _ measurable, ← rn function measurable]
    apply lintegral_congr
    intro input
    exact lintegral_barycenter_increment proposal proposalFinite increment incrementMeasurable
      input measurable
  · intro bound function measurable
    rw [← bound, Measure.lintegral_bind _ _ measurable]
    apply lintegral_congr
    intro input
    exact (lintegral_barycenter_increment proposal proposalFinite increment incrementMeasurable
      input measurable).symm

/-! ### Steps with stochastic factors -/

/-- The input and the auxiliary draw, read off the attached weighted pair. -/
theorem smcStep_point_measurable (space : Space α) (extra : Space δ) :
    MeasurableMap (Space.product space (Space.product extra nonnegativeBorel))
      (Space.product space extra) (fun draw => (draw.1, draw.2.1)) :=
  Space.pair_measurable (Space.first_measurable space _)
    (MeasurableMap.comp (Space.first_measurable extra nonnegativeBorel)
      (Space.second_measurable space _))

/-- The transformed value, with the pair's weight times the numerator's
estimate. -/
theorem smcStep_result_measurable {space : Space α} {extra : Space δ} {result : Space β}
    {transform : α × δ → β}
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform) :
    MeasurableMap
      (Space.product (Space.product space (Space.product extra nonnegativeBorel)) nonnegativeBorel)
      (Space.product result nonnegativeBorel)
      (fun draw => (transform (draw.1.1, draw.1.2.1), NNReal.mul draw.1.2.2 draw.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp transformMeasurable
      (MeasurableMap.comp (smcStep_point_measurable space extra)
        (Space.first_measurable _ nonnegativeBorel)))
    (weight_mul_measurable
      (MeasurableMap.comp (Space.second_measurable extra nonnegativeBorel)
        (MeasurableMap.comp (Space.second_measurable space _)
          (Space.first_measurable _ nonnegativeBorel)))
      (Space.second_measurable _ nonnegativeBorel))

/-- A step: draw an auxiliary value `u` with a weight `r` from `pair`, draw a
numerator estimate `e` at the input and `u`, and return `G(x, u)` with weight
`r · e`. The numerator reads `u` and never `r`. -/
@[expose] noncomputable def smcStepKernel {space : Space α} {extra : Space δ} {result : Space β}
    (pair : Kernel space (Space.product extra nonnegativeBorel)) (pairFinite : Kernel.IsSFinite pair)
    (numerator : Kernel (Space.product space extra) nonnegativeBorel)
    (numeratorFinite : Kernel.IsSFinite numerator)
    (transform : α × δ → β)
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform) :
    Kernel space (Space.product result nonnegativeBorel) :=
  (pair.attach pairFinite).comp
    (((numerator.precomp (fun draw => (draw.1, draw.2.1)) (smcStep_point_measurable space extra)).attach
        (numeratorFinite.precomp _ (smcStep_point_measurable space extra))).map
      (fun draw => (transform (draw.1.1, draw.1.2.1), NNReal.mul draw.1.2.2 draw.2))
      (smcStep_result_measurable transformMeasurable))

@[expose] noncomputable def smcStepKernelFinite {space : Space α} {extra : Space δ}
    {result : Space β} {pair : Kernel space (Space.product extra nonnegativeBorel)}
    (pairFinite : Kernel.IsSFinite pair) {numerator : Kernel (Space.product space extra) nonnegativeBorel}
    (numeratorFinite : Kernel.IsSFinite numerator) {transform : α × δ → β}
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform) :
    Kernel.IsSFinite
      (smcStepKernel pair pairFinite numerator numeratorFinite transform transformMeasurable) :=
  (Kernel.IsSFinite.attach pairFinite).comp
    ((Kernel.IsSFinite.attach (numeratorFinite.precomp _ (smcStep_point_measurable space extra))).map
      _ (smcStep_result_measurable transformMeasurable))

/-- Integrating against a step draws the pair, then the numerator at the
auxiliary draw. -/
theorem smcStepKernel_apply {space : Space α} {extra : Space δ} {result : Space β}
    (pair : Kernel space (Space.product extra nonnegativeBorel)) (pairFinite : Kernel.IsSFinite pair)
    (numerator : Kernel (Space.product space extra) nonnegativeBorel)
    (numeratorFinite : Kernel.IsSFinite numerator)
    (transform : α × δ → β)
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform)
    (input : α) {function : β × NNReal → ENNReal}
    (measurable : ENNRealMeasurable (Space.product result nonnegativeBorel) function) :
    lintegral (smcStepKernel pair pairFinite numerator numeratorFinite transform transformMeasurable
        input) function =
      lintegral (pair input) (fun draw => lintegral (numerator (input, draw.1)) (fun estimate =>
        function (transform (input, draw.1), NNReal.mul draw.2 estimate))) := by
  rw [smcStepKernel, Kernel.lintegral_comp _ _ _ measurable, Kernel.attach_apply,
    lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable)]
  apply lintegral_congr
  intro draw
  rw [Kernel.map_apply, Kernel.attach_apply, Kernel.precomp_apply,
    Measure.map_comp _ _ _ _ (smcStep_result_measurable transformMeasurable),
    lintegral_map _ _ _ measurable]
  exact smcStep_result_measurable transformMeasurable

/-- A step of a Markov pair and a Markov numerator is Markov. -/
theorem smcStepKernel_markov {space : Space α} {extra : Space δ} {result : Space β}
    {pair : Kernel space (Space.product extra nonnegativeBorel)}
    (pairMarkov : ∀ input, Measure.IsProbability (pair input)) (pairFinite : Kernel.IsSFinite pair)
    {numerator : Kernel (Space.product space extra) nonnegativeBorel}
    (numeratorMarkov : ∀ point, Measure.IsProbability (numerator point))
    (numeratorFinite : Kernel.IsSFinite numerator) {transform : α × δ → β}
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform)
    (input : α) :
    Measure.IsProbability
      (smcStepKernel pair pairFinite numerator numeratorFinite transform transformMeasurable
        input) := by
  rw [smcStepKernel, Kernel.comp_apply]
  refine ((pairMarkov input).map _ (Kernel.pair_left_measurable input)).bind _ fun draw => ?_
  rw [Kernel.map_apply, Kernel.attach_apply, Kernel.precomp_apply,
    Measure.map_comp _ _ _ _ (smcStep_result_measurable transformMeasurable)]
  · exact (numeratorMarkov _).map _ _
  · exact smcStep_result_measurable transformMeasurable

/-- A step's barycenter at `x` is the pair's barycenter at `x`, weighted by the
numerator's mean `ω(x, ·)` and pushed through `G(x, ·)`. -/
theorem barycenterKernel_smcStep {space : Space α} {extra : Space δ} {result : Space β}
    (pair : Kernel space (Space.product extra nonnegativeBorel)) (pairFinite : Kernel.IsSFinite pair)
    {mean : α × δ → ENNReal} {numerator : Kernel (Space.product space extra) nonnegativeBorel}
    (numeratorFinite : Kernel.IsSFinite numerator) (unbiased : UnbiasedEstimate mean numerator)
    {transform : α × δ → β}
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform)
    (input : α) {function : β → ENNReal} (measurable : ENNRealMeasurable result function) :
    lintegral (barycenterKernel (smcStepKernel pair pairFinite numerator numeratorFinite transform
        transformMeasurable) input) function =
      lintegral (barycenterKernel pair input)
        (fun value => ENNReal.mul (mean (input, value)) (function (transform (input, value)))) := by
  have weighted := ENNRealMeasurable.mul
    (unbiased.mean_measurable.comp (Kernel.pair_left_measurable input))
    (measurable.comp (MeasurableMap.comp transformMeasurable (Kernel.pair_left_measurable input)))
  rw [barycenterKernel_apply, lintegral_barycenter _ measurable,
    smcStepKernel_apply _ _ _ _ _ _ _ (weighted_integrand_measurable measurable),
    barycenterKernel_apply, lintegral_barycenter _ weighted]
  apply lintegral_congr
  intro draw
  -- ∫ (r · e) f(G) d(numerator) = r · ω · f(G), by the estimate's mean.
  have scaled := lintegral_smul (numerator (input, draw.1))
    (ENNReal.mul (ENNReal.finite draw.2) (function (transform (input, draw.1))))
    (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))
  rw [unbiased.mean_eq (input, draw.1)] at scaled
  show lintegral (numerator (input, draw.1)) (fun estimate =>
      ENNReal.mul (ENNReal.finite (NNReal.mul draw.2 estimate))
        (function (transform (input, draw.1)))) =
    ENNReal.mul (ENNReal.finite draw.2)
      (ENNReal.mul (mean (input, draw.1)) (function (transform (input, draw.1))))
  rw [ENNReal.mul_comm (mean _), ← ENNReal.mul_assoc, ← scaled]
  apply lintegral_congr
  intro estimate
  rw [← ENNReal.finite_mul_finite, ENNReal.mul_assoc, ENNReal.mul_assoc,
    ENNReal.mul_comm (ENNReal.finite estimate)]

/-- Reweighting reads only the step's fibers, not its s-finite presentation. -/
theorem reweight_congr {source : Space γ} {result : Space β}
    {step other : Kernel source (Space.product result nonnegativeBorel)}
    (stepFinite : Kernel.IsSFinite step) (otherFinite : Kernel.IsSFinite other)
    (equal : step = other) :
    reweight step stepFinite = reweight other otherFinite := by
  subst equal
  apply Kernel.ext
  intro draw
  rw [reweight_apply, reweight_apply]

/-- A step extends a properly weighted draw. `moves` is `SeqRN`'s integral
form, with the increment read as the numerator's mean at the auxiliary draw and
the value as that draw's transform: at a unit-weight pair and transform
`Prod.snd`, it is `SeqRN` itself. -/
theorem weighted_smcStep {space : Space α} {extra : Space δ} {result : Space β}
    {source : Measure space} {target : Measure result}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    {pair : Kernel space (Space.product extra nonnegativeBorel)}
    {mean : α × δ → ENNReal} {numerator : Kernel (Space.product space extra) nonnegativeBorel}
    {transform : α × δ → β}
    (pairMarkov : ∀ input, Measure.IsProbability (pair input))
    (pairFinite : Kernel.IsSFinite pair) (numeratorFinite : Kernel.IsSFinite numerator)
    (unbiased : UnbiasedEstimate mean numerator)
    (transformMeasurable : MeasurableMap (Space.product space extra) result transform)
    (moves : ∀ function : β → ENNReal, ENNRealMeasurable result function →
      lintegral source (fun input => lintegral (barycenterKernel pair input) (fun value =>
        ENNReal.mul (mean (input, value)) (function (transform (input, value))))) =
        lintegral target function)
    (properlyWeighted : ProperlyWeighted source weighted) :
    ProperlyWeighted target (weighted.bind (reweight
      (smcStepKernel pair pairFinite numerator numeratorFinite transform transformMeasurable)
      (smcStepKernelFinite pairFinite numeratorFinite transformMeasurable))) := by
  have bound := weighted_bind
    (smcStepKernel_markov pairMarkov pairFinite unbiased.probability numeratorFinite
      transformMeasurable)
    (smcStepKernelFinite pairFinite numeratorFinite transformMeasurable) properlyWeighted
  have barycenters : source.bind (barycenterKernel
      (smcStepKernel pair pairFinite numerator numeratorFinite transform transformMeasurable)) =
      target := by
    refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
    rw [Measure.lintegral_bind _ _ measurable, ← moves function measurable]
    apply lintegral_congr
    intro input
    exact barycenterKernel_smcStep pair pairFinite numeratorFinite unbiased transformMeasurable
      input measurable
  rw [barycenters] at bound
  exact bound

/-! ### Extending properly weighted draws -/

/-- The attached draw with its estimate, as a weighted draw of the value. -/
theorem estimated_value_measurable (space : Space α) (result : Space β) :
    MeasurableMap (Space.product (Space.product space result) nonnegativeBorel)
      (Space.product result nonnegativeBorel) (fun draw => (draw.1.2, draw.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Space.second_measurable space result)
      (Space.first_measurable _ nonnegativeBorel))
    (Space.second_measurable _ nonnegativeBorel)

/-- Draw from the proposal, then draw an estimate of the increment at the pair,
and carry the estimate as the weight. -/
@[expose] noncomputable def estimatedIncrementKernel {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (estimate : Kernel (Space.product space result) nonnegativeBorel)
    (estimateFinite : Kernel.IsSFinite estimate) :
    Kernel space (Space.product result nonnegativeBorel) :=
  (proposal.attach proposalFinite).comp
    ((estimate.attach estimateFinite).map (fun draw => (draw.1.2, draw.2))
      (estimated_value_measurable space result))

@[expose] noncomputable def estimatedIncrementKernelFinite {space : Space α} {result : Space β}
    {proposal : Kernel space result} (proposalFinite : Kernel.IsSFinite proposal)
    {estimate : Kernel (Space.product space result) nonnegativeBorel}
    (estimateFinite : Kernel.IsSFinite estimate) :
    Kernel.IsSFinite (estimatedIncrementKernel proposal proposalFinite estimate estimateFinite) :=
  (Kernel.IsSFinite.attach proposalFinite).comp
    ((Kernel.IsSFinite.attach estimateFinite).map _ (estimated_value_measurable space result))

/-- The estimated increment kernel is the step of a unit-weight proposal draw,
the estimate as its numerator, and the drawn value as its result. -/
theorem estimatedIncrementKernel_smcStep {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (estimate : Kernel (Space.product space result) nonnegativeBorel)
    (estimateFinite : Kernel.IsSFinite estimate) :
    estimatedIncrementKernel proposal proposalFinite estimate estimateFinite =
      smcStepKernel (unitWeight proposal) (unitWeightFinite proposalFinite) estimate estimateFinite
        Prod.snd (Space.second_measurable space result) := by
  have attached : (unitWeight proposal).attach (unitWeightFinite proposalFinite) =
      (proposal.attach proposalFinite).map (fun pair => (pair.1, (pair.2, NNReal.one)))
        (Space.pair_measurable (Space.first_measurable space result)
          (MeasurableMap.comp (unit_weight_measurable result)
            (Space.second_measurable space result))) := by
    apply Kernel.ext
    intro input
    rw [Kernel.attach_apply, unitWeight_apply, Measure.map_comp, Kernel.map_apply,
      Kernel.attach_apply, Measure.map_comp]
  rw [smcStepKernel, attached, Kernel.map_comp, estimatedIncrementKernel]
  congr 1
  apply Kernel.ext
  intro pair
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  show lintegral (((estimate pair).map (fun value => (pair, value)) _).map _
      (estimated_value_measurable space result)) function =
    lintegral (((estimate (pair.1, pair.2)).map
      (fun value => ((pair.1, (pair.2, NNReal.one)), value)) _).map _
      (smcStep_result_measurable (Space.second_measurable space result))) function
  rw [Measure.map_comp _ _ _ _ (estimated_value_measurable space result),
    Measure.map_comp _ _ _ _ (smcStep_result_measurable (Space.second_measurable space result)),
    lintegral_map _ _ _ measurable, lintegral_map _ _ _ measurable]
  apply lintegral_congr
  intro weight
  show function (pair.2, weight) = function (pair.2, NNReal.mul NNReal.one weight)
  rw [NNReal.one_mul]

/-- An unbiased increment estimate has the exact increment kernel's barycenters. -/
theorem barycenterKernel_estimated {space : Space α} {result : Space β}
    {proposal : Kernel space result} (proposalFinite : Kernel.IsSFinite proposal)
    {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    {estimate : Kernel (Space.product space result) nonnegativeBorel}
    (estimateFinite : Kernel.IsSFinite estimate)
    (unbiased : UnbiasedEstimate (fun pair => ENNReal.finite (increment pair)) estimate) :
    barycenterKernel (estimatedIncrementKernel proposal proposalFinite estimate estimateFinite) =
      barycenterKernel (incrementKernel proposal proposalFinite increment incrementMeasurable) := by
  apply Kernel.ext
  intro input
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [estimatedIncrementKernel_smcStep, lintegral_barycenter_increment _ _ _ _ _ measurable,
    barycenterKernel_smcStep _ _ estimateFinite unbiased _ input measurable,
    barycenterKernel_unitWeight]

/-- A SeqRN step whose increment is drawn as an unbiased estimate extends a
properly weighted draw. The increment need not be computable, only its estimate.
-/
theorem weighted_extend_estimated {space : Space α} {result : Space β}
    {source : Measure space} {target : Measure result}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    {proposal : Kernel space result} {increment : α × β → NNReal}
    {estimate : Kernel (Space.product space result) nonnegativeBorel}
    (markov : ∀ input, Measure.IsProbability (proposal input))
    (proposalFinite : Kernel.IsSFinite proposal) (estimateFinite : Kernel.IsSFinite estimate)
    (unbiased : UnbiasedEstimate (fun pair => ENNReal.finite (increment pair)) estimate)
    (rn : SeqRN source target proposal increment) (properlyWeighted : ProperlyWeighted source weighted) :
    ProperlyWeighted target (weighted.bind (reweight
      (estimatedIncrementKernel proposal proposalFinite estimate estimateFinite)
      (estimatedIncrementKernelFinite proposalFinite estimateFinite))) := by
  have weightedStep := weighted_smcStep (unitWeight_markov markov) (unitWeightFinite proposalFinite)
    estimateFinite unbiased (Space.second_measurable space result) (fun function measurable => by
      rw [barycenterKernel_unitWeight]
      exact rn function measurable) properlyWeighted
  rw [reweight_congr _ _ (estimatedIncrementKernel_smcStep proposal proposalFinite estimate
    estimateFinite)]
  exact weightedStep

/-- The exact increment kernel is the estimated one at the Dirac estimate of the
increment. -/
theorem incrementKernel_estimated {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (increment : α × β → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment) :
    incrementKernel proposal proposalFinite increment incrementMeasurable =
      estimatedIncrementKernel proposal proposalFinite
        (Kernel.deterministic increment incrementMeasurable)
        (Kernel.IsSFinite.deterministic increment incrementMeasurable) := by
  apply Kernel.ext
  intro input
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [incrementKernel_apply, lintegral_map _ _ _ measurable, estimatedIncrementKernel,
    Kernel.lintegral_comp _ _ _ measurable, Kernel.attach_apply,
    lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable)]
  apply lintegral_congr
  intro value
  rw [Kernel.map_apply, Kernel.attach_apply, Measure.map_comp, lintegral_map _ _ _ measurable,
    Kernel.deterministic_apply]
  exact (lintegral_dirac nonnegativeBorel _ (measurable.comp (Kernel.pair_left_measurable value))).symm

/-- A SeqRN step extends a properly weighted draw: draw from the proposal and
multiply the weight by the increment. -/
theorem weighted_extend {space : Space α} {result : Space β} {source : Measure space}
    {target : Measure result} {weighted : Measure (Space.product space nonnegativeBorel)}
    {proposal : Kernel space result} {increment : α × β → NNReal}
    (markov : ∀ input, Measure.IsProbability (proposal input))
    (proposalFinite : Kernel.IsSFinite proposal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (rn : SeqRN source target proposal increment) (properlyWeighted : ProperlyWeighted source weighted) :
    ProperlyWeighted target (weighted.bind (reweight
      (incrementKernel proposal proposalFinite increment incrementMeasurable)
      (incrementKernelFinite proposalFinite incrementMeasurable))) := by
  have estimated := weighted_extend_estimated markov proposalFinite
    (Kernel.IsSFinite.deterministic increment incrementMeasurable)
    (unbiased_deterministic incrementMeasurable) rn properlyWeighted
  rw [reweight_congr _ _ (incrementKernel_estimated proposal proposalFinite increment
    incrementMeasurable)]
  exact estimated

/-- A SeqRN step moves an invariant population: continue every lane by the
increment kernel, with the lane marginals the step's law must have. -/
theorem step_invariant_of_seq_rn {ι : Type} {lanes : Lanes ι} {space : Space α}
    {result : Space β} {source : Measure space} {target : Measure result}
    {proposal : Kernel space result} {increment : α × β → NNReal}
    {step : Kernel (populationSpace ι space) (populationSpace ι result)}
    (proposalFinite : Kernel.IsSFinite proposal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (rn : SeqRN source target proposal increment)
    (stepMarkov : ∀ draws, Measure.IsProbability (step draws))
    (marginals : LaneMarginals step (reweight
      (incrementKernel proposal proposalFinite increment incrementMeasurable)
      (incrementKernelFinite proposalFinite incrementMeasurable))) :
    StepInvariant lanes lanes source target step := by
  have propagated := empirical_propagate (lanes := lanes) (source := source) stepMarkov marginals
  rw [(seq_rn_iff_bind proposalFinite incrementMeasurable).mp rn] at propagated
  exact propagated

/-- The barycenters of the increment kernel are the proposal reweighted by the
increment. -/
theorem barycenterKernel_increment {space : Space α} {result : Space β}
    (proposal : Kernel space result) (proposalFinite : Kernel.IsSFinite proposal)
    (increment : α × β → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (input : α) :
    barycenterKernel (incrementKernel proposal proposalFinite increment incrementMeasurable)
        input =
      (proposal input).withDensity
        (fun value => ENNReal.finite (increment (input, value))) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_barycenter_increment _ _ _ _ _ measurable,
    lintegral_withDensity _
      (finite_weight_measurable (MeasurableMap.comp incrementMeasurable
        (Kernel.pair_left_measurable input))) measurable]

/-- A SeqRN target is absolutely continuous against the source bound through the
proposal. A step cannot put mass where the proposal puts none. -/
theorem seq_rn_absolutely_continuous {space : Space α} {result : Space β}
    {source : Measure space} {target : Measure result} {proposal : Kernel space result}
    (proposalFinite : Kernel.IsSFinite proposal) {increment : α × β → NNReal}
    (incrementMeasurable : MeasurableMap (Space.product space result) nonnegativeBorel increment)
    (rn : SeqRN source target proposal increment) :
    Measure.AbsolutelyContinuous target (source.bind proposal) := by
  intro set setMeasurable null
  rw [← (seq_rn_iff_bind proposalFinite incrementMeasurable).mp rn,
    Measure.bind_apply _ _ setMeasurable]
  rw [Measure.bind_apply _ _ setMeasurable] at null
  -- `null` says ∫ proposal x A = 0, so proposal x A = 0 for source-a.e. x, and at
  -- every such x the reweighted proposal also gives A zero mass.
  have almost := (lintegral_eq_zero_iff (proposal.measurable setMeasurable)).mp null
  refine lintegral_eq_zero_of_ae_zero (almost.mono fun input zero => ?_)
  dsimp only at zero ⊢
  rw [barycenterKernel_increment]
  exact Measure.absolutelyContinuous_withDensity _ _ setMeasurable zero

/-! ### Proposals with a density ratio -/

/-- A proposal with density `q` against a reference, and a target with density
`p` against the same reference, give a SeqRN step whose increment is `p/q`.
The target must vanish where the proposal density does, and the proposal must
have finite mass at every input. -/
theorem seq_rn_of_densityRatio {space : Space α} {result : Space β}
    {source : Measure space} {target : Measure result}
    {proposal reference : Kernel space result} {p q : α → β → ENNReal}
    (numeratorMeasurable : ∀ input, ENNRealMeasurable result (p input))
    (denominatorMeasurable : ∀ input, ENNRealMeasurable result (q input))
    (proposalDensity : ∀ input, Measure.IsDensity (proposal input) (reference input) (q input))
    (proposalFinite : ∀ input, proposal input Set.univ ≠ ENNReal.top)
    (finite : ∀ input value, p input value ≠ ENNReal.top)
    (support : ∀ input, (reference input)
      (fun value => q input value = ENNReal.zero ∧ p input value ≠ ENNReal.zero) = ENNReal.zero)
    (target_eq : ∀ function : β → ENNReal, ENNRealMeasurable result function →
      lintegral target function = lintegral source (fun input =>
        lintegral (reference input) (fun value => ENNReal.mul (p input value) (function value)))) :
    SeqRN source target proposal
      (fun pair => densityRatio (p pair.1) (q pair.1) pair.2) := by
  intro function measurable
  rw [target_eq function measurable]
  apply lintegral_congr
  intro input
  have ratio := isDensity_densityRatio (numeratorMeasurable input) (denominatorMeasurable input)
    (Measure.isDensity_withDensity (reference input) (p input)) (proposalDensity input)
    (proposalFinite input) (finite input) (support input)
  -- ∫ proposal (ratio · f) = ∫ (proposal.withDensity ratio) f = ∫ (reference.withDensity p) f.
  rw [← lintegral_withDensity _
      (densityRatio_measurable (numeratorMeasurable input) (denominatorMeasurable input))
      measurable,
    ← ratio.eq_withDensity,
    lintegral_withDensity _ (numeratorMeasurable input) measurable]

/-! ### SMCP3 steps -/

/-- Draw `u ~ Q(x)` and return `F(x, u)`. -/
@[expose] noncomputable def smcp3Proposal {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    (forward : Kernel space auxiliary) (forwardFinite : Kernel.IsSFinite forward)
    (transform : α × γ → β × δ)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform) :
    Kernel space (Space.product result reverseSpace) :=
  (forward.attach forwardFinite).map transform transformMeasurable

theorem smcp3Proposal_apply {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    (forward : Kernel space auxiliary) (forwardFinite : Kernel.IsSFinite forward)
    (transform : α × γ → β × δ)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform) (input : α) :
    smcp3Proposal forward forwardFinite transform transformMeasurable input =
      (forward input).map (fun draw => transform (input, draw))
        (MeasurableMap.comp transformMeasurable (Kernel.pair_left_measurable input)) := by
  rw [smcp3Proposal, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]

@[expose] noncomputable def smcp3ProposalFinite {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    {forward : Kernel space auxiliary} (forwardFinite : Kernel.IsSFinite forward)
    {transform : α × γ → β × δ}
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform) :
    Kernel.IsSFinite (smcp3Proposal forward forwardFinite transform transformMeasurable) :=
  (Kernel.IsSFinite.attach forwardFinite).map _ transformMeasurable

theorem smcp3Proposal_markov {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ} {forward : Kernel space auxiliary}
    (forwardMarkov : ∀ input, Measure.IsProbability (forward input))
    (forwardFinite : Kernel.IsSFinite forward) {transform : α × γ → β × δ}
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform) (input : α) :
    Measure.IsProbability (smcp3Proposal forward forwardFinite transform transformMeasurable input) := by
  rw [smcp3Proposal_apply]
  exact (forwardMarkov input).map _ _

/-- The step density, read as an increment of the source value and the
extended draw. It ignores the source value. -/
theorem smcStep_density_measurable {space : Space α} {result : Space β} {reverseSpace : Space δ}
    {density : β × δ → NNReal}
    (densityMeasurable : MeasurableMap (Space.product result reverseSpace) nonnegativeBorel density) :
    MeasurableMap (Space.product space (Space.product result reverseSpace)) nonnegativeBorel
      (fun pair => density pair.2) :=
  MeasurableMap.comp densityMeasurable (Space.second_measurable _ _)

/-- An SMCP3 step whose density answers the extended equation
`μ' ⊗ L = ρ · F∗(μ ⊗ Q)` is a SeqRN step onto the extended target. -/
theorem seq_rn_of_extended_density {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    {source : Measure space} {target : Measure result}
    {forward : Kernel space auxiliary} {reverse : Kernel result reverseSpace}
    {transform : α × γ → β × δ} {density : β × δ → NNReal}
    (forwardFinite : Kernel.IsSFinite forward) (reverseFinite : Kernel.IsSFinite reverse)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform)
    (densityMeasurable : MeasurableMap (Space.product result reverseSpace) nonnegativeBorel density)
    (answer : target.semiproduct reverse reverseFinite =
      ((source.semiproduct forward forwardFinite).map transform transformMeasurable).withDensity
        (fun pair => ENNReal.finite (density pair))) :
    SeqRN source (target.semiproduct reverse reverseFinite)
      (smcp3Proposal forward forwardFinite transform transformMeasurable)
      (fun pair => density pair.2) := by
  intro function measurable
  have weightedIntegrand := ENNRealMeasurable.mul (finite_weight_measurable densityMeasurable)
    measurable
  rw [answer, lintegral_withDensity _ (finite_weight_measurable densityMeasurable) measurable,
    lintegral_map _ _ _ weightedIntegrand,
    lintegral_semiproduct _ _ _ (weightedIntegrand.comp transformMeasurable)]
  apply lintegral_congr
  intro input
  rw [smcp3Proposal_apply, lintegral_map _ _ _ weightedIntegrand]

/-- Forgetting the second coordinate of a semiproduct with a Markov kernel gives
the first measure. -/
theorem semiproduct_map_fst {source : Space γ} {result : Space β} (measure : Measure source)
    {kernel : Kernel source result} (kernelFinite : Kernel.IsSFinite kernel)
    (markov : ∀ input, Measure.IsProbability (kernel input)) :
    (measure.semiproduct kernel kernelFinite).map Prod.fst (Space.first_measurable source result) =
      measure := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_map _ _ _ measurable,
    lintegral_semiproduct _ _ _ (measurable.comp (Space.first_measurable source result))]
  apply lintegral_congr
  intro input
  show lintegral (kernel input) (fun _ => function input) = function input
  rw [lintegral_const, (markov input).univ_eq_one, ENNReal.mul_one]

/-- One SMCP3 step on a weighted draw: `u ~ Q(x)`, `(y, v) = F(x, u)`, and
return `y` with weight `w · ρ(y, v)`. -/
@[expose] noncomputable def smcp3Step {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    (forward : Kernel space auxiliary) (forwardFinite : Kernel.IsSFinite forward)
    (transform : α × γ → β × δ)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform)
    (density : β × δ → NNReal)
    (densityMeasurable : MeasurableMap (Space.product result reverseSpace) nonnegativeBorel density) :
    Kernel (Space.product space nonnegativeBorel) (Space.product result nonnegativeBorel) :=
  (reweight (incrementKernel (smcp3Proposal forward forwardFinite transform transformMeasurable)
      (smcp3ProposalFinite forwardFinite transformMeasurable) (fun pair => density pair.2)
      (smcStep_density_measurable densityMeasurable))
    (incrementKernelFinite _ _)).map (fun draw => (draw.1.1, draw.2))
    (value_map_measurable (Space.first_measurable result reverseSpace))

/-- An SMCP3 step extends a properly weighted draw to the step target. The
reverse kernel is Markov, so forgetting its coordinate loses no mass. -/
theorem smcp3_weighted {space : Space α} {auxiliary : Space γ}
    {result : Space β} {reverseSpace : Space δ}
    {source : Measure space} {target : Measure result}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    {forward : Kernel space auxiliary} {reverse : Kernel result reverseSpace}
    {transform : α × γ → β × δ} {density : β × δ → NNReal}
    (forwardMarkov : ∀ input, Measure.IsProbability (forward input))
    (reverseMarkov : ∀ value, Measure.IsProbability (reverse value))
    (forwardFinite : Kernel.IsSFinite forward) (reverseFinite : Kernel.IsSFinite reverse)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform)
    (densityMeasurable : MeasurableMap (Space.product result reverseSpace) nonnegativeBorel density)
    (answer : target.semiproduct reverse reverseFinite =
      ((source.semiproduct forward forwardFinite).map transform transformMeasurable).withDensity
        (fun pair => ENNReal.finite (density pair)))
    (properlyWeighted : ProperlyWeighted source weighted) :
    ProperlyWeighted target (weighted.bind
      (smcp3Step forward forwardFinite transform transformMeasurable density densityMeasurable)) := by
  have extended := weighted_extend
    (smcp3Proposal_markov forwardMarkov forwardFinite transformMeasurable)
    (smcp3ProposalFinite forwardFinite transformMeasurable)
    (smcStep_density_measurable densityMeasurable)
    (seq_rn_of_extended_density forwardFinite reverseFinite transformMeasurable
      densityMeasurable answer)
    properlyWeighted
  have mapped := weighted_map (Space.first_measurable result reverseSpace) extended
  rw [semiproduct_map_fst target reverseFinite reverseMarkov] at mapped
  rw [smcp3Step, ← Kernel.comp_deterministic, ← Measure.bind_assoc,
    Measure.bind_deterministic]
  exact mapped

/-- The lane form of an SMCP3 step: continue every lane by the extended
increment kernel, then forget every lane's reverse coordinate. -/
theorem step_invariant_of_smcp3 {ι : Type} {lanes : Lanes ι} {space : Space α}
    {auxiliary : Space γ} {result : Space β} {reverseSpace : Space δ}
    {source : Measure space} {target : Measure result}
    {forward : Kernel space auxiliary} {reverse : Kernel result reverseSpace}
    {transform : α × γ → β × δ} {density : β × δ → NNReal}
    {step : Kernel (populationSpace ι space) (populationSpace ι (Space.product result reverseSpace))}
    (reverseMarkov : ∀ value, Measure.IsProbability (reverse value))
    (forwardFinite : Kernel.IsSFinite forward) (reverseFinite : Kernel.IsSFinite reverse)
    (transformMeasurable : MeasurableMap (Space.product space auxiliary)
      (Space.product result reverseSpace) transform)
    (densityMeasurable : MeasurableMap (Space.product result reverseSpace) nonnegativeBorel density)
    (answer : target.semiproduct reverse reverseFinite =
      ((source.semiproduct forward forwardFinite).map transform transformMeasurable).withDensity
        (fun pair => ENNReal.finite (density pair)))
    (stepMarkov : ∀ draws, Measure.IsProbability (step draws))
    (marginals : LaneMarginals step (reweight
      (incrementKernel (smcp3Proposal forward forwardFinite transform transformMeasurable)
        (smcp3ProposalFinite forwardFinite transformMeasurable) (fun pair => density pair.2)
        (smcStep_density_measurable densityMeasurable))
      (incrementKernelFinite _ _))) :
    StepInvariant lanes lanes source target
      (step.comp (Kernel.deterministic (lanewise Prod.fst)
        (lanewise_measurable (Space.first_measurable result reverseSpace)))) := by
  have extended := step_invariant_of_seq_rn (lanes := lanes)
    (smcp3ProposalFinite forwardFinite transformMeasurable)
    (smcStep_density_measurable densityMeasurable)
    (seq_rn_of_extended_density forwardFinite reverseFinite transformMeasurable
      densityMeasurable answer)
    stepMarkov marginals
  have forgotten := step_invariant_lanewise (lanes := lanes)
    (source := target.semiproduct reverse reverseFinite)
    (Space.first_measurable result reverseSpace)
  rw [semiproduct_map_fst target reverseFinite reverseMarkov] at forgotten
  exact step_invariant_comp extended forgotten

/-! ### SMC step support -/

/-- The support obligation for an SMCP3 step's density answer: the backward law
`μ' ⊗ L` is zero-infinity absolutely continuous against the forward law
`F∗(μ ⊗ Q)`. -/
@[expose] def SMCStepSupport {extended : Space γ} (backward forward : Measure extended) : Prop :=
  Measure.ZeroInfinityAbsolutelyContinuous backward forward

/-- A density answer discharges the step's support obligation. -/
theorem smcStep_support_of_answer {extended : Space γ} {backward forward : Measure extended}
    {density : γ → NNReal} (densityMeasurable : MeasurableMap extended nonnegativeBorel density)
    (answer : backward = forward.withDensity (fun pair => ENNReal.finite (density pair))) :
    SMCStepSupport backward forward :=
  Measure.IsDensity.zeroInfinityAbsolutelyContinuous answer (finite_weight_measurable densityMeasurable)

/-- On a standard Borel extended space, support gives an extended-valued density
answer. A finite runtime weight also needs the density finite where the forward
law charges, which the step's producer proves.

Route: `Kernel.RadonNikodymDerivative.nonempty_iff_of_standardBorel` at the
constant kernels of `backward` and `forward` on `Space.discrete Unit`, with
`Kernel.IsSFinite.const` for both certificates, then `reconstruct` at `()`. -/
theorem smcStep_answer_of_support {extended : Space γ} {backward forward : Measure extended}
    (presentation : StandardBorel extended)
    (backwardFinite : Measure.SFinite backward) (forwardFinite : Measure.SFinite forward)
    (support : SMCStepSupport backward forward) :
    ∃ density : γ → ENNReal, ENNRealMeasurable extended density ∧
      backward = forward.withDensity density := by
  let derivative := Kernel.RadonNikodymDerivative.ofStandardBorel presentation
    (Kernel.IsSFinite.const (Space.discrete Unit) backwardFinite)
    (Kernel.IsSFinite.const (Space.discrete Unit) forwardFinite) fun _ => support
  exact ⟨(derivative.fiber ()).density, (derivative.fiber ()).density_measurable,
    (derivative.fiber ()).reconstruct⟩

/-! ### Supplied target sequences -/

/-- A chain of invariant population steps from a first target to a last. The
step spaces may all differ, and no step need be a cut of another. -/
inductive TargetSequence {ι : Type} (lanes : Lanes ι) :
    {first last : Type u} → {firstSpace : Space first} → {lastSpace : Space last} →
      Measure firstSpace → Measure lastSpace → Type (u + 1)
  | final {current : Type u} {space : Space current} (target : Measure space) :
      TargetSequence lanes target target
  | step {current middle last : Type u} {space : Space current} {middleSpace : Space middle}
      {lastSpace : Space last} {source : Measure space} {next : Measure middleSpace}
      {target : Measure lastSpace}
      (step : Kernel (populationSpace ι space) (populationSpace ι middleSpace))
      (invariant : StepInvariant lanes lanes source next step)
      (rest : TargetSequence lanes next target) : TargetSequence lanes source target

namespace TargetSequence

variable {ι : Type} {lanes : Lanes ι}

/-- Run every step in order. -/
@[expose] noncomputable def run : {first last : Type u} → {firstSpace : Space first} →
    {lastSpace : Space last} → {source : Measure firstSpace} → {target : Measure lastSpace} →
    TargetSequence lanes source target →
      Kernel (populationSpace ι firstSpace) (populationSpace ι lastSpace)
  | _, _, _, _, _, _, final _ =>
      Kernel.deterministic (fun draws => draws) (MeasurableMap.identity _)
  | _, _, _, _, _, _, step kernel _ rest => kernel.comp rest.run

/-- The number of steps. -/
def length : {first last : Type u} → {firstSpace : Space first} →
    {lastSpace : Space last} → {source : Measure firstSpace} → {target : Measure lastSpace} →
    TargetSequence lanes source target → Nat
  | _, _, _, _, _, _, final _ => 0
  | _, _, _, _, _, _, step _ _ rest => rest.length + 1

end TargetSequence

/-- Running a target sequence carries invariance from its first target to its
last, by induction over the steps. -/
theorem target_sequence_invariant {ι : Type} {lanes : Lanes ι} :
    {first last : Type u} → {firstSpace : Space first} → {lastSpace : Space last} →
    {source : Measure firstSpace} → {target : Measure lastSpace} →
    (sequence : TargetSequence lanes source target) →
      StepInvariant lanes lanes source target sequence.run
  | _, _, _, _, _, _, .final _ => by
      intro population invariant
      rw [TargetSequence.run, Measure.bind_deterministic, Measure.map_id]
      · exact invariant
      · exact MeasurableMap.identity _
  | _, _, _, _, _, _, .step _ invariant rest => by
      rw [TargetSequence.run]
      exact step_invariant_comp invariant (target_sequence_invariant rest)

/-- A supplied target sequence answers for the output measure: start from a
population invariant for the first target, run the steps, and map every lane
of the last step by the return map. -/
theorem sequential_targets_sound {ι : Type} {lanes : Lanes ι} {first last : Type u}
    {firstSpace : Space first} {lastSpace : Space last} {result : Space γ}
    {source : Measure firstSpace} {terminal : Measure lastSpace} {output : Measure result}
    (sequence : TargetSequence lanes source terminal)
    {start : Measure (populationSpace ι firstSpace)}
    (initial : EmpiricalInvariant lanes source start)
    {ret : last → γ} (retMeasurable : MeasurableMap lastSpace result ret)
    (presents : terminal.map ret retMeasurable = output) :
    EmpiricalInvariant lanes output
      ((start.bind sequence.run).map (lanewise ret) (lanewise_measurable retMeasurable)) := by
  rw [← presents]
  exact empirical_map retMeasurable (target_sequence_invariant sequence start initial)

end

end Probability.Inference
