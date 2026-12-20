module

public import Probability.Measure.Kernel.Product
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Kernel.Precomp
public import Probability.Measure.Kernel.Presentation
public import Probability.Measure.Kernel.Composition.Bind
public import Probability.Measure.Kernel.FoldList
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Integral.Density.Real
public import Probability.Measure.Integral.Lebesgue.Extensionality
public import Probability.Measure.Extended.Algebra.Binary
open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! Weighted draws properly weighted for a measure.

A weighted draw is a value with a finite nonnegative weight. A probability law
`W` of weighted draws is properly weighted for a measure `μ` when reweighting
`W` by its weights and forgetting them gives `μ` (`ProperlyWeighted`). Read on
integrands, that is `E_W[w f(x)] = ∫ f dμ` for every nonnegative measurable `f`
(`properlyWeighted_iff_lintegral`), and the same equation holds for every real
integrand with a certified integral (`ProperlyWeighted.hasRealIntegral`). The
target may have any mass, and the expected weight is exactly that mass
(`properlyWeighted_mass`). A law is properly weighted for at most one target
(`properlyWeighted_target_unique`), so proper weighting carries the target's
scale and not only its shape.

Properly weighted draws compose. Continue each draw by a Markov weighted kernel
and multiply the weights, and the result is properly weighted for the target
bound through the kernel's barycenters (`weighted_bind`). A kernel drawn at
weight one has itself as its barycenter (`barycenterKernel_unitWeight`), so an
adjoined auxiliary draw is one such step (`weighted_auxiliary`). Importance
sampling, unbiased estimated weights, a mapped value and an exact density factor
are single-draw steps of the same equation (`importance_weighted`,
`importance_estimated_weighted`, `weighted_map`, `weighted_density`). Draws
properly weighted for a presentation's joint and returned through its return map
are properly weighted for the presented kernel (`weighted_project`), which is
the map step read at each input. -/

namespace Probability.Inference

open Probability.Real Probability.Measure
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

public section

/-! ### Weights -/

/-- A measurable weight is measurable once read into the extended reals. -/
theorem finite_weight_measurable {space : Space α} {weight : α → NNReal}
    (measurable : MeasurableMap space nonnegativeBorel weight) :
    ENNRealMeasurable space (fun input => ENNReal.finite (weight input)) :=
  ENNRealMeasurable.of_measurableMap
    (MeasurableMap.comp Probability.Measure.Real.finite_measurable measurable)

/-- A weight read as a real is measurable. -/
theorem weight_toReal_measurable :
    MeasurableMap nonnegativeBorel Probability.Measure.Real.borel NNReal.toReal :=
  Space.comap_map Subtype.val Probability.Measure.Real.borel

/-- A weight is measurable when its extended value is. Every measurable set of
the weight space is the preimage of one upstairs. -/
theorem weight_measurable_of_finite {space : Space α} {weight : α → NNReal}
    (embedded : ENNRealMeasurable space (fun input => ENNReal.finite (weight input))) :
    MeasurableMap space nonnegativeBorel weight :=
  Probability.Measure.Real.nonnegative_measurable embedded.measurableMap

/-- The product of two measurable weights is measurable. -/
theorem weight_mul_measurable {space : Space α} {left right : α → NNReal}
    (leftMeasurable : MeasurableMap space nonnegativeBorel left)
    (rightMeasurable : MeasurableMap space nonnegativeBorel right) :
    MeasurableMap space nonnegativeBorel (fun input => NNReal.mul (left input) (right input)) := by
  refine weight_measurable_of_finite ?_
  have product := ENNRealMeasurable.mul (finite_weight_measurable leftMeasurable)
    (finite_weight_measurable rightMeasurable)
  simpa only [ENNReal.finite_mul_finite] using product

/-- The weight of a weighted draw, read into the extended reals. -/
@[expose] def drawWeight (draw : α × NNReal) : ENNReal := ENNReal.finite draw.2

theorem drawWeight_measurable (space : Space α) :
    ENNRealMeasurable (Space.product space nonnegativeBorel) (drawWeight (α := α)) :=
  finite_weight_measurable (Space.second_measurable space nonnegativeBorel)

/-- The weighted draws whose weight exceeds `bound`. -/
def weightAbove (bound : NNReal) : Set (α × NNReal) :=
  fun draw => ENNReal.lt (ENNReal.finite bound) (drawWeight draw)

/-- The draws whose weight exceeds a bound form a measurable set. -/
theorem weightAbove_measurable (space : Space α) (bound : NNReal) :
    (Space.product space nonnegativeBorel).Measurable (weightAbove bound) :=
  drawWeight_measurable space (ENNReal.finite bound)

/-- A draw whose weight does not exceed `bound` has weight at most `bound`. -/
theorem le_of_not_weightAbove {bound : NNReal} {draw : α × NNReal}
    (light : ¬weightAbove bound draw) : NNReal.le draw.2 bound :=
  (ENNReal.le_total (ENNReal.finite draw.2) (ENNReal.finite bound)).elim id fun above =>
    Classical.byContradiction fun below => light ⟨above, below⟩

/-- A draw of weight at most `bound` does not exceed it. -/
theorem not_weightAbove {bound : NNReal} {draw : α × NNReal} (light : NNReal.le draw.2 bound) :
    ¬weightAbove bound draw :=
  fun exceeds => exceeds.2 light

/-- The image of a measure under a map into weighted draws has weight at most
`bound` almost surely, when the map's weight does. -/
theorem ae_map_weight_le {space : Space α} {target : Space β} {measure : Measure space}
    {function : α → β × NNReal}
    (measurable : MeasurableMap space (Space.product target nonnegativeBorel) function)
    {bound : NNReal} (holds : measure.AE fun value => NNReal.le (function value).2 bound) :
    (measure.map function measurable).AE fun draw => NNReal.le draw.2 bound :=
  ((Measure.ae_map_iff function measurable
      ((Space.product target nonnegativeBorel).complement (weightAbove_measurable target bound))).mpr
    (holds.mono fun _ below => not_weightAbove below)).mono fun _ light =>
    le_of_not_weightAbove light

/-- Forgetting the weight of a weighted draw. -/
theorem draw_value_measurable (space : Space α) :
    MeasurableMap (Space.product space nonnegativeBorel) space Prod.fst :=
  Space.first_measurable space nonnegativeBorel

/-- The weighted integrand `w f(x)` of a measurable `f`. -/
theorem weighted_integrand_measurable {space : Space α} {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) :
    ENNRealMeasurable (Space.product space nonnegativeBorel)
      (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)) :=
  ENNRealMeasurable.mul (drawWeight_measurable space)
    (measurable.comp (draw_value_measurable space))

/-! ### The properly weighted equation -/

/-- The effective distribution represented by a weighted sampler: averages the
possible outcomes weighted by their importance weights, forgetting the weights
afterward.

Reweights `weighted : Measure (Space.product space nonnegativeBorel)` by
`drawWeight` and projects onto the first coordinate via `Measure.map Prod.fst`. -/
@[expose] noncomputable def barycenter {space : Space α}
    (weighted : Measure (Space.product space nonnegativeBorel)) : Measure space :=
  (weighted.withDensity drawWeight).map Prod.fst (draw_value_measurable space)

/-- Integrating against the barycenter weights each draw's integrand. -/
theorem lintegral_barycenter {space : Space α}
    (weighted : Measure (Space.product space nonnegativeBorel)) {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) :
    lintegral (barycenter weighted) function =
      lintegral weighted (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)) := by
  rw [barycenter, lintegral_map _ _ _ measurable,
    lintegral_withDensity _ (drawWeight_measurable space)
      (measurable.comp (draw_value_measurable space))]

/-- Correctness guarantee for an importance sampler returning weighted guesses
`(x, w)`: the sampler is *properly weighted* for `target` when weighting each
guess by `w` reproduces the exact expectations and total evidence of `target`.

A weighted draw is a pair `(x, w)` with `w` a finite nonnegative real
(`NNReal`). The `probability` field requires the law of these pairs to have
total mass one. The `change` field says that multiplying this law by the weight
and projecting to `x` gives `target` (`barycenter weighted = target`). Every
measurable nonnegative observable `f` therefore satisfies
`E[w * f(x)] = ∫ f d target`, including the target's scale, with no finite-mass
or normalization premise imposed on `target`. -/
structure ProperlyWeighted {space : Space α} (target : Measure space)
    (weighted : Measure (Space.product space nonnegativeBorel)) : Prop where
  probability : Measure.IsProbability weighted
  change : barycenter weighted = target

/-- The properly weighted equation, read on a nonnegative measurable integrand.
-/
theorem ProperlyWeighted.lintegral {space : Space α} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (properlyWeighted : ProperlyWeighted target weighted) {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) :
    lintegral weighted (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)) =
      lintegral target function := by
  rw [← lintegral_barycenter weighted measurable, properlyWeighted.change]

/-- Proper weighting is the weighted-expectation identity for every nonnegative
measurable integrand.

The equivalence includes the requirement that `weighted` is a probability
measure on pairs of a value and a finite nonnegative weight. `drawWeight`
embeds the pair's weight into the extended nonnegative reals (`ENNReal`), and
`lintegral` integrates an extended nonnegative function. For every such
measurable function, weighting its sampled value recovers its integral against
`target`. Infinite integrals are allowed. -/
theorem properlyWeighted_iff_lintegral {space : Space α} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)} :
    ProperlyWeighted target weighted ↔ Measure.IsProbability weighted ∧
      ∀ function : α → ENNReal, ENNRealMeasurable space function →
        lintegral weighted (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)) =
          lintegral target function := by
  constructor
  · intro properlyWeighted
    exact ⟨properlyWeighted.probability, fun _ measurable => properlyWeighted.lintegral measurable⟩
  · rintro ⟨probability, equation⟩
    refine ⟨probability, (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_⟩
    rw [lintegral_barycenter weighted measurable]
    exact equation function measurable

/-- The expected weight is the target's total mass.

The premise `ProperlyWeighted target weighted` requires a probability law of
value-weight pairs whose weighted marginal is exactly `target`. `drawWeight`
reads the finite nonnegative weight, and `lintegral` takes its expectation in
the extended nonnegative reals. `Set.univ` is the whole target space, so the
right side is its total mass, possibly infinite. -/
theorem properlyWeighted_mass {space : Space α} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (properlyWeighted : ProperlyWeighted target weighted) :
    lintegral weighted drawWeight = target Set.univ := by
  have total := properlyWeighted.lintegral (ENNRealMeasurable.constant space ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul] at total
  rw [← total]
  apply lintegral_congr
  intro draw
  exact (ENNReal.mul_one _).symm

/-- A law of weighted draws is properly weighted for at most one target, so a
proportional target is a different target. -/
theorem properlyWeighted_target_unique {space : Space α} {target other : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (first : ProperlyWeighted target weighted) (second : ProperlyWeighted other weighted) :
    target = other :=
  first.change.symm.trans second.change

/-- The properly weighted equation, read on a real integrand with a certified
integral: the integrand at the draw's value, times the draw's weight, has the
same integral under the weighted law. -/
theorem ProperlyWeighted.hasRealIntegral {space : Space α} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (properlyWeighted : ProperlyWeighted target weighted) {integrand : α → Carrier} {value : Carrier}
    (integral : HasRealIntegral target integrand value) :
    HasRealIntegral weighted
      (fun draw => Dedekind.mul (integrand draw.1) (NNReal.toReal draw.2)) value := by
  rw [← properlyWeighted.change] at integral
  obtain ⟨parts, same⟩ := integral
  exact HasRealIntegral.of_withDensity (density := fun draw : α × NNReal => draw.2)
    (drawWeight_measurable space) ⟨parts.comap (draw_value_measurable space), same⟩

/-! ### Weighted kernels and their composition -/

/-- The barycenter of each fiber of a weighted kernel. -/
@[expose] noncomputable def barycenterKernel {source : Space γ} {result : Space β}
    (step : Kernel source (Space.product result nonnegativeBorel)) : Kernel source result where
  toFun := fun input => barycenter (step input)
  measurable := by
    intro set setMeasurable
    have regionMeasurable := draw_value_measurable result setMeasurable
    have equal : (fun input => barycenter (step input) set) =
        fun input => lintegral (step input)
          (ennrealIndicator (Set.preimage Prod.fst set) drawWeight) := by
      funext input
      rw [barycenter, Measure.map_apply _ _ _ setMeasurable,
        Measure.withDensity_apply _ _ regionMeasurable,
        lintegral_indicator _ _ regionMeasurable]
    rw [equal]
    exact Kernel.lintegral_measurable step
      (ENNRealMeasurable.indicator regionMeasurable (drawWeight_measurable result))

theorem barycenterKernel_apply {source : Space γ} {result : Space β}
    (step : Kernel source (Space.product result nonnegativeBorel)) (input : γ) :
    barycenterKernel step input = barycenter (step input) :=
  rfl

/-- The barycenter of a bound law is the law bound through the barycenters. -/
theorem barycenter_bind {source : Space γ} {result : Space β} (measure : Measure source)
    (step : Kernel source (Space.product result nonnegativeBorel)) :
    barycenter (measure.bind step) = measure.bind (barycenterKernel step) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_barycenter _ measurable,
    Measure.lintegral_bind _ _ (weighted_integrand_measurable measurable),
    Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro input
  rw [barycenterKernel_apply, lintegral_barycenter _ measurable]

/-- Multiplying a draw's weight by a fixed factor. -/
theorem scale_weight_measurable (result : Space β) (factor : NNReal) :
    MeasurableMap (Space.product result nonnegativeBorel) (Space.product result nonnegativeBorel)
      (fun draw => (draw.1, NNReal.mul factor draw.2)) :=
  Space.pair_measurable (Space.first_measurable result nonnegativeBorel)
    (weight_mul_measurable (MeasurableMap.constant _ nonnegativeBorel factor)
      (Space.second_measurable result nonnegativeBorel))

/-- The continued draw with the weights multiplied, read off an attached pair. -/
theorem reweight_pair_measurable (source : Space γ) (result : Space β) :
    MeasurableMap
      (Space.product (Space.product source nonnegativeBorel) (Space.product result nonnegativeBorel))
      (Space.product result nonnegativeBorel)
      (fun pair => (pair.2.1, NNReal.mul pair.1.2 pair.2.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Space.first_measurable result nonnegativeBorel)
      (Space.second_measurable _ _))
    (weight_mul_measurable
      (MeasurableMap.comp (Space.second_measurable source nonnegativeBorel)
        (Space.first_measurable _ _))
      (MeasurableMap.comp (Space.second_measurable result nonnegativeBorel)
        (Space.second_measurable _ _)))

/-- Continue a weighted draw by a weighted kernel and multiply the weights. -/
@[expose] noncomputable def reweight {source : Space γ} {result : Space β}
    (step : Kernel source (Space.product result nonnegativeBorel))
    (stepFinite : Kernel.IsSFinite step) :
    Kernel (Space.product source nonnegativeBorel) (Space.product result nonnegativeBorel) :=
  ((step.precomp Prod.fst (draw_value_measurable source)).attach
      (stepFinite.precomp Prod.fst (draw_value_measurable source))).map
    (fun pair => (pair.2.1, NNReal.mul pair.1.2 pair.2.2))
    (reweight_pair_measurable source result)

theorem reweight_apply {source : Space γ} {result : Space β}
    (step : Kernel source (Space.product result nonnegativeBorel))
    (stepFinite : Kernel.IsSFinite step) (draw : γ × NNReal) :
    reweight step stepFinite draw =
      (step draw.1).map (fun value => (value.1, NNReal.mul draw.2 value.2))
        (scale_weight_measurable result draw.2) := by
  rw [reweight, Kernel.map_apply, Kernel.attach_apply, Kernel.precomp_apply, Measure.map_comp]

/-- After a reweighting step, the weighted integrand integrates to the incoming
weight times the integrand's integral against the step's barycenter. -/
theorem lintegral_reweight {source : Space γ} {result : Space β}
    (step : Kernel source (Space.product result nonnegativeBorel))
    (stepFinite : Kernel.IsSFinite step) (draw : γ × NNReal) {function : β → ENNReal}
    (measurable : ENNRealMeasurable result function) :
    lintegral (reweight step stepFinite draw)
        (fun value => ENNReal.mul (drawWeight value) (function value.1)) =
      ENNReal.mul (drawWeight draw) (lintegral (barycenterKernel step draw.1) function) := by
  have integrand := weighted_integrand_measurable measurable
  rw [reweight_apply, lintegral_map _ _ _ integrand, barycenterKernel_apply,
    lintegral_barycenter _ measurable, ← lintegral_smul _ _ integrand]
  apply lintegral_congr
  intro value
  show ENNReal.mul (ENNReal.finite (NNReal.mul draw.2 value.2)) (function value.1) =
    ENNReal.mul (ENNReal.finite draw.2)
      (ENNReal.mul (ENNReal.finite value.2) (function value.1))
  rw [← ENNReal.finite_mul_finite, ENNReal.mul_assoc]

/-- Continuing properly weighted draws by a Markov weighted kernel and
multiplying the weights is properly weighted for the target bound through the
kernel's barycenters. The target need not be finite. -/
theorem weighted_bind {source : Space γ} {result : Space β} {target : Measure source}
    {weighted : Measure (Space.product source nonnegativeBorel)}
    {step : Kernel source (Space.product result nonnegativeBorel)}
    (markov : ∀ input, Measure.IsProbability (step input))
    (stepFinite : Kernel.IsSFinite step) (properlyWeighted : ProperlyWeighted target weighted) :
    ProperlyWeighted (target.bind (barycenterKernel step))
      (weighted.bind (reweight step stepFinite)) := by
  refine properlyWeighted_iff_lintegral.mpr ⟨?_, fun function measurable => ?_⟩
  · refine properlyWeighted.probability.bind _ fun draw => ?_
    rw [reweight_apply]
    exact (markov draw.1).map _ _
  · rw [Measure.lintegral_bind _ _ (weighted_integrand_measurable measurable),
      Measure.lintegral_bind _ _ measurable,
      ← properlyWeighted.lintegral (Kernel.lintegral_measurable (barycenterKernel step) measurable)]
    apply lintegral_congr
    intro draw
    exact lintegral_reweight step stepFinite draw measurable

/-- Continuing properly weighted draws by a Markov weighted kernel at each
element of a list, multiplying the weights, is properly weighted for the target
bound through the barycenters of the steps in the same order. -/
theorem properlyWeighted_foldList {space : Space α}
    {step : β → Kernel space (Space.product space nonnegativeBorel)}
    (markov : ∀ y input, Measure.IsProbability (step y input))
    (stepFinite : ∀ y, Kernel.IsSFinite (step y)) {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (properlyWeighted : ProperlyWeighted target weighted) (ys : List β) :
    ProperlyWeighted (target.bind (Kernel.foldList (fun y => barycenterKernel (step y)) ys))
      (weighted.bind (Kernel.foldList (fun y => reweight (step y) (stepFinite y)) ys)) :=
  Kernel.foldList_relate (relate := fun _ law draws => ProperlyWeighted law draws) properlyWeighted
    (fun _ y _ _ holds => weighted_bind (markov y) (stepFinite y) holds) ys

/-- A draw of weight one. -/
theorem unit_weight_measurable (result : Space β) :
    MeasurableMap result (Space.product result nonnegativeBorel)
      (fun value => (value, NNReal.one)) :=
  Space.pair_measurable (MeasurableMap.identity result)
    (MeasurableMap.constant result nonnegativeBorel NNReal.one)

/-- Draw from a kernel at weight one. -/
@[expose] noncomputable def unitWeight {source : Space γ} {result : Space β}
    (kernel : Kernel source result) : Kernel source (Space.product result nonnegativeBorel) :=
  kernel.map (fun value => (value, NNReal.one)) (unit_weight_measurable result)

theorem unitWeight_apply {source : Space γ} {result : Space β}
    (kernel : Kernel source result) (input : γ) :
    unitWeight kernel input =
      (kernel input).map (fun value => (value, NNReal.one)) (unit_weight_measurable result) :=
  rfl

/-- A unit-weight kernel is s-finite when its kernel is. -/
@[expose] noncomputable def unitWeightFinite {source : Space γ} {result : Space β}
    {kernel : Kernel source result} (kernelFinite : Kernel.IsSFinite kernel) :
    Kernel.IsSFinite (unitWeight kernel) :=
  kernelFinite.map _ (unit_weight_measurable result)

theorem unitWeight_markov {source : Space γ} {result : Space β} {kernel : Kernel source result}
    (markov : ∀ input, Measure.IsProbability (kernel input)) (input : γ) :
    Measure.IsProbability (unitWeight kernel input) :=
  (markov input).map _ (unit_weight_measurable result)

/-- A kernel drawn at weight one is its own barycenter. -/
theorem barycenterKernel_unitWeight {source : Space γ} {result : Space β}
    (kernel : Kernel source result) : barycenterKernel (unitWeight kernel) = kernel := by
  apply Kernel.ext
  intro input
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [barycenterKernel_apply, lintegral_barycenter _ measurable, unitWeight_apply,
    lintegral_map _ _ _ (weighted_integrand_measurable measurable)]
  apply lintegral_congr
  intro value
  exact ENNReal.one_mul (function value)

/-! ### Single-draw steps -/

/-- A proposal draw paired with the target's density against the proposal is
properly weighted for the target. -/
theorem importance_weighted {space : Space α} {target proposal : Measure space}
    (probability : Measure.IsProbability proposal) {density : α → NNReal}
    (densityMeasurable : MeasurableMap space nonnegativeBorel density)
    (exact : target = proposal.withDensity (fun input => ENNReal.finite (density input))) :
    ProperlyWeighted target
      (proposal.map (fun input => (input, density input))
        (Space.pair_measurable (MeasurableMap.identity space) densityMeasurable)) := by
  refine properlyWeighted_iff_lintegral.mpr ⟨probability.map _ _, fun function measurable => ?_⟩
  rw [exact, lintegral_map _ _ _ (weighted_integrand_measurable measurable),
    lintegral_withDensity _ (finite_weight_measurable densityMeasurable) measurable]
  rfl

/-- Correctness guarantee for a randomized nonnegative estimator (for example, an
unbiased likelihood or evidence estimator inside pseudo-marginal MCMC or SMC):
at every input `x`, the estimator outputs a random finite nonnegative number
whose average equals `mean x`.

Packages a kernel `estimate : Kernel space nonnegativeBorel` whose every fiber
is a probability distribution (`Measure.IsProbability`) and satisfies
`lintegral (estimate input) (fun w => ENNReal.finite w) = mean input`. -/
structure UnbiasedEstimate {space : Space α} (mean : α → ENNReal)
    (estimate : Kernel space nonnegativeBorel) : Prop where
  probability : ∀ input, Measure.IsProbability (estimate input)
  mean_eq : ∀ input, lintegral (estimate input) (fun weight => ENNReal.finite weight) = mean input

/-- The mean of an unbiased estimate is measurable. -/
theorem UnbiasedEstimate.mean_measurable {space : Space α} {mean : α → ENNReal}
    {estimate : Kernel space nonnegativeBorel} (unbiased : UnbiasedEstimate mean estimate) :
    ENNRealMeasurable space mean := by
  have equal : mean = fun input =>
      lintegral (estimate input) (fun weight => ENNReal.finite weight) :=
    funext fun input => (unbiased.mean_eq input).symm
  rw [equal]
  exact Kernel.lintegral_measurable estimate
    (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))

/-- The semiproduct of a probability measure and a Markov kernel is a
probability. -/
theorem semiproduct_isProbability {source : Space γ} {result : Space β}
    {measure : Measure source} (probability : Measure.IsProbability measure)
    {kernel : Kernel source result} (kernelFinite : Kernel.IsSFinite kernel)
    (markov : ∀ input, Measure.IsProbability (kernel input)) :
    Measure.IsProbability (measure.semiproduct kernel kernelFinite) := by
  refine probability.bind _ fun input => ?_
  rw [Kernel.attach_apply]
  exact (markov input).map _ _

/-- A proposal draw carrying an unbiased estimate of the target's density is
properly weighted for the target. -/
theorem importance_estimated_weighted {space : Space α} {target proposal : Measure space}
    (probability : Measure.IsProbability proposal) {density : α → ENNReal}
    {estimate : Kernel space nonnegativeBorel} (estimateFinite : Kernel.IsSFinite estimate)
    (unbiased : UnbiasedEstimate density estimate)
    (exact : target = proposal.withDensity density) :
    ProperlyWeighted target (proposal.semiproduct estimate estimateFinite) := by
  refine properlyWeighted_iff_lintegral.mpr
    ⟨semiproduct_isProbability probability estimateFinite unbiased.probability,
      fun function measurable => ?_⟩
  rw [lintegral_semiproduct _ _ _ (weighted_integrand_measurable measurable), exact,
    lintegral_withDensity _ unbiased.mean_measurable measurable]
  apply lintegral_congr
  intro input
  have scaled := lintegral_smul (estimate input) (function input)
    (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))
  rw [unbiased.mean_eq input] at scaled
  rw [ENNReal.mul_comm (density input), ← scaled]
  apply lintegral_congr
  intro weight
  exact ENNReal.mul_comm _ _

/-- Adjoin a draw from a kernel on the value, and keep the weight. -/
@[expose] noncomputable def adjoin {space : Space α} {extra : Space δ}
    (auxiliary : Kernel space extra) (auxiliaryFinite : Kernel.IsSFinite auxiliary) :
    Kernel (Space.product space nonnegativeBorel)
      (Space.product (Space.product space extra) nonnegativeBorel) :=
  reweight (unitWeight (auxiliary.attach auxiliaryFinite))
    (unitWeightFinite (Kernel.IsSFinite.attach auxiliaryFinite))

/-- Adjoining a Markov auxiliary draw keeps proper weighting, for the target
joined with the auxiliary kernel. -/
theorem weighted_auxiliary {space : Space α} {extra : Space δ} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)} {auxiliary : Kernel space extra}
    (markov : ∀ input, Measure.IsProbability (auxiliary input))
    (auxiliaryFinite : Kernel.IsSFinite auxiliary) (properlyWeighted : ProperlyWeighted target weighted) :
    ProperlyWeighted (target.semiproduct auxiliary auxiliaryFinite)
      (weighted.bind (adjoin auxiliary auxiliaryFinite)) := by
  have attached : ∀ input, Measure.IsProbability (auxiliary.attach auxiliaryFinite input) :=
    fun input => by
      rw [Kernel.attach_apply]
      exact (markov input).map _ (Kernel.pair_left_measurable input)
  have bound := weighted_bind (unitWeight_markov attached)
    (unitWeightFinite (Kernel.IsSFinite.attach auxiliaryFinite)) properlyWeighted
  rw [barycenterKernel_unitWeight] at bound
  exact bound

/-- The value map of a weighted draw. -/
theorem value_map_measurable {space : Space α} {result : Space β} {map : α → β}
    (measurable : MeasurableMap space result map) :
    MeasurableMap (Space.product space nonnegativeBorel) (Space.product result nonnegativeBorel)
      (fun draw => (map draw.1, draw.2)) :=
  Space.pair_measurable (MeasurableMap.comp measurable (Space.first_measurable space nonnegativeBorel))
    (Space.second_measurable space nonnegativeBorel)

/-- Mapping the value and keeping the weight is properly weighted for the image
target, for any measurable map. -/
theorem weighted_map {space : Space α} {result : Space β} {target : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)} {map : α → β}
    (measurable : MeasurableMap space result map) (properlyWeighted : ProperlyWeighted target weighted) :
    ProperlyWeighted (target.map map measurable)
      (weighted.map (fun draw => (map draw.1, draw.2)) (value_map_measurable measurable)) := by
  refine properlyWeighted_iff_lintegral.mpr
    ⟨properlyWeighted.probability.map _ _, fun function functionMeasurable => ?_⟩
  rw [lintegral_map _ _ _ (weighted_integrand_measurable functionMeasurable),
    lintegral_map _ _ _ functionMeasurable,
    ← properlyWeighted.lintegral (functionMeasurable.comp measurable)]
  rfl

/-- Returning a joint weighted draw through a jointly measurable return keeps
its weight. -/
theorem returnDraw_measurable {source : Space α} {trace : Space γ} {result : Space β}
    {ret : α × γ → β} (retMeasurable : MeasurableMap (Space.product source trace) result ret) :
    MeasurableMap (Space.product source (Space.product trace nonnegativeBorel))
      (Space.product result nonnegativeBorel) (fun draw => (ret (draw.1, draw.2.1), draw.2.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp retMeasurable
      (Space.pair_measurable (Space.first_measurable source _)
        (MeasurableMap.comp (Space.first_measurable trace nonnegativeBorel)
          (Space.second_measurable source _))))
    (MeasurableMap.comp (Space.second_measurable trace nonnegativeBorel)
      (Space.second_measurable source _))

/-- Returning draws attached to their input, read at one input, is the
section's value map. -/
private theorem returned_apply {source : Space α} {trace : Space γ} {result : Space β}
    {ret : α × γ → β} (retMeasurable : MeasurableMap (Space.product source trace) result ret)
    (weighted : Kernel source (Space.product trace nonnegativeBorel))
    (weightedFinite : Kernel.IsSFinite weighted) (input : α) :
    ((weighted.attach weightedFinite).map (fun draw => (ret (draw.1, draw.2.1), draw.2.2))
        (returnDraw_measurable retMeasurable)) input =
      (weighted input).map (fun draw => (ret (input, draw.1), draw.2))
        (value_map_measurable (Kernel.section_measurable retMeasurable input)) := by
  rw [Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]

/-- Draws properly weighted for a presentation's joint, returned through its
return map, are properly weighted for the presented kernel. -/
theorem weighted_project {source : Space α} {trace : Space γ} {result : Space β}
    {kernel : Kernel source result} {joint : Kernel source trace} {ret : α × γ → β}
    {retMeasurable : MeasurableMap (Space.product source trace) result ret}
    (presents : Kernel.Presents kernel joint ret retMeasurable)
    {weighted : Kernel source (Space.product trace nonnegativeBorel)}
    (weightedFinite : Kernel.IsSFinite weighted)
    (properlyWeighted : ∀ input, ProperlyWeighted (joint input) (weighted input)) :
    ∀ input, ProperlyWeighted (kernel input)
      (((weighted.attach weightedFinite).map (fun draw => (ret (draw.1, draw.2.1), draw.2.2))
        (returnDraw_measurable retMeasurable)) input) := by
  intro input
  rw [returned_apply retMeasurable weighted weightedFinite input, ← presents input]
  exact weighted_map (Kernel.section_measurable retMeasurable input) (properlyWeighted input)

/-- The same projection for draws properly weighted for a positive multiple of
the joint at each input. A pushforward keeps the scale, so the multiple is
unchanged. -/
theorem weighted_project_smul {source : Space α} {trace : Space γ} {result : Space β}
    {kernel : Kernel source result} {joint : Kernel source trace} {ret : α × γ → β}
    {retMeasurable : MeasurableMap (Space.product source trace) result ret}
    (presents : Kernel.Presents kernel joint ret retMeasurable)
    {weighted : Kernel source (Space.product trace nonnegativeBorel)}
    (weightedFinite : Kernel.IsSFinite weighted) {scale : α → ENNReal}
    (properlyWeighted : ∀ input, ProperlyWeighted (Measure.smul (scale input) (joint input)) (weighted input)) :
    ∀ input, ProperlyWeighted (Measure.smul (scale input) (kernel input))
      (((weighted.attach weightedFinite).map (fun draw => (ret (draw.1, draw.2.1), draw.2.2))
        (returnDraw_measurable retMeasurable)) input) := by
  intro input
  have mapped := weighted_map (Kernel.section_measurable retMeasurable input) (properlyWeighted input)
  rw [Measure.map_smul, presents input] at mapped
  rw [returned_apply retMeasurable weighted weightedFinite input]
  exact mapped

/-- Multiplying each weight by the value's weight under a measurable map into
the weight space. -/
theorem density_weight_measurable {space : Space α} {density : α → NNReal}
    (densityMeasurable : MeasurableMap space nonnegativeBorel density) :
    MeasurableMap (Space.product space nonnegativeBorel) (Space.product space nonnegativeBorel)
      (fun draw => (draw.1, NNReal.mul draw.2 (density draw.1))) :=
  Space.pair_measurable (Space.first_measurable space nonnegativeBorel)
    (weight_mul_measurable (Space.second_measurable space nonnegativeBorel)
      (MeasurableMap.comp densityMeasurable (Space.first_measurable space nonnegativeBorel)))

/-- Multiplying each weight by an exact density of a new target against the
old one is properly weighted for the new target. -/
theorem weighted_density {space : Space α} {reference : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)} {density : α → NNReal}
    (densityMeasurable : MeasurableMap space nonnegativeBorel density)
    (properlyWeighted : ProperlyWeighted reference weighted) :
    ProperlyWeighted (reference.withDensity (fun input => ENNReal.finite (density input)))
      (weighted.map (fun draw => (draw.1, NNReal.mul draw.2 (density draw.1)))
        (density_weight_measurable densityMeasurable)) := by
  refine properlyWeighted_iff_lintegral.mpr
    ⟨properlyWeighted.probability.map _ _, fun function measurable => ?_⟩
  have densityFinite := finite_weight_measurable densityMeasurable
  rw [lintegral_map _ _ _ (weighted_integrand_measurable measurable),
    lintegral_withDensity _ densityFinite measurable,
    ← properlyWeighted.lintegral (ENNRealMeasurable.mul densityFinite measurable)]
  apply lintegral_congr
  intro draw
  show ENNReal.mul (ENNReal.finite (NNReal.mul draw.2 (density draw.1))) (function draw.1) =
    ENNReal.mul (ENNReal.finite draw.2)
      (ENNReal.mul (ENNReal.finite (density draw.1)) (function draw.1))
  rw [← ENNReal.finite_mul_finite, ENNReal.mul_assoc]

/-! ### Estimates read off meta-inference -/

/-- Read an estimate off a meta-inference draw: at `x`, draw `u` from the meta
kernel and return `estimate (x, u)`. -/
@[expose] noncomputable def readEstimate {space : Space α} {extra : Space δ}
    (metaKernel : Kernel space extra) (metaFinite : Kernel.IsSFinite metaKernel)
    (estimate : α × δ → NNReal)
    (estimateMeasurable : MeasurableMap (Space.product space extra) nonnegativeBorel estimate) :
    Kernel space nonnegativeBorel :=
  (metaKernel.attach metaFinite).map estimate estimateMeasurable

/-- The estimate read at one input is the meta draw's image under that input's
section. -/
theorem readEstimate_apply {space : Space α} {extra : Space δ}
    (metaKernel : Kernel space extra) (metaFinite : Kernel.IsSFinite metaKernel)
    {estimate : α × δ → NNReal}
    (estimateMeasurable : MeasurableMap (Space.product space extra) nonnegativeBorel estimate)
    (input : α) :
    readEstimate metaKernel metaFinite estimate estimateMeasurable input =
      (metaKernel input).map (fun point => estimate (input, point))
        (Kernel.section_measurable estimateMeasurable input) := by
  rw [readEstimate, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]

/-- Reading an estimate reads only the meta kernel's draws, not its s-finite
presentation. -/
theorem readEstimate_congr {space : Space α} {extra : Space δ}
    {metaKernel other : Kernel space extra}
    (metaFinite : Kernel.IsSFinite metaKernel) (otherFinite : Kernel.IsSFinite other)
    (equal : metaKernel = other) {estimate : α × δ → NNReal}
    (estimateMeasurable : MeasurableMap (Space.product space extra) nonnegativeBorel estimate) :
    readEstimate metaKernel metaFinite estimate estimateMeasurable =
      readEstimate other otherFinite estimate estimateMeasurable := by
  subst equal
  apply Kernel.ext
  intro input
  rw [readEstimate_apply, readEstimate_apply]

/-- RAVI's forward contract. A joint draw of a value and its meta-inference
auxiliary, weighted by the density of the target joined with the meta kernel
against the joint, is properly weighted for the target. The meta kernel's draws
have total mass one, so joining them adds nothing to the target's mass. -/
theorem ravi_forward_properlyWeighted {space : Space α} {extra : Space δ}
    {reference : Measure space} {joint : Measure (Space.product space extra)}
    (probability : Measure.IsProbability joint) {metaKernel : Kernel space extra}
    (metaMarkov : ∀ input, Measure.IsProbability (metaKernel input))
    (metaFinite : Kernel.IsSFinite metaKernel) {ratio : α × δ → NNReal}
    (ratioMeasurable : MeasurableMap (Space.product space extra) nonnegativeBorel ratio)
    (answer : reference.semiproduct metaKernel metaFinite =
      joint.withDensity (fun point => ENNReal.finite (ratio point))) :
    ProperlyWeighted reference
      (joint.map (fun point => (point.1, ratio point))
        (Space.pair_measurable (Space.first_measurable space extra) ratioMeasurable)) := by
  refine properlyWeighted_iff_lintegral.mpr ⟨probability.map _ _, fun function measurable => ?_⟩
  have firstMeasurable := measurable.comp (Space.first_measurable space extra)
  rw [lintegral_map _ _ _ (weighted_integrand_measurable measurable)]
  show lintegral joint
      (fun point => ENNReal.mul (ENNReal.finite (ratio point)) (function point.1)) = _
  rw [← lintegral_withDensity _ (finite_weight_measurable ratioMeasurable) firstMeasurable,
    ← answer, lintegral_semiproduct _ _ _ firstMeasurable]
  apply lintegral_congr
  intro input
  show lintegral (metaKernel input) (fun _ => function input) = function input
  rw [lintegral_const, (metaMarkov input).univ_eq_one, ENNReal.mul_one]

/-- RAVI's reverse contract. When the meta kernel at `x`, weighted by the
estimate, is the fiber of an unnormalized joint over `x`, the estimate read
off the meta kernel is unbiased for the fiber's mass. -/
theorem ravi_reverse_unbiased {space : Space α} {extra : Space δ}
    {metaKernel : Kernel space extra}
    (metaMarkov : ∀ input, Measure.IsProbability (metaKernel input))
    (metaFinite : Kernel.IsSFinite metaKernel) {estimate : α × δ → NNReal}
    (estimateMeasurable : MeasurableMap (Space.product space extra) nonnegativeBorel estimate)
    {fiber : Kernel space extra}
    (answer : ∀ input, fiber input =
      (metaKernel input).withDensity (fun point => ENNReal.finite (estimate (input, point)))) :
    UnbiasedEstimate (fun input => fiber input Set.univ)
      (readEstimate metaKernel metaFinite estimate estimateMeasurable) where
  probability input := by
    rw [readEstimate_apply]
    exact (metaMarkov input).map _ _
  mean_eq input := by
    rw [readEstimate_apply,
      lintegral_map _ _ _ (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel)),
      answer input, Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]

end

end Probability.Inference
