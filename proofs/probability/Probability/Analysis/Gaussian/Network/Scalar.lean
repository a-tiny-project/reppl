module

public import Probability.Analysis.Gaussian.Network.Block
import Probability.Real.Grind

set_option autoImplicit false

/-!
# One node

A one-node network is a scalar Normal: its law is the Normal law read as a list
of one (`Network.single_law`), and its density at a list of one is the Normal
density (`Network.single_density`).

**Score collapse.** A Normal node `μ ~ N(m, v)` read once by
`y ~ N(c + h μ, r)` is the network collapse of `Collapse.lean` at one row, whose
update is computed row by row (`Network.single_update`). Pointwise, the prior
density times the likelihood is the evidence `N(y; c + h m, h² v + r)` times the
posterior density of `μ` (`affine_collapse_density`). Integrated, weighting the
prior law by the likelihood is the evidence times the posterior law
(`affine_score_collapse`). At slope one and offset zero the posterior has the
precision-weighted mean `(m r + v y)/(v + r)` and the variance `v r/(v + r)`
(`scalar_score_collapse`).

**Predict.** A node `N(m, v)` followed by a node `N(c + a x, q)` regressed on it
is a network of two (`Network.predictPair`). Reversing the two and dropping the
old node leaves one node, Normal at `c + a m` with variance `a² v + q`
(`Network.predictPair_marginal`). Read through the bridge, the Normal law bound
against the affine Gaussian kernel is that Normal law (`scalar_predict`). The
slope is any real.

**Realize.** Fixing the pair's old node at `x` leaves the new node at the affine
Gaussian kernel at `x` (`Network.predictPair_rootKernel`), and the pair's two
nodes are the old node's Normal law followed by that kernel
(`Network.predictPair_pair`).
-/

namespace Probability.Analysis.Gaussian

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

public section

noncomputable section

/-- The network of one node, Normal at `mean` with variance `variance`. -/
@[expose] def Network.single (mean variance : Carrier) (positive : lt zero variance) : Network where
  rows := [⟨mean, [], variance⟩]
  triangular := fun index row found => by
    cases index with
    | zero =>
        cases Option.some.inj found
        rfl
    | succ => cases found
  positive := fun row member => by
    cases member with
    | head => exact positive
    | tail _ inside => cases inside

theorem singleton_measurable :
    MeasurableMap borel (Space.list borel) (fun value : Carrier => [value]) :=
  snocAt_measurable []

/-- **The one-node bridge.** A one-node network's law is its node's Normal law,
read as a list of one. -/
theorem Network.single_law (mean variance : Carrier) (positive : lt zero variance) :
    (Network.single mean variance positive).law =
      (Gaussian.law mean variance).map (fun value => [value]) singleton_measurable := by
  change appendLaw (Measure.dirac _ []) ⟨mean, [], variance⟩ = _
  rw [appendLaw_eq_bind, Measure.dirac_bind, Row.appendKernel_apply, Row.kernel_apply]
  have meanEq : add mean zero = mean := by real_grind
  change (Gaussian.law (add mean zero) variance).map _ _ = _
  rw [meanEq]
  rfl

/-- Two laws read alike as lists of one are equal. -/
theorem map_singleton_injective {left right : Measure borel}
    (equal : left.map (fun value => [value]) singleton_measurable =
      right.map (fun value => [value]) singleton_measurable) :
    left = right := by
  have read : (left.map (fun value => [value]) singleton_measurable).map
        (fun values => entry values 0) (entry_measurable 0) =
      (right.map (fun value => [value]) singleton_measurable).map
        (fun values => entry values 0) (entry_measurable 0) := by
    rw [equal]
  rw [Measure.map_comp, Measure.map_comp,
    Measure.map_congr_function left _ (MeasurableMap.identity borel)
      (first := fun value => entry [value] 0) rfl,
    Measure.map_congr_function right _ (MeasurableMap.identity borel)
      (first := fun value => entry [value] 0) rfl,
    Measure.map_id, Measure.map_id] at read
  exact read

/-- A one-node network's density at a list of one is its node's density. -/
theorem Network.single_density (mean variance : Carrier) (positive : lt zero variance)
    (value : Carrier) :
    (Network.single mean variance positive).density [value] = Gaussian.density mean variance value := by
  unfold Network.density
  change NNReal.mul (Gaussian.density (add mean zero) variance value) NNReal.one = _
  rw [NNReal.mul_one, show add mean zero = mean by real_grind]

/-- The observation of a one-node network through a slope and an offset:
`y ~ N(offset + slope · μ, variance)`. -/
@[expose] def Network.affineReading (network : Network) (single : network.length = 1)
    (slope offset variance : Carrier) (positive : lt zero variance) : Observation network where
  intercept := offset
  coefficients := [slope]
  shaped := single.symm
  variance := variance
  positive := positive

/-- The posterior mean of a Normal node `N(m, v)` after one reading `y` of
`offset + slope · μ` with variance `w`. -/
@[expose] def affineMean (mean variance slope offset readingVariance observed : Carrier) : Carrier :=
  div (add (mul readingVariance mean) (mul (mul variance slope) (sub observed offset)))
    (add (mul (mul slope slope) variance) readingVariance)

/-- The posterior variance of a Normal node with variance `v` after one reading
of `offset + slope · μ` with variance `w`. -/
@[expose] def affineVariance (variance slope readingVariance : Carrier) : Carrier :=
  div (mul variance readingVariance) (add (mul (mul slope slope) variance) readingVariance)

theorem pairVariance_affine (variance readingVariance slope : Carrier) :
    pairVariance variance readingVariance slope =
      add (mul (mul slope slope) variance) readingVariance := by
  unfold pairVariance
  real_grind

theorem affineVariance_positive {variance readingVariance : Carrier}
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) (slope : Carrier) :
    lt zero (affineVariance variance slope readingVariance) := by
  have conditional := pairConditional_positive positive readingPositive slope
  rw [pairVariance_affine] at conditional
  exact conditional

/-- **The one-node update.** A node `N(m, v)` read once through a slope and an
offset updates to the node with the closed-form posterior mean and variance. -/
theorem Network.single_update (mean variance slope offset readingVariance observed : Carrier)
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) :
    (Network.single mean variance positive).update
        ((Network.single mean variance positive).affineReading rfl slope offset readingVariance
          readingPositive) observed =
      Network.single (affineMean mean variance slope offset readingVariance observed)
        (affineVariance variance slope readingVariance)
        (affineVariance_positive positive readingPositive slope) := by
  have updated : (Network.single mean variance positive).update
        ((Network.single mean variance positive).affineReading rfl slope offset readingVariance
          readingPositive) observed =
      Network.single
        (add (sub mean (mul (pairGain variance readingVariance slope)
          (add offset (mul slope mean)))) (mul (pairGain variance readingVariance slope) observed)) _
        (pairConditional_positive positive readingPositive slope) :=
    Network.ext rfl
  have sumNonzero := nonzero_of_positive (pairVariance_positive positive readingPositive slope)
  rw [pairVariance_affine] at sumNonzero
  have posteriorMean :
      add (sub mean (mul (pairGain variance readingVariance slope) (add offset (mul slope mean))))
          (mul (pairGain variance readingVariance slope) observed) =
        affineMean mean variance slope offset readingVariance observed := by
    simp only [pairGain, pairVariance_affine, affineMean]
    real_grind
  rw [updated]
  apply Network.ext
  change [(⟨add (sub mean (mul (pairGain variance readingVariance slope)
        (add offset (mul slope mean)))) (mul (pairGain variance readingVariance slope) observed), [],
      div (mul variance readingVariance) (pairVariance variance readingVariance slope)⟩ : Row)] =
    [⟨affineMean mean variance slope offset readingVariance observed, [],
      affineVariance variance slope readingVariance⟩]
  rw [posteriorMean, pairVariance_affine]
  rfl

theorem affine_measurable (slope offset : Carrier) :
    MeasurableMap borel borel (fun value => add offset (mul slope value)) :=
  measurable_add (MeasurableMap.constant _ borel offset)
    (measurable_mul (MeasurableMap.constant _ borel slope) (MeasurableMap.identity borel))

/-- **Pointwise affine collapse.** The prior density of `μ` times the
likelihood of `y` read through a slope and an offset is the evidence at `y`
times the posterior density of `μ`. -/
theorem affine_collapse_density (mean variance slope offset readingVariance observed value : Carrier)
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) :
    ENNReal.mul (ENNReal.finite (density mean variance value))
        (ENNReal.finite (density (add offset (mul slope value)) readingVariance observed)) =
      ENNReal.mul
        (ENNReal.finite (density (add offset (mul slope mean))
          (add (mul (mul slope slope) variance) readingVariance) observed))
        (ENNReal.finite (density (affineMean mean variance slope offset readingVariance observed)
          (affineVariance variance slope readingVariance) value)) := by
  let network := Network.single mean variance positive
  let observation := network.affineReading rfl slope offset readingVariance readingPositive
  have updated : network.update observation observed =
      Network.single (affineMean mean variance slope offset readingVariance observed)
        (affineVariance variance slope readingVariance)
        (affineVariance_positive positive readingPositive slope) :=
    Network.single_update mean variance slope offset readingVariance observed positive
      readingPositive
  have collapse := observation.collapse_density observed [value]
  rw [updated, Network.single_density, Network.single_density] at collapse
  have reads : add offset (add (mul slope value) zero) = add offset (mul slope value) := by
    real_grind
  change ENNReal.mul _ (ENNReal.finite (density (add offset (add (mul slope value) zero))
      readingVariance observed)) =
    ENNReal.mul (ENNReal.finite (density (add offset (mul slope mean))
      (pairVariance variance readingVariance slope) observed)) _ at collapse
  rw [reads, pairVariance_affine] at collapse
  exact collapse

/-- **Affine score collapse.** Weighting the prior law `N(m, v)` by the
likelihood of `y ~ N(c + h μ, r)` is the evidence at `y` times the posterior
law. -/
theorem affine_score_collapse (mean variance slope offset readingVariance observed : Carrier)
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) :
    (law mean variance).withDensity
        (fun value => ENNReal.finite (density (add offset (mul slope value)) readingVariance observed)) =
      Measure.smul
        (ENNReal.finite (density (add offset (mul slope mean))
          (add (mul (mul slope slope) variance) readingVariance) observed))
        (law (affineMean mean variance slope offset readingVariance observed)
          (affineVariance variance slope readingVariance)) := by
  have likelihoodMeasurable : ENNRealMeasurable borel
      fun value => ENNReal.finite (density (add offset (mul slope value)) readingVariance observed) :=
    ENNRealMeasurable.comp
      (map := fun p : (Carrier × Carrier) × Carrier => ENNReal.finite (density p.1.1 p.1.2 p.2))
      (before := fun value : Carrier => ((add offset (mul slope value), readingVariance), observed))
      density_measurable
      (Space.pair_measurable
        (Space.pair_measurable (affine_measurable slope offset)
          (MeasurableMap.constant borel borel readingVariance))
        (MeasurableMap.constant borel borel observed))
  rw [law_eq_withDensity _ _ positive,
    law_eq_withDensity _ _ (affineVariance_positive positive readingPositive slope),
    Measure.withDensity_withDensity _ (density_measurable_slice _ _) likelihoodMeasurable,
    Measure.smul_withDensity _ _ (density_measurable_slice _ _)]
  exact congrArg _ (funext fun value =>
    affine_collapse_density mean variance slope offset readingVariance observed value positive
      readingPositive)

/-! ### Slope one -/

/-- The posterior mean of a Normal node `N(m, v)` after one reading `y` with
variance `w`. -/
@[expose] def scalarMean (mean variance readingVariance observed : Carrier) : Carrier :=
  div (add (mul mean readingVariance) (mul variance observed)) (add variance readingVariance)

/-- The posterior variance of a Normal node with variance `v` after one reading
with variance `w`. -/
@[expose] def scalarVariance (variance readingVariance : Carrier) : Carrier :=
  div (mul variance readingVariance) (add variance readingVariance)

theorem scalarVariance_positive {variance readingVariance : Carrier}
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) :
    lt zero (scalarVariance variance readingVariance) :=
  div_positive (mul_positive positive readingPositive) (add_positive positive readingPositive)

/-- **Scalar score collapse.** Weighting the prior law `N(m, v)` by the
likelihood of `y ~ N(μ, w)` is the evidence at `y` times the posterior law. -/
theorem scalar_score_collapse (mean variance readingVariance observed : Carrier)
    (positive : lt zero variance) (readingPositive : lt zero readingVariance) :
    (law mean variance).withDensity
        (fun value => ENNReal.finite (density value readingVariance observed)) =
      Measure.smul (ENNReal.finite (density mean (add variance readingVariance) observed))
        (law (scalarMean mean variance readingVariance observed)
          (scalarVariance variance readingVariance)) := by
  have collapse :=
    affine_score_collapse mean variance one zero readingVariance observed positive readingPositive
  have likelihood : (fun value => ENNReal.finite (density (add zero (mul one value))
      readingVariance observed)) = fun value => ENNReal.finite (density value readingVariance observed) :=
    funext fun value => by rw [show add zero (mul one value) = value by real_grind]
  have evidence : add zero (mul one mean) = mean := by real_grind
  have sum : add (mul (mul one one) variance) readingVariance = add variance readingVariance := by
    real_grind
  have meanEq : affineMean mean variance one zero readingVariance observed =
      scalarMean mean variance readingVariance observed := by
    unfold affineMean scalarMean
    rw [sum, show add (mul readingVariance mean) (mul (mul variance one) (sub observed zero)) =
      add (mul mean readingVariance) (mul variance observed) by real_grind]
  have varianceEq : affineVariance variance one readingVariance =
      scalarVariance variance readingVariance := by
    unfold affineVariance scalarVariance
    rw [sum]
  rw [likelihood, evidence, sum, meanEq, varianceEq] at collapse
  exact collapse

/-! ### Predict -/

/-- The Normal law at an affine mean `offset + slope · x` with a fixed
variance, as a kernel of `x`. -/
@[expose] def affineKernel (slope offset variance : Carrier) : Kernel borel borel :=
  Gaussian.kernel.precomp (fun value => (add offset (mul slope value), variance))
    (Space.pair_measurable (affine_measurable slope offset)
      (MeasurableMap.constant _ borel variance))

theorem affineKernel_apply (slope offset variance value : Carrier) :
    affineKernel slope offset variance value = law (add offset (mul slope value)) variance :=
  rfl

/-- The two nodes of one predict step: a node `N(m, v)`, then a node
`N(offset + slope · x, noise)` regressed on it. -/
@[expose] def Network.predictPair (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) : Network :=
  (Network.single mean variance positive).append ⟨offset, [slope], noise⟩ rfl noisePositive

theorem Network.predictPair_law (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    (Network.predictPair mean variance slope offset noise positive noisePositive).law =
      (Gaussian.law mean variance).bind
        ((Row.appendKernel ⟨offset, [slope], noise⟩).precomp (fun value => [value])
          singleton_measurable) := by
  refine (Network.law_append (Network.single mean variance positive) ⟨offset, [slope], noise⟩
    rfl noisePositive).trans ?_
  rw [appendLaw_eq_bind, Network.single_law, Measure.bind_map]

/-- Reversing the pair and dropping the old node leaves the moved node's
marginal. -/
theorem Network.predictPair_marginal (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    ((Network.predictPair mean variance slope offset noise positive noisePositive).reverseAt 0).init =
      Network.single (add offset (mul slope mean)) (pairVariance variance noise slope)
        (pairVariance_positive positive noisePositive slope) :=
  Network.ext rfl

/-- **Scalar predict.** The Normal law `N(m, v)` bound against the kernel
`x ↦ N(offset + slope · x, noise)` is the Normal law at `offset + slope · m`
with variance `slope² v + noise`. -/
theorem scalar_predict (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    (law mean variance).bind (affineKernel slope offset noise) =
      law (add offset (mul slope mean)) (add (mul (mul slope slope) variance) noise) := by
  have kernels : ∀ measurable : MeasurableMap (Space.list borel) (Space.list borel)
        (fun values : List Carrier => List.dropLast (swapAt 0 values)),
      ((Row.appendKernel ⟨offset, [slope], noise⟩).precomp (fun value => [value])
          singleton_measurable).map (fun values => List.dropLast (swapAt 0 values)) measurable =
        (affineKernel slope offset noise).map (fun value => [value]) singleton_measurable := by
    intro measurable
    apply Kernel.ext
    intro value
    change ((Row.appendKernel ⟨offset, [slope], noise⟩) [value]).map _ measurable =
      (law (add offset (mul slope value)) noise).map (fun value => [value]) singleton_measurable
    rw [Row.appendKernel_apply, Measure.map_comp, Row.kernel_apply]
    have meanEq : Row.mean ⟨offset, [slope], noise⟩ [value] = add offset (mul slope value) := by
      change add offset (add (mul slope value) zero) = _
      real_grind
    rw [meanEq]
    exact Measure.map_congr_function _ _ _ (funext fun _ => rfl)
  have marginal :=
    ((Network.predictPair mean variance slope offset noise positive noisePositive).reverseAt
      0).marginal_last (by rw [Network.length_reverseAt]; exact Nat.zero_lt_succ _)
  rw [Network.predictPair_marginal, Network.single_law, ← Network.reverse,
    Network.predictPair_law, Measure.map_comp, Measure.map_bind, kernels,
    ← Measure.map_bind] at marginal
  rw [← pairVariance_affine]
  exact map_singleton_injective marginal


public def affineKernelSFinite (slope offset variance : Carrier) :
    Kernel.IsSFinite (affineKernel slope offset variance) :=
  (Kernel.IsFinite.of_markov fun value => law_isProbability (add offset (mul slope value))
    variance).toSFinite

/-- With the old node fixed at `x`, the pair's new node is the affine Gaussian
kernel at `x`, read as a list of one. -/
theorem Network.predictPair_rootKernel (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) (value : Carrier) :
    (Network.predictPair mean variance slope offset noise positive noisePositive).rootKernel value =
      (affineKernel slope offset noise value).map (fun value => [value]) singleton_measurable := by
  rw [Network.rootKernel_apply]
  have instantiated :
      (Network.predictPair mean variance slope offset noise positive noisePositive).instantiateFirst
          value =
        Network.single (add offset (mul slope value)) noise noisePositive :=
    Network.ext rfl
  rw [instantiated, Network.single_law]
  rfl

/-- The pair's two nodes are the old node's Normal law followed by the affine
Gaussian kernel at it. -/
theorem Network.predictPair_pair (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    (Network.predictPair mean variance slope offset noise positive noisePositive).law.map
        (fun values => (entry values 0, entry values 1))
        (Space.pair_measurable (entry_measurable 0) (entry_measurable 1)) =
      (Gaussian.law mean variance).semiproduct (affineKernel slope offset noise)
        (affineKernelSFinite slope offset noise) := by
  rw [Network.predictPair_law, Measure.map_bind]
  unfold Measure.semiproduct
  congr 1
  apply Kernel.ext
  intro value
  change ((Row.appendKernel ⟨offset, [slope], noise⟩) [value]).map _ _ =
    (Kernel.attach (affineKernel slope offset noise) (affineKernelSFinite slope offset noise)) value
  rw [Row.appendKernel_apply, Measure.map_comp, Row.kernel_apply, Kernel.attach_apply]
  have meanEq : Row.mean ⟨offset, [slope], noise⟩ [value] = add offset (mul slope value) := by
    change add offset (add (mul slope value) zero) = _
    real_grind
  rw [meanEq]
  exact Measure.map_congr_function _ _ _ (funext fun _ => rfl)

/-- Two readings of the pair's law agree when they agree on every list of two. -/
theorem Network.predictPair_map_congr {β : Type} {target : Space β}
    (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) {first second : List Carrier → β}
    (firstMeasurable : MeasurableMap (Space.list borel) target first)
    (secondMeasurable : MeasurableMap (Space.list borel) target second)
    (agree : ∀ value next, first [value, next] = second [value, next]) :
    (Network.predictPair mean variance slope offset noise positive noisePositive).law.map first
        firstMeasurable =
      (Network.predictPair mean variance slope offset noise positive noisePositive).law.map second
        secondMeasurable := by
  refine Network.law_map_congr _ firstMeasurable secondMeasurable fun values counted => ?_
  have two : values.length = 2 := counted
  match values, two with
  | [value, next], _ => exact agree value next

/-- Reversing the pair gives the pair rooted at the new node: its marginal,
then the old node regressed on it with gain `k = v a / (a² v + q)`. -/
theorem Network.predictPair_reverseAt (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    (Network.predictPair mean variance slope offset noise positive noisePositive).reverseAt 0 =
      Network.predictPair (add offset (mul slope mean)) (pairVariance variance noise slope)
        (pairGain variance noise slope)
        (sub mean (mul (pairGain variance noise slope) (add offset (mul slope mean))))
        (div (mul variance noise) (pairVariance variance noise slope))
        (pairVariance_positive positive noisePositive slope)
        (pairConditional_positive positive noisePositive slope) :=
  Network.ext rfl

/-- **The pair reversed.** `x ~ N(m, v)` then `z ~ N(c + a x, q)`, read as
`(z, x)`, is `z ~ N(c + a m, a² v + q)` then `x ~ N(m + k (z - c - a m), v q / (a² v + q))`
with `k = v a / (a² v + q)`. The left side lists `(z, x)` by swapping the pair
`(x, z)`; the right side draws `z` first. -/
theorem Network.predictPair_reverse (mean variance slope offset noise : Carrier)
    (positive : lt zero variance) (noisePositive : lt zero noise) :
    ((Gaussian.law mean variance).semiproduct (affineKernel slope offset noise)
        (affineKernelSFinite slope offset noise)).map (fun value => (value.2, value.1))
        (Space.swap_measurable borel borel) =
      (Gaussian.law (add offset (mul slope mean)) (pairVariance variance noise slope)).semiproduct
        (affineKernel (pairGain variance noise slope)
          (sub mean (mul (pairGain variance noise slope) (add offset (mul slope mean))))
          (affineVariance variance slope noise))
        (affineKernelSFinite (pairGain variance noise slope)
          (sub mean (mul (pairGain variance noise slope) (add offset (mul slope mean))))
          (affineVariance variance slope noise)) := by
  have conditional : div (mul variance noise) (pairVariance variance noise slope) =
      affineVariance variance slope noise := by
    unfold affineVariance
    rw [pairVariance_affine]
  have reversed := Network.predictPair_pair (add offset (mul slope mean))
    (pairVariance variance noise slope) (pairGain variance noise slope)
    (sub mean (mul (pairGain variance noise slope) (add offset (mul slope mean))))
    (div (mul variance noise) (pairVariance variance noise slope))
    (pairVariance_positive positive noisePositive slope)
    (pairConditional_positive positive noisePositive slope)
  rw [← Network.predictPair_reverseAt mean variance slope offset noise positive noisePositive,
    ← Network.reverse, Measure.map_comp, conditional] at reversed
  rw [← reversed,
    ← Network.predictPair_pair mean variance slope offset noise positive noisePositive,
    Measure.map_comp]
  exact Network.predictPair_map_congr _ _ _ _ _ _ _ _ _ fun _ _ => rfl

end

end

end Probability.Analysis.Gaussian
