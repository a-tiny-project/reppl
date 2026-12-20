module
public import RePPL.Api
public import RePPL.Ch.Carrier.Stock.Compound

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Distributions.Count
public import Probability.Analysis.Count.Multinomial
public import Probability.Measure.Product.Countable
public import Probability.Measure.Real.Lebesgue
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Lebesgue.Extensionality
public import RePPL.Ch.Meaning.Space.Comparison
public import Probability.Measure.Kernel.RadonNikodym.Basic
meta import Trust.Claim

@[expose] public section

/-! # The multinomial law

`n` draws from `count + 1` lanes, each lane read at its share of the weights,
give the counts `x` with mass `n! / ∏ xᵢ! · ∏ pᵢ^xᵢ` when the counts total `n`
and zero otherwise: Probability's multinomial law, carried from `Fin (count + 1)`
to the tensor's index (`kernel_apply`). The weights the draw reads are its own
at positive total and one per lane at total zero, as Categorical reads them, so
zero total gives the uniform law (`kernel_zero`).

The same law is the chain of conditional binomials: lane `0` draws its count at
its share, and the rest draw from what remains, `n - x₀` by truncated
subtraction, at the remaining weights (`kernel_chain`). A sampler that calls
`binomial` once per lane cites that equation. The sampler needs the loop that
carries state, so until then the mass certificate is stated over the kernel
itself, against the stock tensor reference, and nothing registers it under
`@[church]`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Multinomial.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Countable RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Count.Multinomial (weightTotal normalize law chain)

variable (count : Nat)

/-- The block's own context: the weights above the number of draws. -/
theorem multinomialEnvironment :
    Carrier.Space.FirstOrderContext [.tensor [count + 1] (.real .nonneg), .nat] :=
  ⟨.tensor [count + 1] (.real .nonneg), .nat, True.intro⟩

/-! ### The weights the draw reads -/

/-- The weights as reals, lane by lane. -/
noncomputable def readWeights (weights : Shape.Index [count + 1] → NNReal) :
    Fin (count + 1) → Carrier :=
  fun lane => NNReal.toReal (weights (lane, ()))

/-- The weights the draw reads: its own at positive total, and one per lane at
total zero. -/
noncomputable def laneWeights (weights : Shape.Index [count + 1] → NNReal) :
    Fin (count + 1) → Carrier := by
  classical
  exact fun lane => if weightTotal (count + 1) (readWeights count weights) = zero then one
    else readWeights count weights lane

/-- Each lane's probability: its share of the weights the draw reads. -/
noncomputable def probabilities (weights : Shape.Index [count + 1] → NNReal) :
    Fin (count + 1) → Carrier :=
  normalize (laneWeights count weights)

theorem laneWeights_nonnegative (weights : Shape.Index [count + 1] → NNReal)
    (lane : Fin (count + 1)) : le zero (laneWeights count weights lane) := by
  unfold laneWeights
  split
  · exact one_nonnegative
  · exact (weights (lane, ())).property

/-- The weights the draw reads have positive total. -/
theorem laneWeights_positive (weights : Shape.Index [count + 1] → NNReal) :
    lt zero (weightTotal (count + 1) (laneWeights count weights)) := by
  have nonnegative := Probability.Analysis.Count.Multinomial.weightTotal_nonnegative
    (laneWeights_nonnegative count weights)
  refine ⟨nonnegative, fun below => ?_⟩
  have vanishes : weightTotal (count + 1) (laneWeights count weights) = zero :=
    le_antisymm below nonnegative
  by_cases total : weightTotal (count + 1) (readWeights count weights) = zero
  · have ones : laneWeights count weights = fun _ => one := by
      unfold laneWeights
      exact funext fun _ => ite_eq_left total
    rw [ones] at vanishes
    have rest := Probability.Analysis.Count.Multinomial.weightTotal_nonnegative (count := count)
      (weights := fun _ : Fin count => one) (fun _ => one_nonnegative)
    have above := add_le_add (le_refl one) rest
    rw [add_zero] at above
    have positive : lt zero (weightTotal (count + 1) fun _ => one) :=
      lt_of_lt_of_le one_positive above
    exact positive.right (by rw [vanishes]; exact le_refl zero)
  · have own : laneWeights count weights = readWeights count weights := by
      unfold laneWeights
      exact funext fun _ => ite_eq_right total
    rw [own] at vanishes
    exact total vanishes

/-! ### Measurability -/

/-- The space of weights. -/
abbrev weightSpace : Space (Shape.Index [count + 1] → NNReal) :=
  Space.pi fun _ : Shape.Index [count + 1] => Carrier.Space.realSpace .nonneg

/-- The space of counts on the tensor's index. -/
abbrev countSpace : Space (Shape.Index [count + 1] → Nat) :=
  Space.pi fun _ : Shape.Index [count + 1] => Space.discrete Nat

theorem readWeights_measurable (lane : Fin (count + 1)) :
    MeasurableMap (weightSpace count) borel (fun weights => readWeights count weights lane) :=
  MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .nonneg)
    (Space.coordinate_measurable
      (fun _ : Shape.Index [count + 1] => Carrier.Space.realSpace .nonneg) (lane, ()))

theorem laneWeights_measurable (lane : Fin (count + 1)) :
    MeasurableMap (weightSpace count) borel (fun weights => laneWeights count weights lane) :=
  measurable_piecewise
    (region := fun weights => weightTotal (count + 1) (readWeights count weights) = zero)
    (Probability.Analysis.Count.Multinomial.weightTotal_measurable (count + 1)
      (readWeights_measurable count) (measurable_singleton zero))
    (MeasurableMap.constant _ borel one) (readWeights_measurable count lane)

theorem probabilities_measurable :
    MeasurableMap (weightSpace count) (Space.pi fun _ : Fin (count + 1) => borel)
      (probabilities count) :=
  Space.pi_measurable fun lane =>
    measurable_div (laneWeights_measurable count lane)
      (Probability.Analysis.Count.Multinomial.weightTotal_measurable (count + 1)
        (laneWeights_measurable count))

/-- Counts on the tensor's index read as counts on `Fin (count + 1)`. -/
def untransport (counts : Shape.Index [count + 1] → Nat) : Fin (count + 1) → Nat :=
  fun lane => counts (lane, ())

/-- Counts on `Fin (count + 1)` laid out on the tensor's index, as the stock
tensor reference lays them out. -/
def transport (counts : Fin (count + 1) → Nat) : Shape.Index [count + 1] → Nat :=
  fun index => counts index.1

theorem transport_measurable :
    MeasurableMap (Probability.Analysis.Count.Multinomial.space (count + 1)) (countSpace count)
      (transport count) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Fin (count + 1) => Space.discrete Nat) index.1

/-! ### The kernel -/

/-- The multinomial mass at weights, a number of draws and counts, as an
extended real. -/
noncomputable def density
    (input : Env Carrier.Base.base [.tensor [count + 1] (.real .nonneg), .nat])
    (counts : Shape.Index [count + 1] → Nat) : ENNReal :=
  ENNReal.finite (Probability.Analysis.Count.Multinomial.mass input.2.1
    (probabilities count input.1) (untransport count counts))

/-- The code that makes counts and a number of draws countable. -/
private def keyCode (key : (Fin (count + 1) → Nat) × Nat) : Nat :=
  Probability.Countable.Pair.encode
    (Probability.Countable.Pair.encodeTuple (count + 1) key.1, key.2)

private theorem keyCode_injective : Function.Injective (keyCode count) := by
  intro ⟨firstCounts, firstTrials⟩ ⟨secondCounts, secondTrials⟩ same
  have both := Probability.Countable.Pair.encode_injective same
  injection both with counts trials
  have sameCounts : firstCounts = secondCounts :=
    Probability.Countable.Pair.encodeTuple_injective (count + 1) counts
  have sameTrials : firstTrials = secondTrials := trials
  rw [sameCounts, sameTrials]

/-- The mass is jointly measurable: it is measurable in the weights at each
count and number of draws, and those are countable. -/
@[trust_claim] theorem density_measurable :
    ENNRealMeasurable (Space.product (multinomialEnvironment count).space (countSpace count))
      (fun pair => density count pair.1 pair.2) := by
  have reading : MeasurableMap
      (Space.product (multinomialEnvironment count).space (countSpace count))
      (Space.product (Probability.Analysis.Count.Multinomial.space (count + 1))
        (Space.discrete Nat))
      (fun pair : Env Carrier.Base.base [.tensor [count + 1] (.real .nonneg), .nat] ×
          (Shape.Index [count + 1] → Nat) =>
            (untransport count pair.2, pair.1.2.1)) :=
    Space.pair_measurable
      (Space.pi_measurable fun lane =>
        MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : Shape.Index [count + 1] => Space.discrete Nat)
            (lane, ()))
          (Space.second_measurable _ _))
      (MeasurableMap.comp (Space.first_measurable _ _)
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
  have key : MeasurableMap (Space.product (multinomialEnvironment count).space (countSpace count))
      (Space.discrete ((Fin (count + 1) → Nat) × Nat))
      (fun pair : Env Carrier.Base.base [.tensor [count + 1] (.real .nonneg), .nat] ×
          (Shape.Index [count + 1] → Nat) =>
            (untransport count pair.2, pair.1.2.1)) := by
    refine Probability.Analysis.Count.Multinomial.measurable_of_fibers (keyCode count)
      (keyCode_injective count) fun value => ?_
    have same : (fun pair : Env Carrier.Base.base [.tensor [count + 1] (.real .nonneg), .nat] ×
          (Shape.Index [count + 1] → Nat) =>
            (untransport count pair.2, pair.1.2.1) = value) =
        Set.preimage (fun pair => (untransport count pair.2, pair.1.2.1))
          (Set.product (Set.singleton value.1) (fun trials => trials = value.2)) :=
      Set.ext fun pair =>
        ⟨fun hit => ⟨congrArg Prod.fst hit, congrArg Prod.snd hit⟩, fun hit => by
          have sameCounts : untransport count pair.2 = value.1 := hit.1
          have sameTrials : pair.1.2.1 = value.2 := hit.2
          rw [sameCounts, sameTrials]
          rfl⟩
    rw [same]
    exact reading (Space.product_set_measurable _ _
      (Probability.Analysis.Count.Multinomial.singleton_measurable value.1) True.intro)
  exact ENNRealMeasurable.of_measurableMap (MeasurableMap.comp
    (MeasurableMap.uncurry_of_countable_first (source := weightSpace count) (target := ennrealBorel)
      (keyCode count) (keyCode_injective count)
      (function := fun (key : (Fin (count + 1) → Nat) × Nat) weights =>
        ENNReal.ofReal
          (Probability.Analysis.Count.Multinomial.term key.2 (probabilities count weights) key.1))
      (fun key =>
        ENNRealMeasurable.measurableMap (ENNRealMeasurable.comp
          Probability.Measure.Real.ofReal_measurable
          (MeasurableMap.comp (Probability.Analysis.Count.Multinomial.term_measurable key.2 key.1)
            (probabilities_measurable count)))))
    (Space.pair_measurable key
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))))

/-- The stock tensor reference on `ℕ^[count + 1]`. -/
noncomputable abbrev reference : Measure (countSpace count) :=
  ((Carrier.Stock.Discrete.discrete Enumeration.nat).tensor [count + 1]).measure

/-- The stock finite power of `ℕ` is Probability's counting measure on tuples. -/
theorem finPower_counting :
    ∀ extent : Nat,
      ((Carrier.Stock.Discrete.discrete Enumeration.nat).finPower extent).measure =
        Probability.Analysis.Count.Multinomial.counting extent
  | 0 => rfl
  | extent + 1 => by
      show (Measure.prod (Carrier.Stock.Discrete.discrete Enumeration.nat).measure
            ((Carrier.Stock.Discrete.discrete Enumeration.nat).finPower extent).measure
            ((Carrier.Stock.Discrete.discrete Enumeration.nat).finPower extent).finite).map
          _ _ =
        (Measure.prod Measure.counting (Probability.Analysis.Count.Multinomial.reference extent).1
            (Probability.Analysis.Count.Multinomial.reference extent).2).map
          _ _
      rw [Measure.prod_congr_right _ _ (Probability.Analysis.Count.Multinomial.reference extent).2
          (finPower_counting extent),
        RePPL.Distributions.Count.counting_stock]
      rfl

/-- The stock tensor reference is counting on tuples, laid out on the index. -/
theorem reference_eq :
    reference count =
      (Probability.Analysis.Count.Multinomial.counting (count + 1)).map (transport count)
        (transport_measurable count) := by
  show (((Carrier.Stock.Discrete.discrete Enumeration.nat).finPower (count + 1)).measure).map _ _ =
    _
  rw [finPower_counting]
  rfl

/-- Probability distribution for the vector of category counts obtained across
`trials` independent categorical draws with category weights `weights` (the
*Multinomial* distribution), modeling multi-choice response histograms or word
counts.

Semantic specification kernel (`noncomputable`) from `(weights, trials)` to
static-length tensors of natural counts `countSpace count`, defined by weighting
the discrete tensor counting measure by the multinomial probability mass
function.

**Obligations.** Coincides with the `Probability` multinomial law at every
nonnegative weight tensor and draw count (`kernel_apply`).

**Surface spelling.** Referenced in semantic proofs and density specifications
as `RePPL.Distributions.Multinomial.Law.kernel`. -/
@[api distributions, trust_claim] noncomputable def kernel :
    Kernel (multinomialEnvironment count).space (countSpace count) :=
  Kernel.withDensity (Kernel.const (multinomialEnvironment count).space (reference count))
    (Kernel.IsSFinite.const _
      ((Carrier.Stock.Discrete.discrete Enumeration.nat).tensor [count + 1]).finite)
    (density count) (density_measurable count)

/-- At every weights and number of draws the kernel is Probability's multinomial
law at the lanes' shares, laid out on the tensor's index. -/
@[trust_claim] theorem kernel_apply (weights : Shape.Index [count + 1] → NNReal) (trials : Nat) :
    kernel count (weights, (trials, ())) =
      (law trials (probabilities count weights)).map (transport count)
        (transport_measurable count) := by
  show (reference count).withDensity (density count (weights, (trials, ()))) = _
  have fiber : ENNRealMeasurable (countSpace count) (density count (weights, (trials, ()))) :=
    ENNRealMeasurable.comp (map := fun pair => density count pair.1 pair.2)
      (before := fun counts => ((weights, (trials, ())), counts)) (density_measurable count)
      (Space.pair_measurable
        (MeasurableMap.constant (countSpace count) (multinomialEnvironment count).space
          (weights, (trials, ())))
        (MeasurableMap.identity (countSpace count)))
  rw [reference_eq, ← Measure.map_withDensity _ _ _ fiber]
  rfl

/-- The kernel is the chain of conditional binomials over the weights the draw
reads. -/
@[trust_claim] theorem kernel_chain (weights : Shape.Index [count + 1] → NNReal) (trials : Nat) :
    kernel count (weights, (trials, ())) =
      (chain count trials (laneWeights count weights)).map (transport count)
        (transport_measurable count) := by
  rw [kernel_apply,
    Probability.Analysis.Count.Multinomial.chain_eq_law count trials (laneWeights count weights)
      (laneWeights_nonnegative count weights) (Or.inl (laneWeights_positive count weights))]
  rfl

/-- At zero total every lane has the same share. -/
@[trust_claim] theorem kernel_zero (weights : Shape.Index [count + 1] → NNReal) (trials : Nat)
    (total : weightTotal (count + 1) (readWeights count weights) = zero) :
    kernel count (weights, (trials, ())) =
      (law trials (normalize fun _ : Fin (count + 1) => one)).map (transport count)
        (transport_measurable count) := by
  have ones : laneWeights count weights = fun _ => one := by
    unfold laneWeights
    exact funext fun _ => ite_eq_left total
  rw [kernel_apply]
  unfold probabilities
  rw [ones]

/-- Every multinomial law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability
    (input : Env Carrier.Base.base [.tensor [count + 1] (.real .nonneg), .nat]) :
    Measure.IsProbability (kernel count input) := by
  obtain ⟨weights, trials, ⟨⟩⟩ := input
  refine (congrArg Measure.IsProbability (kernel_apply count weights trials)).mpr ?_
  exact Measure.IsProbability.map
    (Probability.Analysis.Count.Multinomial.law_isProbability trials (laneWeights count weights)
      (laneWeights_nonnegative count weights) (laneWeights_positive count weights))
    _ (transport_measurable count)

/-- The multinomial law at weights and a number of draws, as a quasi-Borel
probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.tensor [count + 1] (.real .nonneg), .nat])
      (laws .prob (space (.tensor [count + 1] .nat))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map
      (ofAtomic (Syntax.FirstOrder.tensor [count + 1] Syntax.FirstOrder.nat)))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Probability.StandardBorel.ofGiryHom (Syntax.FirstOrder.standardBorel
        (Syntax.FirstOrder.tensor [count + 1] Syntax.FirstOrder.nat)))
      (QuasiBorel.Hom.comp
        (Carrier.Law.Giry.giryKernelValue (kernel count) (kernel_isProbability count))
        (Meaning.FirstOrder.Values.toAtomicEnvironmentHom (multinomialEnvironment count))))

/-- The multinomial mass is the kernel's density against the stock tensor
reference, by the kernel's construction. -/
@[trust_claim] noncomputable def massCertificate :
    Kernel.RadonNikodymDerivative (kernel count)
      (Kernel.const (multinomialEnvironment count).space (reference count)) where
  density := density count
  density_measurable := density_measurable count
  reconstruct _ := rfl

end RePPL.Distributions.Multinomial.Law
