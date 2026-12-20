module

public import RePPL.Api
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Distributions.Count
public import Probability.Analysis.Count.Binomial
public import Probability.Measure.Product.Countable
public import Probability.Countable.Bijection
public import Probability.Measure.Kernel.RadonNikodym.Basic
meta import Trust.Claim

@[expose] public section

/-! # The binomial law

`n` trials that each succeed with probability `p` give `k` successes with mass
`C(n, k) p^k (1 - p)^(n - k)`: Probability's binomial law (`kernel_apply`). At
`p = 0` and `p = 1` the law is the point mass at `0` and at `n`, the evident
reading of trials that never and always succeed (`kernel_zero`, `kernel_one`).

The kernel reads its parameters in the context a call `binomial n p` would
bind, the probability above the trial count, so a sampler's law theorem states
`meaning binomial safe input = value input`. That sampler needs a loop that
carries state and lands with it. Until then the block has no program, so its
mass certificate is stated over the kernel itself, against the stock counting
reference, and nothing registers it under `@[church]`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Binomial.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Countable RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-- The block's own context: the success probability above the trial count. -/
theorem binomialEnvironment : Carrier.Space.FirstOrderContext [.real .unitInterval, .nat] :=
  ⟨.real .unitInterval, .nat, True.intro⟩

/-- The binomial mass at a probability and a trial count, as an extended real. -/
noncomputable def density (input : Env Carrier.Base.base [.real .unitInterval, .nat])
    (successes : Nat) : ENNReal :=
  ENNReal.finite (Probability.Analysis.Count.Binomial.mass input.2.1 input.1.val successes)

/-- The mass is jointly measurable: it is measurable in the probability at each
pair of counts, and the counts are countable. -/
@[trust_claim] theorem density_measurable :
    ENNRealMeasurable (Space.product binomialEnvironment.space (Space.discrete Nat))
      (fun pair => density pair.1 pair.2) := by
  have counts : MeasurableMap (Space.product (Space.discrete Nat) (Space.discrete Nat))
      (Space.discrete (Nat × Nat)) (fun pair : Nat × Nat => (pair.1, pair.2)) :=
    MeasurableMap.uncurry_of_countable_first (source := Space.discrete Nat)
      (target := Space.discrete (Nat × Nat)) id (fun _ _ same => same)
      (function := fun trials successes => (trials, successes))
      (fun _ => MeasurableMap.from_discrete _ _)
  have reorder : MeasurableMap (Space.product binomialEnvironment.space (Space.discrete Nat))
      (Space.product (Space.discrete (Nat × Nat)) unitBorel)
      (fun pair : Env Carrier.Base.base [.real .unitInterval, .nat] × Nat =>
        ((pair.1.2.1, pair.2), pair.1.1)) :=
    Space.pair_measurable
      (MeasurableMap.comp counts
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
          (Space.second_measurable _ _)))
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
  exact ENNRealMeasurable.of_measurableMap (MeasurableMap.comp
    (MeasurableMap.uncurry_of_countable_first (source := unitBorel) (target := ennrealBorel)
      Probability.Countable.Pair.encode
      (fun _ _ same => Probability.Countable.Pair.encode_injective same)
      (function := fun (counts : Nat × Nat) (success : UnitInterval) =>
        ENNReal.ofReal (Probability.Analysis.Count.Binomial.term counts.1 success.val counts.2))
      (fun counts =>
        ENNRealMeasurable.measurableMap (ENNRealMeasurable.comp
          Probability.Measure.Real.ofReal_measurable
          (MeasurableMap.comp
            (Probability.Analysis.Count.Binomial.term_measurable counts.1 counts.2)
            unitInclusion_measurable))))
    reorder)

/-- Probability distribution for the total number of successes observed across
`trials` independent yes/no trials that each succeed with probability `success`
(the *Binomial* distribution).

Semantic specification kernel (`noncomputable`) from `(success, trials)` to
discrete natural counts `Space.discrete Nat`, defined by weighting the counting
reference measure on `ℕ` by the binomial probability mass function.

**Obligations.** Verified against the `Probability` binomial law at every
`success : UnitInterval` and `trials : Nat` via `kernel_apply`, and certified
normalized via `kernel_isProbability`.

**Surface spelling.** Referenced in semantic proofs and density requests as
`RePPL.Distributions.Binomial.Law.kernel`. -/
@[api distributions, trust_claim] noncomputable def kernel : Kernel binomialEnvironment.space (Space.discrete Nat) :=
  Kernel.withDensity
    (Kernel.const binomialEnvironment.space
      (Carrier.Stock.Discrete.discrete Enumeration.nat).measure)
    (Kernel.IsSFinite.const _ (Carrier.Stock.Discrete.discrete Enumeration.nat).finite) density
    density_measurable

/-- At every probability and trial count the kernel is Probability's binomial law. -/
@[trust_claim] theorem kernel_apply (success : UnitInterval) (trials : Nat) :
    kernel (success, (trials, ())) =
      Probability.Analysis.Count.Binomial.law trials success.val := by
  show (Carrier.Stock.Discrete.discrete Enumeration.nat).measure.withDensity
      (density (success, (trials, ()))) = _
  rw [RePPL.Distributions.Count.counting_stock]
  rfl

/-- Every binomial law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability
    (input : Env Carrier.Base.base [.real .unitInterval, .nat]) :
    Measure.IsProbability (kernel input) := by
  obtain ⟨success, trials, ⟨⟩⟩ := input
  exact (congrArg Measure.IsProbability (kernel_apply success trials)).mpr
    (Probability.Analysis.Count.Binomial.law_isProbability success.property.1 success.property.2
      trials)

/-- Trials that never succeed give no successes. -/
@[trust_claim] theorem kernel_zero (trials : Nat) :
    kernel (unitZero, (trials, ())) = Measure.dirac _ 0 := by
  rw [kernel_apply]
  exact Probability.Analysis.Count.Binomial.law_zero trials

/-- Trials that always succeed give `n` successes. -/
@[trust_claim] theorem kernel_one (trials : Nat) :
    kernel (unitOne, (trials, ())) = Measure.dirac _ trials := by
  rw [kernel_apply]
  exact Probability.Analysis.Count.Binomial.law_one trials

/-- The binomial law at a probability and a trial count, as a quasi-Borel
probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.real .unitInterval, .nat]) (laws .prob (space .nat)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel Syntax.FirstOrder.nat))
    (QuasiBorel.Hom.comp (Carrier.Law.Giry.giryKernelValue kernel kernel_isProbability)
      (Meaning.FirstOrder.Values.toAtomicEnvironmentHom binomialEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [.real .unitInterval, .nat]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel Syntax.FirstOrder.nat) (value input)).val =
      kernel (Meaning.FirstOrder.Values.toAtomicEnvironment binomialEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

/-- The binomial mass is the kernel's density against the stock counting
reference, by the kernel's construction. -/
@[trust_claim] noncomputable def massCertificate :
    Kernel.RadonNikodymDerivative kernel
      (Kernel.const binomialEnvironment.space
        (Carrier.Stock.Discrete.discrete Enumeration.nat).measure) where
  density := density
  density_measurable := density_measurable
  reconstruct _ := rfl

end RePPL.Distributions.Binomial.Law
