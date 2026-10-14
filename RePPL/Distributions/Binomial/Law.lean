import RePPL.Ch.Surface
import RePPL.Ch.HigherOrder.Primitive
import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Distributions.Count
import Problib.Analysis.Count.Binomial
import Problib.Measure.Product.Countable
import Problib.Countable.Bijection
import Problib.Measure.Kernel.RadonNikodym.Basic
import Trust.Claim

/-! # The binomial law

`n` trials that each succeed with probability `p` give `k` successes with mass
`C(n, k) p^k (1 - p)^(n - k)`: Problib's binomial law (`kernel_apply`). At
`p = 0` and `p = 1` the law is the point mass at `0` and at `n`, the evident
reading of trials that never and always succeed (`kernel_zero`, `kernel_one`).

The kernel reads its parameters in the context a call `binomial n p` would
bind, the probability above the trial count, so a sampler's law theorem states
`interpret binomial _ input = value input`. That sampler needs a loop that
carries state and lands with it. Until then the block has no program, so its
mass certificate is stated over the kernel itself, against the stock counting
reference, and nothing registers it under `@[church]`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Binomial

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real

/-- The block's own context: the success probability above the trial count. -/
theorem binomialEnvironment : Semantics.FirstOrderContext [.unitInterval, .nat] :=
  ⟨.unitInterval, .nat, True.intro⟩

/-- The binomial mass at a probability and a trial count, as an extended real. -/
noncomputable def density (input : Env Semantics.base [.unitInterval, .nat]) (successes : Nat) :
    ENNReal :=
  ENNReal.finite (Problib.Analysis.Count.Binomial.mass input.2.1 input.1.val successes)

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
      (fun pair : Env Semantics.base [.unitInterval, .nat] × Nat =>
        ((pair.1.2.1, pair.2), pair.1.1)) :=
    Space.pair_measurable
      (MeasurableMap.comp counts
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
          (Space.second_measurable _ _)))
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
  exact ENNRealMeasurable.of_measurableMap (MeasurableMap.comp
    (MeasurableMap.uncurry_of_countable_first (source := unitBorel)
      (target := ennrealBorel) Problib.Countable.Pair.encode
      (fun _ _ same => Problib.Countable.Pair.encode_injective same)
      (function := fun (counts : Nat × Nat) (success : UnitInterval) => ENNReal.ofReal
        (Problib.Analysis.Count.Binomial.term counts.1 success.val counts.2))
      (fun counts => ENNRealMeasurable.measurableMap
        (ENNRealMeasurable.comp Problib.Measure.Real.ofReal_measurable
          (MeasurableMap.comp (Problib.Analysis.Count.Binomial.term_measurable counts.1 counts.2)
            unitInclusion_measurable))))
    reorder)

/-- The binomial kernel from a probability and a trial count to counts: the
stock counting reference with the binomial mass as its density. -/
@[trust_claim] noncomputable def kernel : Kernel binomialEnvironment.space (Space.discrete Nat) :=
  Kernel.withDensity
    (Kernel.const binomialEnvironment.space (Stock.discrete Enumeration.nat).measure)
    (Kernel.IsSFinite.const _ (Stock.discrete Enumeration.nat).finite)
    density density_measurable

/-- At every probability and trial count the kernel is Problib's binomial law. -/
@[trust_claim] theorem kernel_apply (success : UnitInterval) (trials : Nat) :
    kernel (success, (trials, ())) = Problib.Analysis.Count.Binomial.law trials success.val := by
  show (Stock.discrete Enumeration.nat).measure.withDensity (density (success, (trials, ()))) = _
  rw [RePPL.Distributions.Count.counting_stock]
  rfl

/-- Every binomial law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (input : Env Semantics.base [.unitInterval, .nat]) :
    Measure.IsProbability (kernel input) := by
  obtain ⟨success, trials, ⟨⟩⟩ := input
  rw [kernel_apply]
  exact Problib.Analysis.Count.Binomial.law_isProbability success.property.1 success.property.2 trials

/-- Trials that never succeed give no successes. -/
@[trust_claim] theorem kernel_zero (trials : Nat) :
    kernel (unitZero, (trials, ())) = Measure.dirac _ 0 := by
  rw [kernel_apply]
  exact Problib.Analysis.Count.Binomial.law_zero trials

/-- Trials that always succeed give `n` successes. -/
@[trust_claim] theorem kernel_one (trials : Nat) :
    kernel (unitOne, (trials, ())) = Measure.dirac _ trials := by
  rw [kernel_apply]
  exact Problib.Analysis.Count.Binomial.law_one trials

/-- The binomial law at a probability and a trial count, as a quasi-Borel
probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.unitInterval, .nat]) (laws .prob (space .nat)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.nat))
    (QuasiBorel.Hom.comp (Semantics.giryKernelValue kernel kernel_isProbability)
      (HigherOrder.toAtomicEnvironmentHom binomialEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [.unitInterval, .nat]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.nat) (value input)).val =
      kernel (HigherOrder.toAtomicEnvironment binomialEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

/-- The binomial mass is the kernel's density against the stock counting
reference, by the kernel's construction. -/
@[trust_claim] noncomputable def massCertificate :
    Kernel.RadonNikodymDerivative kernel
      (Kernel.const binomialEnvironment.space (Stock.discrete Enumeration.nat).measure) where
  density := density
  density_measurable := density_measurable
  reconstruct _ := rfl

end RePPL.Distributions.Binomial
