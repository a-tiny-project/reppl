module

public import Probability.Measure.Normalization
public import Probability.Measure.Kernel.Basic
meta import Trust.Claim

@[expose] public section

/-! Positive finite total mass is the numerical normalization certificate of a
kernel. It is independent of Church source syntax and sampling plans. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Mass

open Probability.Measure Probability.Real

/-- The unnormalized mass of a source, with the positivity that makes the
quotient defined. It is the normalized projection's premise written as a number: a
normalizable measure is exactly one whose total mass is finite and nonzero. -/
@[trust_claim] structure UnnormalizedMass {inputs outputs : Type}
    {source : Space inputs} {target : Space outputs} (kernel : Kernel source target) : Type where
  mass : inputs → NNReal
  total : ∀ input, kernel input Set.univ = ENNReal.finite (mass input)
  positive : ∀ input, mass input ≠ NNReal.zero

/-- Positive finite mass makes each measure in the kernel normalizable. -/
@[trust_claim] theorem UnnormalizedMass.normalizable {inputs outputs : Type} {source : Space inputs}
    {target : Space outputs} {kernel : Kernel source target} (weights : UnnormalizedMass kernel)
    (input : inputs) : Measure.IsNormalizable (kernel input) :=
  .of_finite_mass (weights.total input) (weights.positive input)

/-- Equal kernels have the same positive finite mass certificate. -/
@[trust_claim] def UnnormalizedMass.transport {inputs outputs : Type} {source : Space inputs}
    {target : Space outputs} {kernel replacement : Kernel source target}
    (weights : UnnormalizedMass kernel) (same : kernel = replacement) :
    UnnormalizedMass replacement :=
  same ▸ weights

end RePPL.Inference.Exact.Mass
