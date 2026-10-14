import Problib.Measure.Decomposition.RadonNikodym.SFiniteReference
import Problib.Measure.Kernel.Randomization.StandardBorel
import RePPL.Ch.Semantics
import RePPL.Metatheory
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Metatheory

open Problib.Measure

universe u v

/-- Uniform randomization existence for probability kernels with standard-Borel result spaces. -/
@[trust_claim] def StandardBorelUniformRandomization : Prop :=
  ∀ (alpha : Type u) (beta : Type v) (source : Space alpha) (target : Space beta)
    (kernel : Kernel source target), StandardBorel target →
    (∀ input, Measure.IsProbability (kernel input)) → Nonempty (Kernel.Randomizer kernel)

/-- Proves standard-Borel Uniform randomization using `Kernel.Randomizer.ofStandardBorel`. -/
@[trust_claim] theorem standardBorelUniformRandomization : StandardBorelUniformRandomization.{u, v} :=
  fun _ _ _ _ kernel presentation normalized =>
    ⟨Kernel.Randomizer.ofStandardBorel kernel presentation normalized⟩

/-- Measure-level Radon-Nikodym density existence for s-finite target and reference measures
under zero-infinity absolute continuity. Not joint kernel-level selection. -/
def SFiniteMeasureRadonNikodym : Prop :=
  ∀ (alpha : Type u) (space : Space alpha) (target reference : Measure space),
    Measure.SFinite target → Measure.SFinite reference →
    Measure.ZeroInfinityAbsolutelyContinuous target reference →
    Nonempty (Measure.RadonNikodymDerivative target reference)

/-- Disintegration existence for compatible s-finite disintegration problems
with standard-Borel conditioned space and arbitrary parameter space. -/
def CompatibleSFiniteDisintegration : Prop :=
  ∀ (alpha : Type u) (beta : Type v) (source : Space alpha) (parameter : Space beta)
    (problem : Ch.Semantics.DisintegrationProblem source parameter),
    Nonempty (Measure.Disintegration problem.joint)

/-- Proves measure-level Radon-Nikodym existence using `ofSFiniteReference`. -/
@[trust_claim] theorem sFiniteMeasureRadonNikodym : SFiniteMeasureRadonNikodym.{u} :=
  fun _ _ _ _ targetFinite referenceFinite continuous =>
    ⟨Measure.RadonNikodymDerivative.ofSFiniteReference targetFinite referenceFinite continuous⟩

/-- Proves compatible s-finite disintegration using `DisintegrationProblem.solve`. -/
@[trust_claim] theorem compatibleSFiniteDisintegration : CompatibleSFiniteDisintegration.{u, v} :=
  fun _ _ _ _ problem => ⟨problem.solve⟩

/-- Instantiates `ContinuousBoundary` with the three proved analytic propositions,
retaining only `MeasurableFactorization` as an explicit caller hypothesis. -/
@[trust_claim] theorem measureContinuousBoundary {MeasurableFactorization : Prop}
    (factorization : MeasurableFactorization) :
    ContinuousBoundary StandardBorelUniformRandomization.{u, v} SFiniteMeasureRadonNikodym.{u}
      CompatibleSFiniteDisintegration.{u, v} MeasurableFactorization where
  uniform_randomization := standardBorelUniformRandomization
  s_finite_radon_nikodym := sFiniteMeasureRadonNikodym
  s_finite_disintegration := compatibleSFiniteDisintegration
  measurable_factorization := factorization

/-- Proposition stating the concrete continuous Uniform threshold law for all interval literals. -/
def ContinuousUniformThreshold : Prop :=
  ∀ literal : Ch.IntervalLiteral,
    Problib.Measure.Real.uniform01.map
      (fun value => Ch.Semantics.base.intervalLt value (Ch.Semantics.base.intervalLiteral literal))
      (Ch.Semantics.threshold_measurable literal) =
    (Ch.Finite.thresholdMeasure literal).toMeasure (Space.discrete Bool)

end RePPL.Metatheory
