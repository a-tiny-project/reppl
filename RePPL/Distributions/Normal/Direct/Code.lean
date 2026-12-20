module

public import RePPL.Api
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Distributions.Normal
public import RePPL.Distributions.Normal.Polar.Proposal
meta import Trust.Claim

@[expose] public section

/-! # The loop-free Gaussian sampler

`gaussianDirect (mean, variance)` draws two uniforms `u` and `w` and returns
`mean + √variance · √(-2 log(1 - u)) · cos(2πw)`, the first coordinate of the
Box–Muller pair. It has no loop and no rejection: two draws, one logarithm, one
root and one cosine.

The logarithm reads `1 - u`, never `u`, through an explicit positive
classifier. Its failure at the endpoint `u = 1` has ideal Uniform mass zero.
The native uniform's support is `[0, 1)`. The root reads an explicitly
classified nonnegative operand. Promotion carries its own safety obligation;
these ideal value laws assert no native outcome contract.

The angle reads π at its positive type before converting it to a real.
The explicit annotation supplies the operand type that `toReal` needs.

Its law is the Normal law at the mean and variance, the same law as the polar
sampler `gaussian`. This file names that law as a quasi-Borel law of the
parameters (`value`); `Direct.Law` proves the sampler denotes it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Polar.Proposal (parameterType parameterOrder)

/-! ### The sampler on the new core

The logarithm reads only a positive operand, so `1 - u` is cast to the
positive reals first. The cast fails only at `u = 1`, a point of uniform mass
zero, so the promotion holds. Below one, `-2 log(1 - u)` is nonnegative, and
its cast to the nonnegative reals always succeeds, so the root reads only a
nonnegative operand. The variance is positive, so its root needs no cast. -/

/-- Draws a real value from a Gaussian (Normal) distribution specified by its
mean and positive variance `(μ, v)`, useful when working directly with variance
rather than standard deviation.

Implemented on `ℝ` (`Prob ℝ`) via the Box-Muller transform of two independent
uniform draws and promoted to probability grade because the endpoint `u = 1`
has uniform mass zero.

**Obligations.** Positive variance (`ℝ>0`) guarantees safety and total mass `1`
across all inputs. Prefer `normal μ σ` when parameterizing by standard
deviation.

**Surface spelling.**
`let x ← RePPL.Distributions.Normal.Direct.Code.gaussianDirect (μ, v)`. -/
@[api distributions, trust_claim] ch def gaussianDirect (parameters : ℝ × ℝ>0) ⊢ Prob ℝ :=
  promote (do
    let u ← uniform
    let w ← uniform
    let remainder ← (match toPositive? (1 - toReal u) with
      | inl rejected => fail
      | inr positive => lift (pure positive))
    let radius ← (match toNNReal? (-2 * log remainder) with
      | inl rejected => fail
      | inr nonnegative => lift (pure nonnegative))
    lift (pure (parameters.1 + toReal (sqrt parameters.2) *
      (toReal (sqrt radius) * cos (2 * toReal (π : ℝ>0) * toReal w)))))

/-- The sampler's own context, the parameters alone. -/
theorem parameterEnvironment : Carrier.Space.FirstOrderContext [parameterType] :=
  ⟨parameterOrder, True.intro⟩

/-- Reading the parameters from the environment is measurable. -/
theorem decode_measurable :
    MeasurableMap parameterEnvironment.space Normal.parameterSpace
      (fun input : Env Carrier.Base.base [parameterType] => Normal.decode input.1) :=
  MeasurableMap.comp Normal.decode_measurable (Space.first_measurable _ _)

/-- The Normal law at each environment's parameters. -/
@[trust_claim] noncomputable def kernel :
    Kernel parameterEnvironment.space (Syntax.FirstOrder.real .all).space :=
  (Normal.kernel.precomp _ decode_measurable).map Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable

@[trust_claim] theorem kernel_apply (input : Env Carrier.Base.base [parameterType]) :
    kernel input =
      (Normal.kernel (Normal.decode input.1)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable :=
  rfl

/-- Every Normal law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (input : Env Carrier.Base.base [parameterType]) :
    Measure.IsProbability (kernel input) :=
  (Normal.probability _).map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable

/-- The Normal law at the parameters, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [parameterType]) (laws .prob (space (.real .all))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .all)))
    (QuasiBorel.Hom.comp (Carrier.Law.Giry.giryKernelValue kernel kernel_isProbability)
      (Meaning.FirstOrder.Values.toAtomicEnvironmentHom parameterEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [parameterType]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .all)) (value input)).val =
      kernel (Meaning.FirstOrder.Values.toAtomicEnvironment parameterEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Normal.Direct.Code
