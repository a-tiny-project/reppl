import RePPL.Ch.Surface
import RePPL.Ch.HigherOrder.Primitive
import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Distributions.Normal
import RePPL.Distributions.Normal.Polar.Proposal
import Trust.Claim

/-! # The loop-free Gaussian sampler

`gaussianDirect (mean, variance)` draws two uniforms `u` and `w` and returns
`mean + √variance · √(-2 log(1 - u)) · cos(2πw)`, the first coordinate of the
Box–Muller pair. It has no loop and no rejection: two draws, one logarithm, one
root and one cosine.

The logarithm reads `1 - u`, never `u`. The native uniform's support is
`[0, 1)`, so `1 - u` is positive at every native draw, and λCh's library
logarithm, which is zero at zero, changes nothing at `u = 1`, a point of
uniform mass zero.

The angle reads π as the value `Val.positivePi`. The surface reads a bare `π`
as a value only where `ℝ>0` is expected, and `toReal` asks its operand for no
type, so `toReal π` is refused and the sampler names the value.

Its law is the Normal law at the mean and variance, the same law as the polar
sampler `gaussian`. This file names that law as a quasi-Borel law of the
parameters (`value`); `Direct.Law` proves the sampler denotes it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Polar (parameterType parameterOrder)

/-- The Box–Muller sampler at a mean and a positive variance. -/
@[trust_claim] ch def gaussianDirect (parameters : ℝ × ℝ>0) ⊢ Prob ℝ := do
  let u ← uniform
  let w ← uniform
  let l ← log (1 - toReal u)
  let r ← sqrt (-2 * l)
  return parameters.1 + toReal (sqrt parameters.2) * (r * cos (2 * toReal Val.positivePi * toReal w))

/-- The sampler's own context, the parameters alone. -/
theorem parameterEnvironment : Semantics.FirstOrderContext [parameterType] :=
  ⟨parameterOrder, True.intro⟩

/-- Reading the parameters from the environment is measurable. -/
theorem decode_measurable :
    MeasurableMap parameterEnvironment.space Normal.parameterSpace
      (fun input : Env Semantics.base [parameterType] => Normal.decode input.1) :=
  MeasurableMap.comp Normal.decode_measurable (Space.first_measurable _ _)

/-- The Normal law at each environment's parameters. -/
@[trust_claim] noncomputable def kernel : Kernel parameterEnvironment.space borel :=
  Normal.kernel.precomp _ decode_measurable

@[trust_claim] theorem kernel_apply (input : Env Semantics.base [parameterType]) :
    kernel input = Normal.kernel (Normal.decode input.1) :=
  rfl

/-- Every Normal law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (input : Env Semantics.base [parameterType]) :
    Measure.IsProbability (kernel input) :=
  Normal.probability _

/-- The Normal law at the parameters, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [parameterType]) (laws .prob (space .real)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.real))
    (QuasiBorel.Hom.comp (Semantics.giryKernelValue kernel kernel_isProbability)
      (HigherOrder.toAtomicEnvironmentHom parameterEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [parameterType]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.real) (value input)).val =
      kernel (HigherOrder.toAtomicEnvironment parameterEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Normal.Direct
