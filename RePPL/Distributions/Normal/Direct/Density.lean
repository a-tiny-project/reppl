import RePPL.Distributions.Normal.Direct.Law
import RePPL.Distributions.Normal.Density
import Trust.Claim

/-! # The density of the loop-free Gaussian sampler

A call `gaussianDirect argument` has the Normal law at its argument
(`gaussianDirect_kernel`), the law of a call `gaussian argument`. Its density
against Lebesgue measure is therefore the Normal density at the argument,
`Normal.gaussianCallDensity`, and Normal's realizer `gaussianCallRealizer`,
keyed by that density, delivers it as Church code.

`gaussianDirectCallCertificate` registers the density under `@[church]`, stated
over the call's first-order kernel, so `derive` answers a density request about
a program that calls `gaussianDirect` with no proof at the call.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (FirstOrderInterpretation)
open Problib.Measure Problib.Measure.Real
open Polar (parameterType parameterOrder)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The density of `gaussianDirect argument` against Lebesgue measure, at every
encoded point: the Normal density at the argument. -/
@[church, trust_claim]
noncomputable def gaussianDirectCallCertificate {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (meaning : FirstOrderInterpretation environment .real
      (gaussianDirect.subst (ADEV.callSubstitution argument)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Kernel.const source volume) where
  density := gaussianCallDensity argument evidence encode
  density_measurable := gaussianCallDensity_measurable argument evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (meaning.kernel (encode parameter)) volume _
    rw [gaussianDirect_kernel evidence.pure]
    exact Normal.densityCertificate.reconstruct _

end RePPL.Distributions.Normal.Direct
