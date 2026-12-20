module
import RePPL.Inference.Density.Registry

public import RePPL.Distributions.Normal.Direct.Law
public import RePPL.Distributions.Normal.Density
public import RePPL.Inference.Density.Distributions.Normal
meta import RePPL.Inference.Density.Distributions.Normal
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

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

namespace RePPL.Inference.Density.Distributions.NormalDirect

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real
open RePPL.Distributions.Normal RePPL.Distributions.Normal.Direct
open RePPL.Distributions.Normal.Polar.Proposal (parameterType parameterOrder)

-- Calls obtain the canonical source's safety beside its density rules.
attribute [church] Law.gaussianDirect_safe

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The density of `gaussianDirect argument` against Lebesgue measure, at every
encoded point: the Normal density at the argument. -/
@[church, trust_claim]
noncomputable def gaussianDirectCallCertificate {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (meaning : FirstOrderInterpretation environment (.real .all)
      (ch% Code.gaussianDirect argument : Code context .prob (.real .all)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Kernel.const source Carrier.Stock.Real.real.measure) where
  density := Density.gaussianCallDensityReading argument evidence encode
  density_measurable :=
    (Density.gaussianCallDensity_measurable argument evidence encode measurable).comp
      (Space.product_map (MeasurableMap.identity source) (real_inclusion_measurable .all))
  reconstruct parameter := by
    show Measure.IsDensity (meaning.kernel (encode parameter)) Carrier.Stock.Real.real.measure _
    have read := Law.gaussianDirect_kernel (context := context) (environment := environment)
      (argument := argument) evidence.pure
      (Meaning.Safe.of_pure (phrase := argument) evidence.pure Probability.Measure.Set.univ) meaning
      (encode parameter)
    exact Eq.mpr
      (congrArg
        (fun law =>
          Measure.IsDensity law Carrier.Stock.Real.real.measure
            (fun value => Density.gaussianCallDensity argument evidence encode parameter value.val))
        read)
      (Density.realDensity (RePPL.Distributions.Normal.densityCertificate.reconstruct _)
        (Kernel.jointly_measurable_slice RePPL.Distributions.Normal.densityCertificate.density_measurable _))

end RePPL.Inference.Density.Distributions.NormalDirect
