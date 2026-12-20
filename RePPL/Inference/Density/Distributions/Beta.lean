module

public import RePPL.Distributions.Beta.Law
public import RePPL.Distributions.Beta.Unit
public import RePPL.Inference.Density.Distributions.Gamma
public import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Registry
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The Beta density

At shapes `a` and `b` the Beta law has density
`x^(a-1) (1-x)^(b-1) / B(a, b)` against Lebesgue measure on the positive reals:
Probability's Beta density, read on the positive carrier (`law_comap_withDensity`).

A program that calls `beta` or `gammaRatio` needs no registered interpretation
of its own: the draw is a Dirichlet draw and a return, and `derive` builds it
from the Gamma registrations. At a call `beta first second` the density
registers as a certificate against the stock reference of `𝕀`
(`betaCallCertificate`), and `beta_call_law` states the call kernel at every
first-order reading. A call `gammaRatio first second` registers the same density
on the positive reals, against the stock reference of `ℝ>0`
(`gammaRatioCallCertificate`, `RePPL.Distributions.Beta.Law.gammaRatio_call_law`).

`Beta.Realizer` computes the density as Church code through the `lgamma`
row.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Beta

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Density.Registry RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- The Beta law on the positive reals has Probability's density against the
positive carrier's Lebesgue measure. -/
@[trust_claim] theorem law_comap_withDensity {first second : Carrier}
    (firstPositive : lt zero first) (secondPositive : lt zero second) :
    (Analysis.Beta.law first second).comap RePPL.Distributions.Gamma.Code.inclusion =
      (volume.comap RePPL.Distributions.Gamma.Code.inclusion).withDensity
        (fun point : base.Refined .positive => Analysis.Beta.density first second point.val) := by
  rw [Analysis.Beta.law_eq_withDensity firstPositive secondPositive]
  exact RePPL.Inference.Density.Distributions.Gamma.comap_withDensity volume RePPL.Distributions.Gamma.Code.inclusion
    (Analysis.Beta.density_measurable first second)

/-- The Beta family's density at every pair of shapes, with its order in the
family's environment, second shape first. -/
@[trust_claim] noncomputable def densityCertificate :
    Kernel.RadonNikodymDerivative RePPL.Distributions.Beta.Code.kernel
      (Kernel.const RePPL.Distributions.Beta.Code.betaEnvironment.space (volume.comap RePPL.Distributions.Gamma.Code.inclusion)) where
  density := fun parameters point =>
    Analysis.Beta.density parameters.2.1.val parameters.1.val point.val
  density_measurable := ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      Analysis.Beta.density triple.1.1 triple.1.2 triple.2)
    (before := fun pair : Env base [.real .positive, .real .positive] × base.Refined .positive =>
      ((pair.1.2.1.val, pair.1.1.val), pair.2.val))
    Analysis.Beta.density_jointly_measurable
    (Space.pair_measurable
      (MeasurableMap.comp RePPL.Distributions.Beta.Code.parameters_measurable (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .positive) (Space.second_measurable _ _)))
  reconstruct parameters := law_comap_withDensity parameters.2.1.property parameters.1.property

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The Beta density at a call's shapes, at every encoded point. -/
noncomputable def gammaRatioCallDensity (first second : context ⊢ ℝ>0)
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (encode : α → Env base context) : α → base.Refined .positive → ENNReal :=
  fun parameter point =>
    Analysis.Beta.density (first.eval base firstEvidence.pure (encode parameter)).val
      (second.eval base secondEvidence.pure (encode parameter)).val point.val

/-- The kernel of a call at every first-order reading, precomposed with
its arguments. -/
@[church, trust_claim] theorem RePPL.Distributions.Beta.Law.gammaRatio_call_law {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .positive : FirstOrder (ty% ℝ>0))
      (RePPL.Distributions.Beta.Code.gammaRatio.call (.cons second (.cons first .nil)))) :
    interpretation.kernel =
      RePPL.Distributions.Beta.Code.kernel.precomp _ (RePPL.Distributions.Gamma.Law.callArguments_measurable firstEvidence secondEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.kernel input = _
  let called : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .positive : FirstOrder (ty% ℝ>0))
      (RePPL.Distributions.Beta.Code.gammaRatio.subst
        (RePPL.Distributions.Gamma.Law.callSubstitution first second)) := ⟨interpretation.safe⟩
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr interpretation called rfl,
    RePPL.Distributions.Beta.Law.gammaRatio_kernel firstEvidence.pure secondEvidence.pure]
  rfl

/-- The density of `gammaRatio first second` against Lebesgue measure on the
positive reals, at every encoded point: the family's certificate at the call's arguments.
-/
@[church, trust_claim]
noncomputable def gammaRatioCallCertificate {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .positive : FirstOrder (ty% ℝ>0))
      (RePPL.Distributions.Beta.Code.gammaRatio.call (.cons second (.cons first .nil))))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (volume.comap RePPL.Distributions.Gamma.Code.inclusion)) where
  density := gammaRatioCallDensity first second firstEvidence secondEvidence encode
  density_measurable :=
    (densityCertificate.precomp _
      (MeasurableMap.comp (RePPL.Distributions.Gamma.Law.callArguments_measurable firstEvidence secondEvidence)
        measurable)).density_measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) _ _
    rw [RePPL.Distributions.Beta.Law.gammaRatio_call_law firstEvidence secondEvidence]
    exact densityCertificate.reconstruct _

end Call

/-! ### On the unit interval -/

/-- The Beta law on the unit interval has Probability's density against the
unit interval's Lebesgue measure. -/
theorem unit_law_comap_withDensity {first second : Carrier}
    (firstPositive : lt zero first) (secondPositive : lt zero second) :
    (Analysis.Beta.law first second).comap RePPL.Distributions.Beta.Code.unitInclusion =
      (volume.comap RePPL.Distributions.Beta.Code.unitInclusion).withDensity
        (fun point : base.Refined .unitInterval =>
          Analysis.Beta.density first second point.val) := by
  rw [Analysis.Beta.law_eq_withDensity firstPositive secondPositive]
  exact RePPL.Inference.Density.Distributions.Gamma.comap_withDensity volume RePPL.Distributions.Beta.Code.unitInclusion
    (Analysis.Beta.density_measurable first second)

/-- The Beta family's density on the unit interval at every pair of shapes. -/
noncomputable def unitDensityCertificate :
    Kernel.RadonNikodymDerivative RePPL.Distributions.Beta.Code.unitKernel
      (Kernel.const RePPL.Distributions.Beta.Code.betaEnvironment.space (volume.comap RePPL.Distributions.Beta.Code.unitInclusion)) where
  density := fun parameters point =>
    Analysis.Beta.density parameters.2.1.val parameters.1.val point.val
  density_measurable := ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      Analysis.Beta.density triple.1.1 triple.1.2 triple.2)
    (before := fun pair :
        Env base [.real .positive, .real .positive] × base.Refined .unitInterval =>
      ((pair.1.2.1.val, pair.1.1.val), pair.2.val))
    Analysis.Beta.density_jointly_measurable
    (Space.pair_measurable
      (MeasurableMap.comp RePPL.Distributions.Beta.Code.parameters_measurable (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .unitInterval) (Space.second_measurable _ _)))
  reconstruct parameters := unit_law_comap_withDensity parameters.2.1.property parameters.1.property

section UnitCall

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The Beta density at a call's shapes, at every encoded point of the unit
interval. -/
noncomputable def betaCallDensity (first second : context ⊢ ℝ>0)
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (encode : α → Env base context) : α → base.Refined .unitInterval → ENNReal :=
  fun parameter point =>
    Analysis.Beta.density (first.eval base firstEvidence.pure (encode parameter)).val
      (second.eval base secondEvidence.pure (encode parameter)).val point.val

/-- The kernel of a `beta` call at every first-order reading, precomposed
with its arguments. -/
@[church] theorem beta_call_law {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .unitInterval : FirstOrder (ty% 𝕀))
      (RePPL.Distributions.Beta.Code.beta.call (.cons second (.cons first .nil)))) :
    interpretation.kernel =
      RePPL.Distributions.Beta.Code.unitKernel.precomp _
        (RePPL.Distributions.Gamma.Law.callArguments_measurable firstEvidence secondEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.kernel input = _
  let called : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .unitInterval : FirstOrder (ty% 𝕀))
      (RePPL.Distributions.Beta.Code.beta.subst
        (RePPL.Distributions.Gamma.Law.callSubstitution first second)) := ⟨interpretation.safe⟩
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr interpretation called rfl,
    RePPL.Distributions.Beta.Law.beta_kernel firstEvidence.pure secondEvidence.pure]
  rfl

/-- The density of `beta first second` against Lebesgue measure on the unit
interval, at every encoded point. -/
@[church]
noncomputable def betaCallCertificate {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment (.real .positive) first)
    (secondEvidence : ValueEvidence environment (.real .positive) second)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .unitInterval : FirstOrder (ty% 𝕀))
      (RePPL.Distributions.Beta.Code.beta.call (.cons second (.cons first .nil))))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (volume.comap RePPL.Distributions.Beta.Code.unitInclusion)) where
  density := betaCallDensity first second firstEvidence secondEvidence encode
  density_measurable :=
    (unitDensityCertificate.precomp _
      (MeasurableMap.comp (RePPL.Distributions.Gamma.Law.callArguments_measurable firstEvidence secondEvidence)
        measurable)).density_measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) _ _
    rw [beta_call_law firstEvidence secondEvidence]
    exact unitDensityCertificate.reconstruct _

end UnitCall

end RePPL.Inference.Density.Distributions.Beta
