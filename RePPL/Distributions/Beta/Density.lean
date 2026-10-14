import RePPL.Distributions.Beta.Law
import RePPL.Distributions.Gamma.Density
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Registry
import Trust.Claim

/-! # The Beta density

At shapes `a` and `b` the Beta law has density
`x^(a-1) (1-x)^(b-1) / B(a, b)` against Lebesgue measure on the positive reals:
Problib's Beta density, read on the positive carrier (`law_comap_withDensity`).

A program that calls `beta` needs no registered interpretation of its own: the
sampler is a Dirichlet draw and a return, and `derive` builds it from the Gamma
registrations. At a call `beta first second` the density registers as a
certificate against the stock reference of `ℝ>0` (`betaCallCertificate`), and
`beta_call_law` restates the call kernel as `⟦i⟧ = K` for the registry.

`Beta.Realizer` computes the density as Church code through the `lgamma`
row.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- The Beta law on the positive reals has Problib's density against the
positive carrier's Lebesgue measure. -/
@[trust_claim] theorem law_comap_withDensity {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    (Analysis.Beta.law first second).comap Gamma.inclusion =
      (volume.comap Gamma.inclusion).withDensity
        (fun point : base.positive => Analysis.Beta.density first second point.val) := by
  rw [Analysis.Beta.law_eq_withDensity firstPositive secondPositive]
  exact Gamma.comap_withDensity volume Gamma.inclusion (Analysis.Beta.density_measurable first second)

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The Beta density at a call's shapes, at every encoded point. -/
noncomputable def betaCallDensity (first second : context ⊢ ℝ>0)
    (firstEvidence : ValueEvidence environment .positive first)
    (secondEvidence : ValueEvidence environment .positive second) (encode : α → Env base context) :
    α → base.positive → ENNReal :=
  fun parameter point => Analysis.Beta.density
    (first.eval base firstEvidence.pure (encode parameter)).val
    (second.eval base secondEvidence.pure (encode parameter)).val point.val

/-- A call's density is jointly measurable, through its arguments' evidence. -/
@[trust_claim] theorem betaCallDensity_measurable (first second : context ⊢ ℝ>0)
    (firstEvidence : ValueEvidence environment .positive first)
    (secondEvidence : ValueEvidence environment .positive second) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source FirstOrder.positive.space)
      (fun pair => betaCallDensity first second firstEvidence secondEvidence encode pair.1 pair.2) := by
  have argument : ∀ {value : context ⊢ ℝ>0} (evidence : ValueEvidence environment .positive value),
      MeasurableMap (Space.product source FirstOrder.positive.space) borel
        (fun pair : α × base.positive => (value.eval base evidence.pure (encode pair.1)).val) :=
    fun evidence => MeasurableMap.comp positiveToReal_measurable
      (MeasurableMap.comp (MeasurableMap.comp evidence.measurable measurable)
        (Space.first_measurable source FirstOrder.positive.space))
  exact ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      Analysis.Beta.density triple.1.1 triple.1.2 triple.2)
    (before := fun pair : α × base.positive =>
      (((first.eval base firstEvidence.pure (encode pair.1)).val,
        (second.eval base secondEvidence.pure (encode pair.1)).val), pair.2.val))
    Analysis.Beta.density_jointly_measurable
    (Space.pair_measurable (Space.pair_measurable (argument firstEvidence) (argument secondEvidence))
      (MeasurableMap.comp positiveToReal_measurable
        (Space.second_measurable source FirstOrder.positive.space)))

/-- The density of `beta first second` against Lebesgue measure on the positive
reals, at every encoded point. It reads the call's kernel through
`beta_kernel`. -/
@[church, trust_claim]
noncomputable def betaCallCertificate {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment .positive first)
    (secondEvidence : ValueEvidence environment .positive second)
    (interpretation : Interpretation environment (.positive : FirstOrder (ty% ℝ>0))
      (beta.subst (Gamma.callSubstitution first second)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (volume.comap Gamma.inclusion)) where
  density := betaCallDensity first second firstEvidence secondEvidence encode
  density_measurable :=
    betaCallDensity_measurable first second firstEvidence secondEvidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) _ _
    rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
      beta_kernel firstEvidence.pure secondEvidence.pure, kernel_apply]
    exact law_comap_withDensity (first.eval base firstEvidence.pure (encode parameter)).property
      (second.eval base secondEvidence.pure (encode parameter)).property

/-- Registry adapter. `@[church]` reads a law only as `⟦i⟧ = K` today, so this
restates `beta_kernel` in that form at every interpretation of a call. It adds
no mathematics. The registry's maintainers own its removal, once the registry
reads the law-native form. -/
@[church, trust_claim] theorem beta_call_law {first second : context ⊢ ℝ>0}
    (firstEvidence : ValueEvidence environment .positive first)
    (secondEvidence : ValueEvidence environment .positive second)
    (interpretation : Interpretation environment (.positive : FirstOrder (ty% ℝ>0))
      (beta.subst (Gamma.callSubstitution first second))) :
    ⟦interpretation⟧ =
      kernel.precomp _ (Gamma.callArguments_measurable firstEvidence secondEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.meaning.kernel input = _
  rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
    beta_kernel firstEvidence.pure secondEvidence.pure]
  rfl

end Call

end RePPL.Distributions.Beta
