module

public import RePPL.Distributions.Gamma.Law
public import RePPL.Inference.Density.Distributions.GammaLaws
meta import RePPL.Inference.Density.Distributions.GammaLaws
public import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Registry
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The Gamma density

At a shape `a` and rate `r` the Gamma law has density
`r^a x^(a-1) e^(-r x) / Γ(a)` against Lebesgue measure on the positive reals:
Probability's Gamma density, read on the positive carrier (`law_comap_withDensity`).

A program that calls `gamma` reads its safety and retry acceptance,
which `Gamma.Law` registers beside their proofs. At a call `gamma shape rate` the density registers here
as a certificate against the stock reference of `ℝ>0` (`gammaCallCertificate`).
`gamma_call_law` states the call kernel at every first-order reading.

The log density `(a-1) log x + a log r - r x - log Γ(a)` is proved as a fact
about the Probability density (`logDensity_eq`). `Gamma.Realizer` computes it, and
the density, as Church code through the `lgamma` row.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Gamma

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Density.Registry RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- A density read through a measurable embedding is the density at the
embedded point, against the embedded reference. -/
theorem comap_withDensity {α β : Type} {source : Space α} {target : Space β}
    (measure : Measure target) (embedding : MeasurableEmbedding source target)
    {density : β → ENNReal} (measurable : ENNRealMeasurable target density) :
    (measure.withDensity density).comap embedding =
      (measure.comap embedding).withDensity (fun point => density (embedding.function point)) := by
  classical
  apply Measure.ext
  intro region regionMeasurable
  have imageMeasurable := embedding.image_measurable region regionMeasurable
  rw [Measure.comap_apply _ _ regionMeasurable, Measure.withDensity_apply _ _ imageMeasurable,
    Measure.withDensity_apply _ _ regionMeasurable, ← lintegral_indicator _ _ imageMeasurable,
    ← lintegral_indicator _ _ regionMeasurable]
  have pulled : ennrealIndicator region (fun point => density (embedding.function point)) =
      fun point => ennrealIndicator (Set.image embedding.function region) density
        (embedding.function point) := by
    funext point
    by_cases inside : region point
    · rw [ennrealIndicator_of_mem inside, ennrealIndicator_of_mem ⟨point, inside, rfl⟩]
    · rw [ennrealIndicator_of_not_mem inside, ennrealIndicator_of_not_mem
        fun ⟨other, member, equal⟩ => inside (embedding.injective equal ▸ member)]
  have indicatorMeasurable := ENNRealMeasurable.indicator imageMeasurable measurable
  have rangeMeasurable : target.Measurable (Set.range embedding.function) := by
    have image := embedding.image_measurable _ (Space.univ source)
    have same : Set.image embedding.function (Set.univ : Set α) = Set.range embedding.function :=
      Set.ext fun _ => ⟨fun ⟨point, _, equal⟩ => ⟨point, equal⟩, fun ⟨point, equal⟩ => ⟨point, trivial, equal⟩⟩
    rwa [same] at image
  rw [pulled, lintegral_comap _ _ indicatorMeasurable, ← lintegral_indicator _ _ rangeMeasurable]
  congr 1
  funext value
  by_cases inside : Set.image embedding.function region value
  · have ranged : Set.range embedding.function value :=
      let ⟨point, _, equal⟩ := inside
      ⟨point, equal⟩
    rw [ennrealIndicator_of_mem ranged]
  · by_cases ranged : Set.range embedding.function value
    · rw [ennrealIndicator_of_mem ranged]
    · rw [ennrealIndicator_of_not_mem ranged, ennrealIndicator_of_not_mem inside]

/-- The Gamma law on the positive reals has Probability's density against the
positive carrier's Lebesgue measure. -/
@[trust_claim] theorem law_comap_withDensity {shape rate : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) :
    (Analysis.Gamma.law shape rate).comap RePPL.Distributions.Gamma.Code.inclusion =
      (volume.comap RePPL.Distributions.Gamma.Code.inclusion).withDensity (fun point : base.Refined .positive =>
        ENNReal.finite (Analysis.Gamma.density shape rate point.val)) := by
  rw [Analysis.Gamma.law_eq_withDensity shapePositive ratePositive]
  exact comap_withDensity volume RePPL.Distributions.Gamma.Code.inclusion (Analysis.Gamma.density_measurable_slice shape rate)

/-- The Gamma family's density at every shape and rate, with its order in the
family's environment, rate first. -/
@[trust_claim] noncomputable def densityCertificate :
    Kernel.RadonNikodymDerivative RePPL.Distributions.Gamma.Code.kernel
      (Kernel.const RePPL.Distributions.Gamma.Code.gammaEnvironment.space (volume.comap RePPL.Distributions.Gamma.Code.inclusion)) where
  density := fun parameters point =>
    ENNReal.finite (Analysis.Gamma.density parameters.2.1.val parameters.1.val point.val)
  density_measurable := ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Analysis.Gamma.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : Env base [.real .positive, .real .positive] × base.Refined .positive =>
      ((pair.1.2.1.val, pair.1.1.val), pair.2.val))
    Analysis.Gamma.density_measurable
    (Space.pair_measurable
      (MeasurableMap.comp RePPL.Distributions.Gamma.Code.parameters_measurable (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .positive) (Space.second_measurable _ _)))
  reconstruct parameters := law_comap_withDensity parameters.2.1.property parameters.1.property

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The Gamma density at a call's shape and rate, at every encoded point. -/
noncomputable def gammaCallDensity (shape rate : context ⊢ ℝ>0)
    (shapeEvidence : ValueEvidence environment (.real .positive) shape)
    (rateEvidence : ValueEvidence environment (.real .positive) rate)
    (encode : α → Env base context) : α → base.Refined .positive → ENNReal :=
  fun parameter point =>
    ENNReal.finite (Analysis.Gamma.density
      (shape.eval base shapeEvidence.pure (encode parameter)).val
      (rate.eval base rateEvidence.pure (encode parameter)).val point.val)

/-- The density of `gamma shape rate` against Lebesgue measure on the positive
reals, at every encoded point: the family's certificate at the call's arguments.
-/
@[church, trust_claim]
noncomputable def gammaCallCertificate {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment (.real .positive) shape)
    (rateEvidence : ValueEvidence environment (.real .positive) rate)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .positive : FirstOrder (ty% ℝ>0))
      (RePPL.Distributions.Gamma.Code.gamma.call (.cons rate (.cons shape .nil))))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (volume.comap RePPL.Distributions.Gamma.Code.inclusion)) where
  density := gammaCallDensity shape rate shapeEvidence rateEvidence encode
  density_measurable :=
    (densityCertificate.precomp _
      (MeasurableMap.comp (RePPL.Distributions.Gamma.Law.callArguments_measurable shapeEvidence rateEvidence)
        measurable)).density_measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) _ _
    let called : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
        (.real .positive : FirstOrder (ty% ℝ>0))
        (RePPL.Distributions.Gamma.Code.gamma.subst
          (RePPL.Distributions.Gamma.Law.callSubstitution shape rate)) := ⟨interpretation.safe⟩
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr interpretation called rfl,
      RePPL.Distributions.Gamma.Law.gamma_call_law shapeEvidence rateEvidence]
    exact densityCertificate.reconstruct _

end Call

/-! ### The log density -/

/-- On the support the log of the Gamma density is
`(a-1) log x + a log r - r x - log Γ(a)`. -/
@[trust_claim] theorem logDensity_eq {shape rate value : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) (positive : lt zero value) :
    Analysis.Logarithm.logIntegral (NNReal.toReal (Analysis.Gamma.density shape rate value)) =
      sub
        (sub
          (add (mul (sub shape one) (Analysis.Logarithm.logIntegral value))
            (mul shape (Analysis.Logarithm.logIntegral rate)))
          (mul rate value))
        (Analysis.Logarithm.logIntegral (Analysis.gamma shape)) := by
  have scale := Analysis.rpow_positive ratePositive shape
  have power := Analysis.rpow_positive positive (sub shape one)
  have decay := Analysis.exp_positive (neg (mul rate value))
  have normalizer := Analysis.gamma_positive shapePositive
  have formula := div_positive (mul_positive scale (mul_positive power decay)) normalizer
  rw [Analysis.Gamma.density_of_positive shape rate positive, NNReal.toReal_ofReal formula.1,
    div_eq_mul_inverse,
    Analysis.Logarithm.log_mul _ _ (mul_positive scale (mul_positive power decay))
      (inverse_of_positive_positive normalizer),
    Analysis.Logarithm.log_mul _ _ scale (mul_positive power decay),
    Analysis.Logarithm.log_mul _ _ power decay, Analysis.Logarithm.log_inverse _ normalizer,
    Analysis.rpow_of_positive ratePositive, Analysis.rpow_of_positive positive, Analysis.log_exp,
    Analysis.log_exp, Analysis.log_exp]
  real_grind



end RePPL.Inference.Density.Distributions.Gamma
