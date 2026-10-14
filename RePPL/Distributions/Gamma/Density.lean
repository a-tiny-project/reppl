import RePPL.Distributions.Gamma.Law
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Registry
import Problib.Real.Grind
import Trust.Claim

/-! # The Gamma density

At a shape `a` and rate `r` the Gamma law has density
`r^a x^(a-1) e^(-r x) / Γ(a)` against Lebesgue measure on the positive reals:
Problib's Gamma density, read on the positive carrier (`law_comap_withDensity`).

A program that calls `gamma` needs the loop's termination, the attempt's
interpretation and the sampler's interpretation, which `Gamma.Law` registers
beside their proofs. At a call `gamma shape rate` the density registers here
as a certificate against the stock reference of `ℝ>0` (`gammaCallCertificate`). The registry reads a law
only as `⟦i⟧ = K`, so `gamma_call_law` restates the call kernel in that form.

The log density `(a-1) log x + a log r - r x - log Γ(a)` is proved as a fact
about the Problib density (`logDensity_eq`). `Gamma.Realizer` computes it, and
the density, as Church code through the `lgamma` row.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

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

/-- The Gamma law on the positive reals has Problib's density against the
positive carrier's Lebesgue measure. -/
@[trust_claim] theorem law_comap_withDensity {shape rate : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) :
    (Analysis.Gamma.law shape rate).comap inclusion =
      (volume.comap inclusion).withDensity
        (fun point : base.positive => ENNReal.finite (Analysis.Gamma.density shape rate point.val)) := by
  rw [Analysis.Gamma.law_eq_withDensity shapePositive ratePositive]
  exact comap_withDensity volume inclusion (Analysis.Gamma.density_measurable_slice shape rate)

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The Gamma density at a call's shape and rate, at every encoded point. -/
noncomputable def gammaCallDensity (shape rate : context ⊢ ℝ>0)
    (shapeEvidence : ValueEvidence environment .positive shape)
    (rateEvidence : ValueEvidence environment .positive rate) (encode : α → Env base context) :
    α → base.positive → ENNReal :=
  fun parameter point => ENNReal.finite (Analysis.Gamma.density
    (shape.eval base shapeEvidence.pure (encode parameter)).val
    (rate.eval base rateEvidence.pure (encode parameter)).val point.val)

/-- A call's density is jointly measurable, through its arguments' evidence. -/
@[trust_claim] theorem gammaCallDensity_measurable (shape rate : context ⊢ ℝ>0)
    (shapeEvidence : ValueEvidence environment .positive shape)
    (rateEvidence : ValueEvidence environment .positive rate) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source FirstOrder.positive.space)
      (fun pair => gammaCallDensity shape rate shapeEvidence rateEvidence encode pair.1 pair.2) := by
  have argument : ∀ {value : context ⊢ ℝ>0} (evidence : ValueEvidence environment .positive value),
      MeasurableMap (Space.product source FirstOrder.positive.space) borel
        (fun pair : α × base.positive => (value.eval base evidence.pure (encode pair.1)).val) :=
    fun evidence => MeasurableMap.comp positiveToReal_measurable
      (MeasurableMap.comp (MeasurableMap.comp evidence.measurable measurable)
        (Space.first_measurable source FirstOrder.positive.space))
  exact ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Analysis.Gamma.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : α × base.positive =>
      (((shape.eval base shapeEvidence.pure (encode pair.1)).val,
        (rate.eval base rateEvidence.pure (encode pair.1)).val), pair.2.val))
    Analysis.Gamma.density_measurable
    (Space.pair_measurable (Space.pair_measurable (argument shapeEvidence) (argument rateEvidence))
      (MeasurableMap.comp positiveToReal_measurable
        (Space.second_measurable source FirstOrder.positive.space)))

/-- The density of `gamma shape rate` against Lebesgue measure on the positive
reals, at every encoded point. It reads the call's kernel through
`gamma_kernel`. -/
@[church, trust_claim]
noncomputable def gammaCallCertificate {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment .positive shape)
    (rateEvidence : ValueEvidence environment .positive rate)
    (interpretation : Interpretation environment (.positive : FirstOrder (ty% ℝ>0))
      (gamma.subst (callSubstitution shape rate)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (volume.comap inclusion)) where
  density := gammaCallDensity shape rate shapeEvidence rateEvidence encode
  density_measurable :=
    gammaCallDensity_measurable shape rate shapeEvidence rateEvidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) _ _
    rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
      gamma_kernel shapeEvidence.pure rateEvidence.pure, kernel_apply]
    exact law_comap_withDensity (shape.eval base shapeEvidence.pure (encode parameter)).property
      (rate.eval base rateEvidence.pure (encode parameter)).property

/-- Reading a call's arguments is measurable. -/
theorem callArguments_measurable {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment .positive shape)
    (rateEvidence : ValueEvidence environment .positive rate) :
    MeasurableMap environment.space gammaEnvironment.space
      (fun input => (rate.eval base rateEvidence.pure input,
        (shape.eval base shapeEvidence.pure input, ()))) :=
  Space.pair_measurable rateEvidence.measurable
    (Space.pair_measurable shapeEvidence.measurable (MeasurableMap.constant _ _ ()))

/-- Registry adapter. `@[church]` reads a law only as `⟦i⟧ = K` today, so this
restates `gamma_kernel` in that form at every interpretation of a call. It adds
no mathematics. The registry's maintainers own its removal, once the registry
reads the law-native form. -/
@[church, trust_claim] theorem gamma_call_law {shape rate : context ⊢ ℝ>0}
    (shapeEvidence : ValueEvidence environment .positive shape)
    (rateEvidence : ValueEvidence environment .positive rate)
    (interpretation : Interpretation environment (.positive : FirstOrder (ty% ℝ>0))
      (gamma.subst (callSubstitution shape rate))) :
    ⟦interpretation⟧ = kernel.precomp _ (callArguments_measurable shapeEvidence rateEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.meaning.kernel input = _
  rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
    gamma_kernel shapeEvidence.pure rateEvidence.pure]
  rfl

end Call

/-! ### The log density -/

/-- On the support the log of the Gamma density is
`(a-1) log x + a log r - r x - log Γ(a)`. -/
@[trust_claim] theorem logDensity_eq {shape rate value : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) (positive : lt zero value) :
    Analysis.Logarithm.logIntegral (NNReal.toReal (Analysis.Gamma.density shape rate value)) =
      sub (sub (add (mul (sub shape one) (Analysis.Logarithm.logIntegral value))
        (mul shape (Analysis.Logarithm.logIntegral rate))) (mul rate value))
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
    Analysis.rpow_of_positive ratePositive, Analysis.rpow_of_positive positive,
    Analysis.log_exp, Analysis.log_exp, Analysis.log_exp]
  real_grind

end RePPL.Distributions.Gamma
