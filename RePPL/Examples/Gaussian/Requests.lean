import RePPL.Examples.Gaussian
import RePPL.Distributions.Normal.Sensitivity
import RePPL.Distributions.Normal.Polar.Delivery
import RePPL.Ag.Continuous.Gaussian
import RePPL.Distributions.Normal.Density
import Trust.Claim

/-! The conjugate Gaussian model's requests.

Every request reads `family`, the posterior over the one typed tuple
`((observation, priorMean), (priorVariance, likelihoodVariance))` whose
variances are positive reals. The requests are stated at the ambient valid
tuples, where both variances are positive. That set is `Conjugate.Parameters`
and its space is `Conjugate.parameterSpace`, both by definition. A valid tuple
enters the family through `tupleEncoding`, which reads each variance as a
positive and each other coordinate as itself.

* The posterior sampler delivers `posteriorDraw`, one draw from `gaussian` at the
  posterior parameters. `samplePlan` asks the delivered program's law only at
  the request's points, the valid tuples, where the registered conjugacy
  `family_conjugate` holds. So `derive` plans the request through that rewrite.
* The posterior mean is the Church value `(v₀·y + v·μ₀)/(v₀+v)`, with the finite
  signed integral of the Normal law at the posterior parameters. Both are
  registered, the integral at `family` and the value's realizer at
  `posteriorMeanValue`, so `derive` answers the request.
* The exact sensitivity of that mean to the prior mean is `v/(v₀+v)`, delivered
  as a Church value with the derivative of the delivered mean. The directional
  request over `family` asks the same derivative of an estimator, along every
  line through `tupleEncoding`: `RePPL.Examples.Gaussian.ADEV` answers it
  through the ADEV fold, and its
  `sensitivity_exact` reads `v/(v₀+v)` as the estimator's tangent mean in the
  prior-mean direction.
* The three density requests are answered by `derive` alone. The posterior's
  density against Lebesgue measure is the Gaussian density at the posterior
  parameters: `family_conjugate` carries the request to `posteriorDraw`, a call
  of `gaussian`, whose certificate and Church code are registered at `gaussian`
  (`RePPL.Distributions.Normal.Density`). Its density against the prior is
  stated against `priorDraw`, the prior as a program, whose kernel is
  `Conjugate.priorKernel` (`priorDraw_precomp`). That density is the quotient of
  the two calls' Gaussian densities, by the registered ratio certificate. The
  likelihood's density, the library `gaussian` at `(latent, likelihoodVariance)`,
  is the certificate registered at `gaussian` itself.
* The prior predictive, `gaussian` fed its own draw, delivers itself. Its law
  is the evidence law, the Normal at the prior mean and the summed variance
  (`predictive_law`): Tonelli exchanges the latent and the observation, and at
  each observation the latent integral is the evidence.
-/

set_option autoImplicit false

namespace RePPL.Examples.Gaussian

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis
open RePPL.Distributions.Normal
open RePPL.Distributions.Normal.Polar.Family (gaussian gaussianMeaning gaussian_law)

/-! ### The typed tuple's encoding -/

/-- A valid tuple as the typed tuple: the observation and the prior mean as
themselves, each variance as a positive. The product's domain asks the same two
positivities `ValidTuple` does, so the encoding is read on `ValidTuple`. -/
@[trust_claim] noncomputable def tupleEncoding : ParameterEncoding euclidean ValidTuple TypedTuple Tuple :=
  ((identityEncoding (.product .real .real) (fun _ => True)).product
    (positiveEncoding.product positiveEncoding)).restrict fun _ valid => ⟨trivial, valid⟩

/-- The encoding's line dual: the identity's on the means, the positive's on
each variance. -/
noncomputable instance : tupleEncoding.HasLineDual :=
  ⟨ParameterEncoding.LineDual.restrict (ParameterEncoding.LineDual.product
    (ADEV.identityLineDual _ _)
    (ParameterEncoding.LineDual.product positiveLineDual positiveLineDual))⟩

/-- A valid tuple enters the family as its typed tuple. -/
@[trust_claim] theorem tupleEncoding_encode (parameters : Conjugate.Parameters) :
    tupleEncoding.encode parameters = (typedOf parameters, ()) :=
  rfl

/-! ### The posterior sampler

Reflection builds `family`'s interpretation. `family` calls `gaussian`, whose
retry loop is a `recur`, and the loop's termination closes from the polar
attempt's registered acceptance. -/

/-- The posterior sampler, by `derive`. The family agrees with `posteriorDraw`
only at valid tuples, and those are the request's points, so the registered
conjugacy `family_conjugate` carries the delivery to `posteriorDraw`, which
delivers itself. The answer is continuous, so the definition is
`noncomputable`, and its exhibit runs through `#run` or `#deliver`. -/
@[trust_claim] noncomputable def posteriorSampleAnswer :
    ChurchSampleAnswer (euclidean.validSpace ValidTuple) typedEnvironment .real
      tupleEncoding.encode tupleEncoding.encode_measurable family := by
  derive

/-- The sampler's law at a valid tuple is the conjugate posterior. -/
@[trust_claim] theorem posterior_sample_law (parameters : Conjugate.Parameters) :
    familyView (euclidean.validSpace ValidTuple) typedEnvironment .real tupleEncoding.encode
        tupleEncoding.encode_measurable posteriorSampleAnswer.target parameters =
      Conjugate.posteriorKernel parameters :=
  (law_target_apply posteriorSampleAnswer familyMeaning parameters).trans
    (family_law parameters)

/-! ### The posterior mean -/

/-- The tuple's four coordinates, as values over it. -/
def observationValue : [TypedTuple] ⊢ ℝ := .fst (.fst (.var .head))
def priorMeanValue : [TypedTuple] ⊢ ℝ := .snd (.fst (.var .head))
def priorVarianceValue : [TypedTuple] ⊢ ℝ>0 := .fst (.snd (.var .head))
def likelihoodVarianceValue : [TypedTuple] ⊢ ℝ>0 := .snd (.snd (.var .head))

/-- The posterior mean `(v₀·y + v·μ₀)/(v₀+v)`. Its denominator is positive. -/
ch def meanValue (tuple : TypedTuple) ⊢ ℝ :=
  (toReal priorVarianceValue * observationValue +
      toReal likelihoodVarianceValue * priorMeanValue) /
    (priorVarianceValue + likelihoodVarianceValue)

noncomputable def meanDelivered : ChurchValue typedEnvironment .real :=
  ⟨meanValue, (ValueEvidence.build? _ _ meanValue).reconstruct (by repeat constructor)⟩

/-- The delivered mean is the posterior mean at every valid tuple. -/
@[trust_claim] theorem meanDelivered_eval (parameters : Conjugate.Parameters) :
    meanDelivered.eval (typedOf parameters, ()) = Conjugate.posteriorMeanValue parameters :=
  (Conjugate.posteriorMeanValue_eq parameters).symm

/-- The delivered mean realizes the posterior mean at every valid tuple. -/
@[church, trust_claim]
noncomputable def meanRealizer :
    Ag.Realizer (churchRealScalarFamily typedEnvironment tupleEncoding.encode)
      Conjugate.posteriorMeanValue :=
  ⟨meanDelivered, meanDelivered_eval⟩

/-- The family's mean at every valid tuple, under any interpretation of it: the
family is the conjugate posterior there, and the posterior's mean is
`posteriorMeanValue`. -/
@[church, trust_claim]
theorem family_mean_integral
    {interpretation : Interpretation typedEnvironment .real family} :
    ∀ parameters : Conjugate.Parameters,
      HasRealIntegral
        ((⟦interpretation⟧.precomp tupleEncoding.encode
          tupleEncoding.encode_measurable).toFun parameters)
        (fun latent => latent) (Conjugate.posteriorMeanValue parameters) := by
  intro parameters
  show HasRealIntegral (interpretation.meaning.kernel (typedOf parameters, ())) _ _
  rw [Interpretation.unique interpretation familyMeaning]
  show HasRealIntegral (⟦familyMeaning⟧ (typedOf parameters, ())) _ _
  rw [family_law parameters]
  exact Conjugate.posterior_mean_integral parameters

/-- The posterior mean, by `derive`: the plan takes the registered
interpretation, the registered integral at every valid tuple, and the
registered realizer of the value it names. -/
@[trust_claim] noncomputable def posteriorMean :
    ChurchRealIntegralAnswer (euclidean.validSpace ValidTuple) typedEnvironment .real
      tupleEncoding.encode tupleEncoding.encode_measurable .prob family
      (fun _ latent => latent) := by
  derive

/-! ### The exact sensitivity -/

/-- The slope of the posterior mean in the prior mean, `v/(v₀+v)`. -/
ch def slopeValue (tuple : TypedTuple) ⊢ ℝ :=
  toReal likelihoodVarianceValue / (priorVarianceValue + likelihoodVarianceValue)

noncomputable def slopeDelivered : ChurchValue typedEnvironment .real :=
  ⟨slopeValue, (ValueEvidence.build? _ _ slopeValue).reconstruct (by repeat constructor)⟩

/-- Moving the prior mean moves the delivered posterior mean with the
delivered slope. The derivative is exact. -/
@[trust_claim] theorem mean_sensitivity (parameters : Conjugate.Parameters) :
    Problib.Analysis.Real.HasDerivative
      (fun mean => meanDelivered.eval (typedOf (Sensitivity.atPriorMean parameters mean), ()))
      (Conjugate.priorMean parameters) (slopeDelivered.eval (typedOf parameters, ())) := by
  have exact := Sensitivity.sensitivity_exact parameters
  simp only [← meanDelivered_eval] at exact
  exact exact

/-! ### The densities -/

/-- The posterior variance `v₀·v/(v₀+v)`, a positive. -/
ch def varianceValue (tuple : TypedTuple) ⊢ ℝ>0 :=
  priorVarianceValue * likelihoodVarianceValue / (priorVarianceValue + likelihoodVarianceValue)

/-- The posterior variance, delivered as a Church value. -/
noncomputable def varianceDelivered : ChurchValue typedEnvironment .positive :=
  ⟨varianceValue, (ValueEvidence.build? _ _ varianceValue).reconstruct (by repeat constructor)⟩

/-- The delivered variance is the posterior variance at every valid tuple. -/
@[trust_claim] theorem varianceDelivered_eval (parameters : Conjugate.Parameters) :
    (varianceDelivered.eval (typedOf parameters, ())).val =
      Conjugate.posteriorVarianceValue parameters :=
  (Conjugate.posteriorVarianceValue_eq parameters).symm

/-- Lebesgue measure at every valid tuple. -/
noncomputable abbrev lebesgue : Kernel (euclidean.validSpace ValidTuple) borel :=
  Kernel.const _ volume

/-- The prior draw over the tuple: `gaussian` at the prior mean and variance.
The posterior's density against the prior is stated against this program's
kernel, so the density's code can read the prior's parameters. -/
ch def priorDraw (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  gaussian (parameters.1.2, parameters.2.1)

/-- The prior's argument, `(priorMean, priorVariance)`. -/
def priorDrawArgument : [TypedTuple] ⊢ Polar.parameterType :=
  .pair priorMeanValue priorVarianceValue

@[trust_claim] theorem priorDraw_call : priorDraw = gaussian.subst (callSite priorDrawArgument) := rfl

@[trust_claim] theorem priorDrawArgument_measurable :
    ValueMeasurable typedEnvironment Polar.parameterOrder priorDrawArgument rfl := by
  repeat' churchEvidence

noncomputable def priorDrawMeaning : Interpretation typedEnvironment .real priorDraw :=
  gaussianMeaning.subst typedEnvironment (callSite priorDrawArgument)
    (callSite_measurable _ priorDrawArgument_measurable)

/-- Read through the request's encoding, the prior draw is the conjugate prior. -/
@[trust_claim] theorem priorDraw_precomp :
    ⟦priorDrawMeaning⟧.precomp tupleEncoding.encode
        tupleEncoding.encode_measurable = Conjugate.priorKernel :=
  Kernel.ext fun parameters => gaussian_law (Conjugate.priorParameters parameters)

/-- The posterior's density against Lebesgue measure, delivered as Church code.
`derive` carries the request to `posteriorDraw` through `family_conjugate`,
makes that a call of `gaussian` at the posterior parameters, and cuts the
call's registered certificate and realizer: the Gaussian density code at the
call's own arguments. -/
@[trust_claim] noncomputable def posteriorDensityAnswer :
    ChurchDensityCodeAnswer (euclidean.validSpace ValidTuple) typedEnvironment .real
      tupleEncoding.encode tupleEncoding.encode_measurable .prob
      family := by
  derive

/-- The likelihood's density against Lebesgue measure, delivered as Church
code: the library `gaussian` at `(latent, likelihoodVariance)`, read at the
observation, from the certificate and realizer registered at `gaussian`. -/
@[trust_claim] noncomputable def likelihoodDensityAnswer :
    ChurchDensityCodeAnswer parameterSpace Polar.Family.parameterEnvironment .real
      Polar.Family.encode Polar.Family.encode_measurable .prob gaussian := by
  derive

/-- The posterior's density against the prior, delivered as Church code: the
quotient of the two calls' Gaussian densities. Both are calls of `gaussian`, and
the registered ratio certificate is the quotient rule at them. The prior is
`priorDraw`'s kernel, which is `Conjugate.priorKernel` (`priorDraw_precomp`). -/
@[trust_claim] noncomputable def ratioDensityAnswer :
    ChurchDensityCodeAnswer (euclidean.validSpace ValidTuple) typedEnvironment .real
      tupleEncoding.encode tupleEncoding.encode_measurable .prob
      family (⟦priorDrawMeaning⟧.precomp tupleEncoding.encode
        tupleEncoding.encode_measurable) := by
  derive

/-! ### The prior predictive -/

/-- The prior predictive: a latent from the prior, then an observation from the
likelihood at that latent. -/
ch def predictive (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ := do
  let latent ← gaussian (parameters.1.2, parameters.2.1)
  gaussian (latent, parameters.2.2)

/-- The likelihood's argument, `(latent, likelihoodVariance)`. -/
def predictiveLikelihoodArgument : [TypedTuple, ℝ] ⊢ Polar.parameterType :=
  .pair (.var .head) (.snd (.snd (.var (.tail .head))))

@[trust_claim] theorem predictive_call :
    predictive = .bind (gaussian.subst (callSite priorDrawArgument))
      (gaussian.subst (callSite predictiveLikelihoodArgument)) := rfl

@[trust_claim] theorem predictiveLikelihoodArgument_measurable :
    ValueMeasurable (FirstOrderContext.cons .real typedEnvironment) Polar.parameterOrder
      predictiveLikelihoodArgument rfl := by
  repeat' churchEvidence

noncomputable def predictiveMeaning : Interpretation typedEnvironment .real predictive :=
  (gaussianMeaning.subst typedEnvironment (callSite priorDrawArgument)
      (callSite_measurable _ priorDrawArgument_measurable)).bind
    (gaussianMeaning.subst (FirstOrderContext.cons .real typedEnvironment)
      (callSite predictiveLikelihoodArgument)
      (callSite_measurable _ predictiveLikelihoodArgument_measurable))

/-- The prior predictive sampler. The program is generative, so it delivers
itself. -/
@[trust_claim] def predictiveSampler :
    ChurchSampleAnswer (euclidean.validSpace ValidTuple) typedEnvironment .real
      tupleEncoding.encode tupleEncoding.encode_measurable predictive :=
  (samplePlan _ _ _ _ _ predictive).reconstruct
    ⟨(HigherOrder.FirstOrderInterpretation.ofInterpretation predictiveMeaning).interpretable,
      ((Deliverable.self _).restrict _ _).transport
        (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation predictiveMeaning).symm, ⟨⟩⟩

/-- The likelihood density in the latent and the observation, jointly measurable. -/
@[trust_claim] theorem likelihood_measurable (variance : Carrier) :
    ENNRealMeasurable (Space.product borel borel)
      (fun pair : Carrier × Carrier => ENNReal.finite (Gaussian.density pair.1 variance pair.2)) :=
  ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Gaussian.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : Carrier × Carrier => ((pair.1, variance), pair.2))
    Gaussian.density_measurable
    (Space.pair_measurable
      (Space.pair_measurable (Space.first_measurable borel borel)
        (MeasurableMap.constant _ borel variance))
      (Space.second_measurable borel borel))

/-- The prior predictive's mass on a region: Tonelli exchanges the latent and the
observation, and at each observation the latent integral is the evidence. -/
@[trust_claim] theorem predictive_region (parameters : Conjugate.Parameters) {region : Set Carrier}
    (regionMeasurable : borel.Measurable region) :
    lintegral (Gaussian.law (Conjugate.priorMean parameters) (Conjugate.priorVariance parameters))
        (fun latent => Gaussian.law latent (Conjugate.likelihoodVariance parameters) region) =
      Gaussian.law (Conjugate.priorMean parameters)
        (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters)) region := by
  let joint : Carrier × Carrier → ENNReal := fun pair =>
    ENNReal.mul
      (ENNReal.finite (Gaussian.density (Conjugate.priorMean parameters)
        (Conjugate.priorVariance parameters) pair.1))
      (ENNReal.finite (Gaussian.density pair.1 (Conjugate.likelihoodVariance parameters) pair.2))
  have jointMeasurable : ENNRealMeasurable (Space.product borel borel) joint :=
    ENNRealMeasurable.mul
      ((Gaussian.density_measurable_slice _ _).comp (Space.first_measurable borel borel))
      (likelihood_measurable _)
  have regionFinite := volumeSFinite.restrict regionMeasurable
  have kernelMeasurable : ENNRealMeasurable borel
      (fun latent => Gaussian.law latent (Conjugate.likelihoodVariance parameters) region) := by
    have measurable := (Gaussian.kernel.measurable regionMeasurable).comp
      (Space.pair_measurable (MeasurableMap.identity borel)
        (MeasurableMap.constant borel borel (Conjugate.likelihoodVariance parameters)))
    simp only [Gaussian.kernel_apply] at measurable
    exact measurable
  calc
    _ = lintegral volume (fun latent =>
          ENNReal.mul (ENNReal.finite (Gaussian.density (Conjugate.priorMean parameters)
            (Conjugate.priorVariance parameters) latent))
          (Gaussian.law latent (Conjugate.likelihoodVariance parameters) region)) := by
      rw [Gaussian.law_eq_withDensity _ _ parameters.property.1]
      exact lintegral_withDensity volume (Gaussian.density_measurable_slice _ _) kernelMeasurable
    _ = lintegral volume (fun latent =>
          lintegral (volume.restrict region) (fun observation => joint (latent, observation))) := by
      apply lintegral_congr
      intro latent
      rw [Gaussian.law_apply _ _ parameters.property.2 regionMeasurable,
        ← lintegral_smul _ _ (Gaussian.density_measurable_slice latent _)]
    _ = lintegral (Measure.prod volume (volume.restrict region) regionFinite) joint :=
      (lintegral_prod _ _ regionFinite jointMeasurable).symm
    _ = lintegral (volume.restrict region) (fun observation =>
          lintegral volume (fun latent => joint (latent, observation))) :=
      lintegral_prod_symm _ _ volumeSFinite regionFinite jointMeasurable
    _ = lintegral (volume.restrict region) (fun observation =>
          ENNReal.finite (Gaussian.density (Conjugate.priorMean parameters)
            (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters))
            observation)) := by
      apply lintegral_congr
      intro observation
      let atObservation : Conjugate.Parameters :=
        ⟨((observation, Conjugate.priorMean parameters),
          (Conjugate.priorVariance parameters, Conjugate.likelihoodVariance parameters)),
          parameters.property⟩
      refine Eq.trans ?_ (Conjugate.unnormalizedPosterior_mass atObservation)
      change _ = ((Conjugate.priorKernel atObservation).withDensity
        (fun latent => ENNReal.finite (Conjugate.likelihoodDensity atObservation latent))) Set.univ
      rw [Measure.withDensity_apply _ _ borel.univ, Measure.restrict_univ]
      change lintegral volume (fun latent => ENNReal.mul
          (ENNReal.finite (Gaussian.density (Conjugate.priorMean parameters)
            (Conjugate.priorVariance parameters) latent))
          (ENNReal.finite (Gaussian.density latent (Conjugate.likelihoodVariance parameters)
            observation))) =
        lintegral (Gaussian.law (Conjugate.priorMean parameters) (Conjugate.priorVariance parameters))
        (fun latent => ENNReal.finite
          (Gaussian.density latent (Conjugate.likelihoodVariance parameters) observation))
      rw [Gaussian.law_eq_withDensity _ _ parameters.property.1, lintegral_withDensity volume
        (Gaussian.density_measurable_slice (Conjugate.priorMean parameters)
          (Conjugate.priorVariance parameters))
        (ENNRealMeasurable.comp
          (map := fun pair : Carrier × Carrier => ENNReal.finite
            (Gaussian.density pair.1 (Conjugate.likelihoodVariance parameters) pair.2))
          (before := fun latent : Carrier => (latent, observation))
          (likelihood_measurable (Conjugate.likelihoodVariance parameters))
          (Space.pair_measurable (MeasurableMap.identity borel)
            (MeasurableMap.constant borel borel observation)))]
    _ = _ := (Gaussian.law_apply _ _ (add_positive parameters.property.1 parameters.property.2)
      regionMeasurable).symm

/-- The prior predictive denotes the evidence law, the Normal at the prior mean
and the summed variance, at every valid tuple. -/
@[trust_claim] theorem predictive_law (parameters : Conjugate.Parameters) :
    ⟦predictiveMeaning⟧ (typedOf parameters, ()) =
      kernel (Conjugate.evidenceParameters parameters) := by
  rw [show ⟦predictiveMeaning⟧ (typedOf parameters, ()) = _ from Meaning.bind_apply _ _ _]
  have prior : (gaussianMeaning.subst typedEnvironment (callSite priorDrawArgument)
      (callSite_measurable _ priorDrawArgument_measurable)).meaning.kernel (typedOf parameters, ()) =
      kernel (Conjugate.priorParameters parameters) :=
    gaussian_law (Conjugate.priorParameters parameters)
  apply Measure.ext
  intro region regionMeasurable
  rw [Measure.bind_apply _ _ regionMeasurable, prior]
  have likelihood : ∀ latent : Carrier,
      (gaussianMeaning.subst (FirstOrderContext.cons .real typedEnvironment)
        (callSite predictiveLikelihoodArgument)
        (callSite_measurable _ predictiveLikelihoodArgument_measurable)).meaning.kernel
          (latent, typedOf parameters, ()) region =
        Gaussian.law latent (Conjugate.likelihoodVariance parameters) region := fun latent => by
    rw [show (gaussianMeaning.subst (FirstOrderContext.cons .real typedEnvironment)
        (callSite predictiveLikelihoodArgument)
        (callSite_measurable _ predictiveLikelihoodArgument_measurable)).meaning.kernel
          (latent, typedOf parameters, ()) =
        kernel ⟨(latent, Conjugate.likelihoodVariance parameters), parameters.property.2⟩ from
      gaussian_law ⟨(latent, Conjugate.likelihoodVariance parameters), parameters.property.2⟩]
    rfl
  refine Eq.trans (lintegral_congr _ likelihood) ?_
  change lintegral (Gaussian.law (Conjugate.priorMean parameters) (Conjugate.priorVariance parameters))
      (fun latent => Gaussian.law latent (Conjugate.likelihoodVariance parameters) region) =
    Gaussian.law (Conjugate.priorMean parameters)
      (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters)) region
  exact predictive_region parameters regionMeasurable
end RePPL.Examples.Gaussian
