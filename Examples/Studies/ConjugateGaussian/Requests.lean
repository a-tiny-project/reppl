module
public import RePPL.Inference.Density.Distributions.NormalCeiling
meta import RePPL.Inference.Density.Distributions.NormalCeiling
public import RePPL.Inference.Density.Distributions.NormalPolarFamily
meta import RePPL.Inference.Density.Distributions.NormalPolarFamily
public import RePPL.Inference.Density.Distributions.ChurchFacts
meta import RePPL.Inference.Density.Distributions.ChurchFacts
public import RePPL.Inference.Density.Distributions.Normal
meta import RePPL.Inference.Density.Distributions.Normal
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ConjugateGaussian.Conjugacy
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.ADEV.Requests.Parameters
public import RePPL.Distributions.Normal.Sensitivity
public import RePPL.Inference.Exact.Distributions.NormalDelivery
public import RePPL.Inference.Density.Densities.Gaussian
public import RePPL.Distributions.Normal.Density
meta import Trust.Claim
meta import Examples.Studies.ConjugateGaussian.Conjugacy
meta import RePPL.Inference.ADEV.Requests.Parameters
meta import RePPL.Distributions.Normal.Sensitivity

@[expose] public section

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
  line through `tupleEncoding`: `Examples.Studies.ConjugateGaussian.ADEV` answers it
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

namespace Examples.Studies.ConjugateGaussian.Requests

open Examples.Studies.ConjugateGaussian.Model Examples.Studies.ConjugateGaussian.Conjugacy
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Safe.Call (callSite)

/-! ### The typed tuple's encoding -/

/-- A valid tuple as the typed tuple: the observation and the prior mean as
themselves, each variance as a positive. The product's domain asks the same two
positivities `ValidTuple` does, so the encoding is read on `ValidTuple`. -/
@[trust_claim] noncomputable def tupleEncoding :
    ParameterEncoding euclidean ValidTuple TypedTuple Tuple :=
  ((identityEncoding (.product .real .real) (fun _ => True)).product
      (positiveEncoding.product positiveEncoding)).restrict
    fun _ valid => ⟨trivial, valid⟩

/-- A valid tuple as a conjugate parameter: its four coordinates' values. -/
def conjugateOf (point : { point : Tuple.denote base // ValidTuple point }) :
    Conjugate.Parameters :=
  ⟨((point.val.1.1.val, point.val.1.2.val), (point.val.2.1.val, point.val.2.2.val)), point.property⟩

/-- A conjugate parameter as a valid tuple. -/
def validOf (parameters : Conjugate.Parameters) :
    { point : Tuple.denote base // ValidTuple point } :=
  ⟨((⟨parameters.val.1.1, base.in_all _⟩, ⟨parameters.val.1.2, base.in_all _⟩),
      (⟨parameters.val.2.1, base.in_all _⟩, ⟨parameters.val.2.2, base.in_all _⟩)),
    parameters.property⟩

theorem conjugateOf_measurable :
    MeasurableMap (euclidean.validSpace ValidTuple) Conjugate.parameterSpace conjugateOf := by
  intro region measurable
  obtain ⟨target, targetMeasurable, rfl⟩ :=
    (Space.comap_measurable_iff (fun parameters : Conjugate.Parameters => parameters.val)
      (Space.product (Space.product borel borel) (Space.product borel borel)) region).mp measurable
  have point : MeasurableMap (euclidean.validSpace ValidTuple) euclidean.firstOrder.space
      Subtype.val := Space.comap_map Subtype.val _
  have value : MeasurableMap (FirstOrder.real .all).space borel Subtype.val :=
    Space.comap_map Subtype.val borel
  exact (Space.pair_measurable
      (Space.pair_measurable
        (MeasurableMap.comp value
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.first_measurable _ _) point)))
        (MeasurableMap.comp value
          (MeasurableMap.comp (Space.second_measurable _ _)
            (MeasurableMap.comp (Space.first_measurable _ _) point))))
      (Space.pair_measurable
        (MeasurableMap.comp value
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _) point)))
        (MeasurableMap.comp value
          (MeasurableMap.comp (Space.second_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _) point)))))
    targetMeasurable

/-! ### The posterior sampler

`derive` reads `family`'s safety through its tuple substitution by opening the
posterior to its model and citing the library's registered facts: the
Gaussian's safety and the likelihood's ceiling. -/

/-- The posterior sampler, by `derive`. The family agrees with `posteriorDraw`
only at valid tuples, and those are the request's points, so the registered
conjugacy `family_conjugate` carries the delivery to `posteriorDraw`, which
delivers itself. The answer is continuous, so the definition is
`noncomputable`, and its exhibit runs through `#run` or `#deliver`. -/
@[trust_claim] request posteriorSampleAnswer :
    ChurchSampleAnswer (euclidean.validSpace ValidTuple) typedEnvironment (.real .all)
      tupleEncoding.encode tupleEncoding.encode_measurable family := derive

/-- The sampler's law at a valid tuple is the conjugate posterior. -/
@[trust_claim] theorem posterior_sample_law (parameters : Conjugate.Parameters) :
    familyView (euclidean.validSpace ValidTuple) typedEnvironment (.real .all) tupleEncoding.encode
        tupleEncoding.encode_measurable posteriorSampleAnswer.target (validOf parameters) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable :=
  (law_target_reading_apply posteriorSampleAnswer (law_meaning posteriorSampleAnswer)
      (validOf parameters)).trans
    (family_law _ parameters)

/-! ### The posterior mean -/

/-- The tuple's four coordinates, as values over it. -/
def observationValue : [TypedTuple] ⊢ ℝ := ch% tuple ⊢ tuple.1.1
def priorMeanValue : [TypedTuple] ⊢ ℝ := ch% tuple ⊢ tuple.1.2
def priorVarianceValue : [TypedTuple] ⊢ ℝ>0 := ch% tuple ⊢ tuple.2.1
def likelihoodVarianceValue : [TypedTuple] ⊢ ℝ>0 := ch% tuple ⊢ tuple.2.2

/-- The posterior mean `(v₀·y + v·μ₀)/(v₀+v)`. Its denominator is positive. -/
ch def meanValue (tuple : TypedTuple) ⊢ ℝ :=
  (toReal priorVarianceValue * observationValue +
      toReal likelihoodVarianceValue * priorMeanValue) /
    (priorVarianceValue + likelihoodVarianceValue)

noncomputable def meanDelivered : ChurchValue typedEnvironment (.real .all) :=
  ⟨meanValue, (ValueEvidence.build? _ _ meanValue).reconstruct (by repeat constructor)⟩

/-- The delivered mean is the posterior mean at every valid tuple. -/
@[trust_claim] theorem meanDelivered_eval (parameters : Conjugate.Parameters) :
    (meanDelivered.eval (typedOf parameters, ())).val =
      Conjugate.posteriorMeanValue parameters := by
  simp only [meanDelivered, ChurchValue.eval, meanValue, observationValue, priorMeanValue,
    priorVarianceValue, likelihoodVarianceValue, phrase_eval, Var.get]
  exact (Conjugate.posteriorMeanValue_eq parameters).symm

/-- The posterior mean at a valid tuple. -/
noncomputable def posteriorMeanAt (point : { point : Tuple.denote base // ValidTuple point }) :
    Carrier :=
  Conjugate.posteriorMeanValue (conjugateOf point)

/-- The delivered mean realizes the posterior mean at every valid tuple. -/
@[church, trust_claim]
noncomputable def meanRealizer :
    RePPL.Inference.Core.Request.Realizer (churchRealScalarFamily typedEnvironment tupleEncoding.encode)
      posteriorMeanAt :=
  ⟨meanDelivered, fun point => meanDelivered_eval (conjugateOf point)⟩

/-- The family's mean at every valid tuple, under any reading of it: the
family is the conjugate posterior there, and the posterior's mean is
`posteriorMeanValue`. -/
@[church, trust_claim]
theorem family_mean_integral
    {reading : FirstOrderInterpretation typedEnvironment (.real .all) family} :
    ∀ point : { point : Tuple.denote base // ValidTuple point },
      HasRealIntegral
        ((reading.kernel.precomp tupleEncoding.encode tupleEncoding.encode_measurable).toFun point)
        (fun latent => latent.val) (posteriorMeanAt point) := by
  intro point
  show HasRealIntegral (reading.kernel (typedOf (conjugateOf point), ())) _ _
  rw [family_law reading (conjugateOf point)]
  exact HasRealIntegral.map Carrier.Stock.Real.realLift_measurable
    (Space.comap_map Subtype.val borel) (Conjugate.posterior_mean_integral (conjugateOf point))

/-- The posterior mean, by `derive`: the plan takes the registered
interpretation, the registered integral at every valid tuple, and the
registered realizer of the value it names. -/
@[trust_claim] request posteriorMean :
    ChurchRealIntegralAnswer (euclidean.validSpace ValidTuple) typedEnvironment (.real .all)
      tupleEncoding.encode tupleEncoding.encode_measurable .prob family
      (fun _ latent => latent.val) := derive

/-! ### The exact sensitivity -/

/-- The slope of the posterior mean in the prior mean, `v/(v₀+v)`. -/
ch def slopeValue (tuple : TypedTuple) ⊢ ℝ :=
  toReal likelihoodVarianceValue / (priorVarianceValue + likelihoodVarianceValue)

noncomputable def slopeDelivered : ChurchValue typedEnvironment (.real .all) :=
  ⟨slopeValue, (ValueEvidence.build? _ _ slopeValue).reconstruct (by repeat constructor)⟩

/-! ### The densities -/

/-- The posterior variance `v₀·v/(v₀+v)`, a positive. -/
ch def varianceValue (tuple : TypedTuple) ⊢ ℝ>0 :=
  priorVarianceValue * likelihoodVarianceValue / (priorVarianceValue + likelihoodVarianceValue)

/-- The prior's argument, `(priorMean, priorVariance)`. -/
def priorDrawArgument : [TypedTuple] ⊢ Polar.Proposal.parameterType :=
  ch% (priorMeanValue, priorVarianceValue)

/-- The prior draw's argument reads the prior's parameters off the tuple. -/
theorem priorDrawArgument_eval {pure} (parameters : Conjugate.Parameters) :
    Phrase.eval base priorDrawArgument pure (typedOf parameters, ()) =
      RePPL.Distributions.Normal.encode (Conjugate.priorParameters parameters) := by
  simp only [priorDrawArgument, priorMeanValue, priorVarianceValue, phrase_eval, Var.get] <;> rfl

@[trust_claim] theorem priorDraw_call :
    priorDraw =
      (gaussian.subst (callSite priorDrawArgument) : Code [TypedTuple] .prob (.real .all)) :=
  rfl

theorem priorDrawMeaning : FirstOrderInterpretation typedEnvironment (.real .all) priorDraw := by
  derive

/-- Read through the request's encoding, the prior draw is the conjugate prior. -/
@[trust_claim] theorem priorDraw_precomp :
    (priorDrawMeaning).kernel.precomp tupleEncoding.encode tupleEncoding.encode_measurable =
      (Conjugate.priorKernel.precomp conjugateOf conjugateOf_measurable).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable :=
  Kernel.ext fun point => by
    have call : FirstOrderInterpretation typedEnvironment (.real .all)
        (gaussian.subst (callSite priorDrawArgument)) := priorDrawMeaning
    rw [FirstOrderInterpretation.kernel_congr priorDrawMeaning call priorDraw_call]
    erw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_call (carrier := Polar.Proposal.parameterOrder)
      call ⟨Polar.Family.Kernel.gaussian_safe⟩ rfl _ (priorDrawArgument_eval (conjugateOf point))]
    rw [Kernel.map_apply, Kernel.precomp_apply]
    exact Polar.Family.Kernel.gaussian_kernel _ (Conjugate.priorParameters (conjugateOf point))

/-- The posterior's density against Lebesgue measure, delivered as Church code.
`derive` carries the request to `posteriorDraw` through `family_conjugate`,
makes that a call of `gaussian` at the posterior parameters, and cuts the
call's registered certificate and realizer: the Gaussian density code at the
call's own arguments. -/
@[trust_claim] request posteriorDensityAnswer :
    ChurchDensityCodeAnswer (euclidean.validSpace ValidTuple) typedEnvironment (.real .all)
      tupleEncoding.encode tupleEncoding.encode_measurable .prob
      family := derive

/-- The likelihood's density against Lebesgue measure, delivered as Church
code: the library `gaussian` at `(latent, likelihoodVariance)`, read at the
observation, from the certificate and realizer registered at `gaussian`. -/
@[trust_claim] request likelihoodDensityAnswer :
    ChurchDensityCodeAnswer parameterSpace Polar.Family.Kernel.parameterEnvironment (.real .all)
      RePPL.Inference.Exact.Distributions.NormalDelivery.encode RePPL.Inference.Exact.Distributions.NormalDelivery.encode_measurable .prob gaussian := derive

/-- The posterior's density against the prior, delivered as Church code: the
quotient of the two calls' Gaussian densities. Both are calls of `gaussian`, and
the registered ratio certificate is the quotient rule at them. The prior is
`priorDraw`'s kernel, which is `Conjugate.priorKernel` (`priorDraw_precomp`). -/
@[trust_claim] request ratioDensityAnswer :
    ChurchDensityCodeAnswer (euclidean.validSpace ValidTuple) typedEnvironment (.real .all)
      tupleEncoding.encode tupleEncoding.encode_measurable .prob
      family ((priorDrawMeaning).kernel.precomp tupleEncoding.encode
        tupleEncoding.encode_measurable) := derive

/-! ### The prior predictive -/

/-- The likelihood's argument, `(latent, likelihoodVariance)`. -/
def predictiveLikelihoodArgument : [TypedTuple, ℝ] ⊢ Polar.Proposal.parameterType :=
  ch% tuple, latent ⊢ (latent, tuple.2.2)

@[trust_claim] theorem predictive_call :
    predictive =
      (.bind (gaussian.subst (callSite priorDrawArgument))
        (gaussian.subst (callSite predictiveLikelihoodArgument)) :
        Code [TypedTuple] .prob (.real .all)) :=
  rfl

theorem predictiveMeaning : FirstOrderInterpretation typedEnvironment (.real .all) predictive := by
  derive

/-- The prior predictive sampler. The program is generative, so it delivers
itself. -/
@[trust_claim] def predictiveSampler :
    ChurchSampleAnswer (euclidean.validSpace ValidTuple) typedEnvironment (.real .all)
      tupleEncoding.encode tupleEncoding.encode_measurable predictive :=
  (samplePlan _ _ _ _ _ predictive).reconstruct
    ⟨predictiveMeaning.safe, (Deliverable.self predictiveMeaning).restrict _ _, ⟨⟩⟩

end Examples.Studies.ConjugateGaussian.Requests
