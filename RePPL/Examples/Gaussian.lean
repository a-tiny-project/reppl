import RePPL.Ch.Surface.Notation
import RePPL.Distributions.Normal.Density
import RePPL.Distributions.Normal.Conjugate
import RePPL.Distributions.Normal.VarianceLikelihood
import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ag.Derive
import Trust.Claim

/-! The conjugate Gaussian model as a Church program.

A latent draws from the prior `gaussian (priorMean, priorVariance)`. The
observation's likelihood, the library's `Normal.likelihood`, scores it, and the
latent is returned. Both variances are positive reals:

```
ch def model (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    ⊢ Measure ℝ := do
  let latent ← gaussian (priorMean, priorVariance)
  score (toNNReal (likelihood observation latent likelihoodVariance))
  return latent
```

The scored weight `exp(-(y-x)² ⊘ (2v)) / √(2vπ)` is a positive real, the
likelihood density itself (`weight_value`), with λCh's `π` the Gaussian-integral
π the density is stated with. Every row in it is total on its carrier, so it
scores with no clamp. So the model's kernel is the unnormalized posterior
(`model_law`), and its mass is the evidence (`model_mass`).
`posterior_conjugacy` states that the normalized model is exactly the Normal
law at the posterior parameters, and `posteriorGaussian_law` states that the
program `posteriorGaussian` denotes that same law.

Every input is a conjugate parameter tuple, since both variances are positive
by their type (`parametersOf`). So the model is normalizable at every input
(`model_normalizable`), and the conjugacy holds at every input.

The program `posterior` normalizes the model, and `family` reads it at one
tuple `((observation, priorMean), (priorVariance, likelihoodVariance))`. The
requests are stated over the ambient real tuple `Tuple` and its valid points
`ValidTuple`, and reach the typed tuple through `tupleEncoding`
(`RePPL.Examples.Gaussian.Requests`). `posterior_conjugate` and
`family_conjugate` register the conjugacy as rewrites at every input.

The continuous ADEV estimator for this model lives beside it, in
`RePPL.Examples.Gaussian.ADEV`, which the fold owns.
-/

set_option autoImplicit false

namespace RePPL.Examples.Gaussian

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis
open RePPL.Distributions.Normal
open RePPL.Distributions.Normal.Polar.Family (gaussian gaussianMeaning gaussian_law)

/-! ### The programs -/

/-- The conjugate model before normalization. The weight is the likelihood
density of the observation at the latent, a positive real read as a weight. -/
ch def model (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    ⊢ Measure ℝ := do
  let latent ← gaussian (priorMean, priorVariance)
  score (toNNReal (likelihood observation latent likelihoodVariance))
  return latent

/-- The model's prior draw, over the same four parameters. -/
ch def prior (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    ⊢ Prob ℝ := gaussian (priorMean, priorVariance)

/-- The posterior as a draw from `gaussian` at the posterior parameters, the
precision-weighted mean and the harmonic variance. Both are rational in the
parameters, and the variance is positive. -/
ch def posteriorGaussian (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0)
    (likelihoodVariance : ℝ>0) ⊢ Prob ℝ :=
  gaussian ((toReal priorVariance * observation + toReal likelihoodVariance * priorMean) /
      (priorVariance + likelihoodVariance),
    priorVariance * likelihoodVariance / (priorVariance + likelihoodVariance))

/-- The posterior: the model, normalized. -/
ch def posterior (observation : ℝ) (priorMean : ℝ) (priorVariance : ℝ>0)
    (likelihoodVariance : ℝ>0) ⊢ Prob ℝ :=
  normalize (model observation priorMean priorVariance likelihoodVariance)

/-- The posterior over one parameter, the tuple `((observation, priorMean),
(priorVariance, likelihoodVariance))`. It exists because a directional request
takes one parameter, and every request below goes through it. -/
ch def family (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  posterior parameters.1.1 parameters.1.2 parameters.2.1 parameters.2.2

/-- The posterior sampler over the same tuple: one draw from `gaussian` at the
posterior parameters. -/
ch def posteriorDraw (parameters : (ℝ × ℝ) × (ℝ>0 × ℝ>0)) ⊢ Prob ℝ :=
  posteriorGaussian parameters.1.1 parameters.1.2 parameters.2.1 parameters.2.2

/-! ### Parameters -/

/-- The programs' context, head first: likelihood variance, prior variance,
prior mean, observation. Both variances are positive. -/
abbrev Context : Ctx := [.positive, .positive, .real, .real]

theorem environment : FirstOrderContext Context :=
  FirstOrderContext.cons .positive (FirstOrderContext.cons .positive
    (FirstOrderContext.cons .real (FirstOrderContext.cons .real True.intro)))

/-- A conjugate parameter tuple, read into the programs' context. -/
def encode (parameters : Conjugate.Parameters) : Env base Context :=
  (⟨Conjugate.likelihoodVariance parameters, parameters.property.2⟩,
    ⟨Conjugate.priorVariance parameters, parameters.property.1⟩,
    Conjugate.priorMean parameters, Conjugate.observation parameters, ())

/-- Every input is a conjugate parameter tuple. -/
def parametersOf (input : Env base Context) : Conjugate.Parameters :=
  ⟨((input.2.2.2.1, input.2.2.1), (input.2.1.val, input.1.val)),
    ⟨input.2.1.property, input.1.property⟩⟩

@[trust_claim] theorem encode_parametersOf (input : Env base Context) : encode (parametersOf input) = input :=
  rfl

/-! ### Calls of `gaussian` -/

/-- The substitution a one-argument call builds: the callee's parameter becomes
the argument. -/
abbrev callSite {target : Ctx} {bound : Ty} (argument : target ⊢ bound) :
    Substitution [bound] target :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution) (Substitution.single argument)

/-- A call with a measurable argument is a measurable substitution. -/
@[trust_claim] theorem callSite_measurable {target : Ctx} {bound : Ty}
    {targetEnvironment : FirstOrderContext target} (carrier : FirstOrder bound)
    {argument : target ⊢ bound} {pure : Pure argument}
    (measurable : ValueMeasurable targetEnvironment carrier argument pure) :
    MeasurableSubstitution (FirstOrderContext.cons (context := []) carrier True.intro)
      targetEnvironment (callSite argument) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact nomatch boundVar
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar => exact nomatch boundVar

/-- The prior's argument, `(priorMean, priorVariance)`. -/
def priorArgument : Context ⊢ Polar.parameterType :=
  .pair (.var (.tail (.tail .head))) (.var (.tail .head))

@[trust_claim] theorem prior_site : prior = gaussian.subst (callSite priorArgument) := rfl

theorem priorArgument_measurable :
    ValueMeasurable environment Polar.parameterOrder priorArgument rfl :=
  ValueMeasurable.pair (ValueMeasurable.var environment _) (ValueMeasurable.var environment _)

noncomputable def priorMeaning : Interpretation environment .real prior :=
  gaussianMeaning.subst environment (callSite priorArgument)
    (callSite_measurable _ priorArgument_measurable)

/-- The prior draw denotes the conjugate prior. -/
@[trust_claim] theorem prior_law (parameters : Conjugate.Parameters) :
    priorMeaning.meaning.kernel (encode parameters) = Conjugate.priorKernel parameters :=
  gaussian_law (Conjugate.priorParameters parameters)

/-- The posterior's argument, the posterior mean and the positive posterior
variance. -/
def posteriorArgument : Context ⊢ Polar.parameterType :=
  .pair
    (.realDivPositive
      (.realAdd (.realMul (.positiveToReal (.var (.tail .head))) (.var (.tail (.tail (.tail .head)))))
        (.realMul (.positiveToReal (.var .head)) (.var (.tail (.tail .head)))))
      (.positiveAdd (.var (.tail .head)) (.var .head)))
    (.positiveDiv (.positiveMul (.var (.tail .head)) (.var .head))
      (.positiveAdd (.var (.tail .head)) (.var .head)))

@[trust_claim] theorem posterior_site : posteriorGaussian = gaussian.subst (callSite posteriorArgument) := rfl

theorem posteriorArgument_measurable :
    ValueMeasurable environment Polar.parameterOrder posteriorArgument rfl :=
  ValueMeasurable.pair
    (ValueMeasurable.realDivPositive
      (ValueMeasurable.realAdd
        (ValueMeasurable.realMul (ValueMeasurable.positiveToReal (ValueMeasurable.var environment _)) (ValueMeasurable.var environment _))
        (ValueMeasurable.realMul (ValueMeasurable.positiveToReal (ValueMeasurable.var environment _)) (ValueMeasurable.var environment _)))
      (ValueMeasurable.positiveAdd (ValueMeasurable.var environment _) (ValueMeasurable.var environment _)))
    (ValueMeasurable.positiveDiv (ValueMeasurable.positiveMul (ValueMeasurable.var environment _) (ValueMeasurable.var environment _))
      (ValueMeasurable.positiveAdd (ValueMeasurable.var environment _) (ValueMeasurable.var environment _)))

noncomputable def posteriorGaussianMeaning : Interpretation environment .real posteriorGaussian :=
  gaussianMeaning.subst environment (callSite posteriorArgument)
    (callSite_measurable _ posteriorArgument_measurable)

/-- The posterior program denotes the Normal law at the posterior parameters.
Its arguments evaluate to `Gaussian.posteriorMean` and
`Gaussian.posteriorVariance` by definition. -/
@[trust_claim] theorem posteriorGaussian_law (parameters : Conjugate.Parameters) :
    posteriorGaussianMeaning.meaning.kernel (encode parameters) =
      Conjugate.posteriorKernel parameters :=
  gaussian_law (Conjugate.posteriorParameters parameters)

/-! ### The score -/

/-- The model's context once the latent is bound. -/
abbrev latentEnvironment : FirstOrderContext (.real :: Context) :=
  FirstOrderContext.cons .real environment

/-- The exponent `-((observation - latent)² ⊘ (2 * likelihoodVariance))`. -/
def exponent : (Context, ℝ) ⊢ ℝ :=
  .realNeg (.realDivPositive
    (.realMul (.realSub (.var (.tail (.tail (.tail (.tail .head))))) (.var .head))
      (.realSub (.var (.tail (.tail (.tail (.tail .head))))) (.var .head)))
    (.positiveMul (.positive ⟨2, by decide⟩) (.var (.tail .head))))

/-- `2vπ`, positive. -/
def spread : (Context, ℝ) ⊢ ℝ>0 :=
  .positiveMul (.positiveMul (.positive ⟨2, by decide⟩) (.var (.tail .head))) .positivePi

/-- The scored weight, the exponential over the root, read as a weight with no
clamp. -/
def weight : (Context, ℝ) ⊢ ℝ≥0 :=
  ch% latent ⊢ toNNReal (exp exponent / sqrt spread)

theorem weight_measurable : ValueMeasurable latentEnvironment .nnreal weight rfl :=
  ValueMeasurable.positiveToNNReal (ValueMeasurable.positiveDiv
    (ValueMeasurable.expPositive (ValueMeasurable.realNeg (ValueMeasurable.realDivPositive
      (ValueMeasurable.realMul
        (ValueMeasurable.realSub (ValueMeasurable.var _ _) (ValueMeasurable.var _ _))
        (ValueMeasurable.realSub (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)))
      (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _) (ValueMeasurable.var _ _)))))
    (ValueMeasurable.positiveSqrt (ValueMeasurable.positiveMul
      (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _) (ValueMeasurable.var _ _))
      (ValueMeasurable.nullary _ _))))

theorem latent_measurable :
    ValueMeasurable (FirstOrderContext.cons .unit latentEnvironment) .real
      (.var (.tail .head)) rfl :=
  ValueMeasurable.var _ _

/-- Everything after the prior draw: the score and the return. -/
noncomputable def scoreMeaning :
    Interpretation latentEnvironment .real
      (Code.bind (.score weight) (.ret (.var (.tail .head)))) :=
  (Interpretation.score weight weight_measurable).bind
    (Interpretation.ret (.var (.tail .head)) latent_measurable)

/-- The model is the prior draw followed by the score. The two trees agree by
definition, which the type of this interpretation checks. -/
noncomputable def modelMeaning : Interpretation environment .real model :=
  priorMeaning.bind scoreMeaning

/-! ### The weight is the likelihood -/

/-- The scored weight at a latent is the likelihood density:
`Gaussian.normalizer` is the root of `2πv` with the same π, and the weight's
root reads `2vπ`. -/
@[trust_claim] theorem weight_value (parameters : Conjugate.Parameters) (latent : Carrier) :
    weight.eval base rfl (latent, encode parameters) =
      Conjugate.likelihoodDensity parameters latent := by
  apply NNReal.ext
  rw [Conjugate.likelihoodDensity, Gaussian.density_toReal]
  show div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2)
      (Conjugate.likelihoodVariance parameters)) pi))).val =
    div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi)
      (Conjugate.likelihoodVariance parameters)))).toReal
  rw [mul_assoc, mul_comm (Conjugate.likelihoodVariance parameters) pi, ← mul_assoc]
  rfl

/-! ### The model's law -/

/-- At a latent, the score is the likelihood-weighted point mass. -/
@[trust_claim] theorem scoreMeaning_apply (parameters : Conjugate.Parameters) (latent : Carrier) :
    scoreMeaning.meaning.kernel (latent, encode parameters) =
      Conjugate.weightedDirac parameters latent :=
  (Interpretation.score_ret_apply weight weight_measurable _ latent_measurable _).trans
    (congrArg (fun value => Measure.smul (ENNReal.finite value) (Measure.dirac borel latent))
      (weight_value parameters latent))

/-- The model's kernel is the unnormalized posterior. -/
@[trust_claim] theorem model_law (parameters : Conjugate.Parameters) :
    modelMeaning.meaning.kernel (encode parameters) =
      Conjugate.unnormalizedPosterior parameters := by
  refine (Meaning.bind_apply priorMeaning.meaning scoreMeaning.meaning _).trans ?_
  rw [← Conjugate.bind_weightedDirac]
  apply Measure.ext
  intro region measurable
  refine (Measure.bind_apply _ _ measurable).trans ?_
  refine Eq.trans ?_ (Measure.bind_apply _ _ measurable).symm
  erw [prior_law]
  apply lintegral_congr
  intro latent
  change scoreMeaning.meaning.kernel (latent, encode parameters) region = _
  rw [scoreMeaning_apply]

/-- The model's mass is the evidence. -/
@[trust_claim] theorem model_mass (parameters : Conjugate.Parameters) :
    modelMeaning.meaning.kernel (encode parameters) Set.univ =
      ENNReal.finite (Conjugate.evidence parameters) :=
  (congrArg (fun measure => measure Set.univ) (model_law parameters)).trans
    (Conjugate.unnormalizedPosterior_mass parameters)

/-- The model has positive finite mass at every input, since both variances
are positive by their type. -/
@[trust_claim] theorem model_normalizable (input : Env base Context) :
    Measure.IsNormalizable (modelMeaning.meaning.kernel input) := by
  rw [← encode_parametersOf input, model_law]
  exact Conjugate.normalizable (parametersOf input)

/-- Conjugacy: normalizing the model's measure gives the Normal law at the
posterior parameters, which is what `posteriorGaussian` denotes. -/
@[trust_claim] theorem posterior_conjugacy (parameters : Conjugate.Parameters) :
    Measure.normalize (modelMeaning.meaning.kernel (encode parameters))
        (model_normalizable (encode parameters)) =
      posteriorGaussianMeaning.meaning.kernel (encode parameters) := by
  rw [posteriorGaussian_law]
  apply Measure.normalize_eq_of_smul_eq
  rw [model_mass, model_law]
  exact (Conjugate.unnormalizedPosterior_apply parameters).symm

/-! ### The posterior program -/

/-- The call `model observation priorMean priorVariance likelihoodVariance` in
`posterior` passes each parameter to itself. -/
def modelSite : Substitution Context Context :=
  Substitution.comp (Substitution.lift (Substitution.comp (Substitution.lift
    (Substitution.comp (Substitution.lift (Substitution.comp
      (Substitution.lift Surface.closedSubstitution)
      (Substitution.single (.var (.tail (.tail (.tail .head))) : Context ⊢ ℝ))))
      (Substitution.single (.var (.tail (.tail .head)) : Context ⊢ ℝ))))
    (Substitution.single (.var (.tail .head) : Context ⊢ ℝ>0))))
  (Substitution.single (.var .head : Context ⊢ ℝ>0))

@[trust_claim] theorem posterior_call : posterior = .normalize (model.subst modelSite) := rfl

@[trust_claim] theorem modelSite_measurable : MeasurableSubstitution environment environment modelSite where
  pure := fun bound => by
    cases bound with
    | head => rfl
    | tail bound => cases bound with
      | head => rfl
      | tail bound => cases bound with
        | head => rfl
        | tail bound => cases bound with
          | head => rfl
          | tail bound => exact nomatch bound
  measurable := fun bound => by
    cases bound with
    | head => exact ValueMeasurable.var environment _
    | tail bound => cases bound with
      | head => exact ValueMeasurable.var environment _
      | tail bound => cases bound with
        | head => exact ValueMeasurable.var environment _
        | tail bound => cases bound with
          | head => exact ValueMeasurable.var environment _
          | tail bound => exact nomatch bound

/-- The posterior's model, under the call's substitution, has positive finite
mass at every input for every interpretation of it. -/
@[trust_claim] theorem model_subst_normalizable
    (interpretation : Interpretation environment .real (model.subst modelSite))
    (input : Env base Context) :
    Measure.IsNormalizable (⟦interpretation⟧ input) := by
  rw [congrArg (fun kernel => kernel input) (Interpretation.unique interpretation
    (modelMeaning.subst environment modelSite modelSite_measurable))]
  exact model_normalizable input

/-- The model has positive finite mass at every input, so the posterior is
interpretable at every input. -/
noncomputable def posteriorMeaning : Interpretation environment .real posterior :=
  (modelMeaning.subst environment modelSite modelSite_measurable).normalize
    (model_subst_normalizable (modelMeaning.subst environment modelSite modelSite_measurable))

/-- The posterior program denotes the conjugate posterior. -/
@[trust_claim] theorem posterior_law (parameters : Conjugate.Parameters) :
    ⟦posteriorMeaning⟧ (encode parameters) = Conjugate.posteriorKernel parameters :=
  (Meaning.normalize_apply (modelMeaning.subst environment modelSite modelSite_measurable).meaning
      (model_subst_normalizable (modelMeaning.subst environment modelSite modelSite_measurable))
      (encode parameters)).trans
    ((posterior_conjugacy parameters).trans (posteriorGaussian_law parameters))

/-- Conjugacy as a rewrite: at every input the posterior is one draw from
`gaussian` at the posterior parameters. -/
@[church, trust_claim]
theorem posterior_conjugate (input : Env base Context) :
    ⟦posteriorMeaning⟧ input = ⟦posteriorGaussianMeaning⟧ input :=
  (posterior_law (parametersOf input)).trans (posteriorGaussian_law (parametersOf input)).symm

/-! ### The one-parameter view -/

/-- The ambient tuple `((observation, priorMean), (priorVariance,
likelihoodVariance))`, all real. The requests are stated over it. -/
abbrev Tuple : Ty := ty% (ℝ × ℝ) × ℝ × ℝ

/-- The ambient tuple is Euclidean, which a directional request asks of its
parameter. -/
def euclidean : Ag.Continuous.Euclidean Tuple := .product (.product .real .real) (.product .real .real)

/-- Both variances are positive. A valid tuple is a conjugate parameter. -/
def ValidTuple (tuple : Tuple.denote base) : Prop := lt zero tuple.2.1 ∧ lt zero tuple.2.2

/-- The programs' parameter: the same tuple with positive variances. -/
abbrev TypedTuple : Ty := ty% (ℝ × ℝ) × ℝ>0 × ℝ>0

theorem typedEnvironment : FirstOrderContext [TypedTuple] :=
  ⟨.product (.product .real .real) (.product .positive .positive), True.intro⟩

/-- A conjugate parameter as the typed tuple. -/
def typedOf (parameters : Conjugate.Parameters) : TypedTuple.denote base :=
  (parameters.val.1, (⟨parameters.val.2.1, parameters.property.1⟩,
    ⟨parameters.val.2.2, parameters.property.2⟩))

/-- Every typed tuple is a conjugate parameter. -/
def ofTyped (tuple : TypedTuple.denote base) : Conjugate.Parameters :=
  ⟨(tuple.1, (tuple.2.1.val, tuple.2.2.val)), ⟨tuple.2.1.property, tuple.2.2.property⟩⟩

/-- The four arguments `family` and `posteriorDraw` pass: the tuple's four
coordinates. -/
def tupleSite : Substitution Context [TypedTuple] :=
  Substitution.comp (Substitution.lift (Substitution.comp (Substitution.lift
    (Substitution.comp (Substitution.lift (Substitution.comp
      (Substitution.lift Surface.closedSubstitution)
      (Substitution.single (.fst (.fst (.var .head)) : [TypedTuple] ⊢ ℝ))))
      (Substitution.single (.snd (.fst (.var .head)) : [TypedTuple] ⊢ ℝ))))
    (Substitution.single (.fst (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0))))
  (Substitution.single (.snd (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0))

/-- The typed tuple's call substitution is its four coordinate replacements. -/
@[spelling, trust_claim] theorem tupleSite_call {ty : Ty} :
    tupleSite (ty := ty) =
      Substitution.comp (Substitution.lift (Substitution.comp (Substitution.lift
        (Substitution.comp (Substitution.lift (Substitution.comp
          (Substitution.lift Surface.closedSubstitution)
          (Substitution.single (.fst (.fst (.var .head)) : [TypedTuple] ⊢ ℝ))))
          (Substitution.single (.snd (.fst (.var .head)) : [TypedTuple] ⊢ ℝ))))
        (Substitution.single (.fst (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0))))
      (Substitution.single (.snd (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0)) := rfl

@[trust_claim] theorem family_call : family = posterior.subst tupleSite := rfl

@[trust_claim] theorem posteriorDraw_call : posteriorDraw = posteriorGaussian.subst tupleSite := rfl

@[trust_claim] theorem tupleSite_measurable :
    MeasurableSubstitution environment typedEnvironment tupleSite where
  pure := fun bound => by
    cases bound with
    | head => rfl
    | tail bound => cases bound with
      | head => rfl
      | tail bound => cases bound with
        | head => rfl
        | tail bound => cases bound with
          | head => rfl
          | tail bound => exact nomatch bound
  measurable := fun bound => by
    cases bound with
    | head => repeat' churchEvidence
    | tail bound => cases bound with
      | head => repeat' churchEvidence
      | tail bound => cases bound with
        | head => repeat' churchEvidence
        | tail bound => cases bound with
          | head => repeat' churchEvidence
          | tail bound => exact nomatch bound

/-- The family's model, under both substitutions, has positive finite mass at
every typed tuple for every interpretation of it. `family` is
`posterior.subst tupleSite`, so its `normalize` reads this program, and
`derive` closes the family's normalization with this. -/
@[church, trust_claim]
theorem family_model_normalizable
    (interpretation : Interpretation typedEnvironment .real ((model.subst modelSite).subst tupleSite))
    (input : Env base [TypedTuple]) :
    Measure.IsNormalizable (⟦interpretation⟧ input) := by
  rw [congrArg (fun kernel => kernel input) (Interpretation.unique interpretation
    ((modelMeaning.subst environment modelSite modelSite_measurable).subst typedEnvironment
      tupleSite tupleSite_measurable)), Interpretation.subst_apply]
  exact model_subst_normalizable (modelMeaning.subst environment modelSite modelSite_measurable) _

noncomputable def familyMeaning : Interpretation typedEnvironment .real family :=
  posteriorMeaning.subst typedEnvironment tupleSite tupleSite_measurable

noncomputable def posteriorDrawMeaning : Interpretation typedEnvironment .real posteriorDraw :=
  posteriorGaussianMeaning.subst typedEnvironment tupleSite tupleSite_measurable

/-- The family denotes the conjugate posterior at every conjugate parameter. -/
@[trust_claim] theorem family_law (parameters : Conjugate.Parameters) :
    ⟦familyMeaning⟧ (typedOf parameters, ()) = Conjugate.posteriorKernel parameters :=
  posterior_law parameters

/-- The posterior sampler denotes the conjugate posterior at every conjugate
parameter. -/
@[trust_claim] theorem posteriorDraw_law (parameters : Conjugate.Parameters) :
    ⟦posteriorDrawMeaning⟧ (typedOf parameters, ()) = Conjugate.posteriorKernel parameters :=
  posteriorGaussian_law parameters

/-- Conjugacy over the tuple: at every typed tuple the family is the posterior
sampler. -/
@[church, trust_claim]
theorem family_conjugate (input : Env base [TypedTuple]) :
    ⟦familyMeaning⟧ input = ⟦posteriorDrawMeaning⟧ input :=
  (family_law (ofTyped input.1)).trans (posteriorDraw_law (ofTyped input.1)).symm

end RePPL.Examples.Gaussian
