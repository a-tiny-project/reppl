module
public import RePPL.Inference.Density.Distributions.Normal
meta import RePPL.Inference.Density.Distributions.Normal
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ConjugateGaussian.Model
public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Normal.Density
public import RePPL.Inference.ADEV.Requests.Directional
public import RePPL.Distributions.Normal.Conjugate
public import RePPL.Distributions.Normal.VarianceLikelihood
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Safe.Call
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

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
(`Examples.Studies.ConjugateGaussian.Requests`). `posterior_conjugate` and
`family_conjugate` register the conjugacy as rewrites at every input.

The continuous ADEV estimator for this model lives beside it, in
`Examples.Studies.ConjugateGaussian.ADEV`, which the fold owns.
-/

set_option autoImplicit false

namespace Examples.Studies.ConjugateGaussian.Conjugacy

open Examples.Studies.ConjugateGaussian.Model
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
open Meaning.Safe.Call (callSite)

/-! ### The programs -/

/-! ### Parameters -/

/-- The programs' context, head first: likelihood variance, prior variance,
prior mean, observation. Both variances are positive. -/
abbrev Context : Ctx := [.real .positive, .real .positive, .real .all, .real .all]

theorem environment : FirstOrderContext Context :=
  FirstOrderContext.cons (.real .positive)
    (FirstOrderContext.cons (.real .positive)
      (FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) True.intro)))

/-- A conjugate parameter tuple, read into the programs' context. -/
def encode (parameters : Conjugate.Parameters) : Env base Context :=
  (⟨Conjugate.likelihoodVariance parameters, parameters.property.2⟩,
    ⟨Conjugate.priorVariance parameters, parameters.property.1⟩,
    ⟨Conjugate.priorMean parameters, base.in_all _⟩,
    ⟨Conjugate.observation parameters, base.in_all _⟩, ())

/-- Every input is a conjugate parameter tuple. -/
def parametersOf (input : Env base Context) : Conjugate.Parameters :=
  ⟨((input.2.2.2.1.val, input.2.2.1.val), (input.2.1.val, input.1.val)),
    ⟨input.2.1.property, input.1.property⟩⟩

@[trust_claim] theorem encode_parametersOf (input : Env base Context) :
    encode (parametersOf input) = input :=
  rfl

/-! ### Calls of `gaussian` -/

/-- The prior's argument, `(priorMean, priorVariance)`. -/
def priorArgument : Context ⊢ Polar.Proposal.parameterType :=
  ch% observation, priorMean, priorVariance, likelihoodVariance ⊢ (priorMean, priorVariance)

@[trust_claim] theorem prior_site : prior = gaussian.subst (callSite priorArgument) := rfl

/-- Every reading of the prior draw denotes the conjugate prior. -/
@[trust_claim] theorem prior_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) prior)
    (parameters : Conjugate.Parameters) :
    reading.kernel (encode parameters) =
      (Conjugate.priorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  revert reading
  rw [prior_site]
  intro reading
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_call
      (carrier := Polar.Proposal.parameterOrder) reading ⟨Polar.Family.Kernel.gaussian_safe⟩ rfl
      (encode parameters)
      (value := RePPL.Distributions.Normal.encode (Conjugate.priorParameters parameters))
      (by simp only [priorArgument, phrase_eval, Var.get] <;> rfl)]
  exact Polar.Family.Kernel.gaussian_kernel _ _

/-- The posterior's argument, the posterior mean and the positive posterior
variance. -/
def posteriorArgument : Context ⊢ Polar.Proposal.parameterType :=
  ch% observation, priorMean, priorVariance, likelihoodVariance ⊢
    ((toReal priorVariance * observation + toReal likelihoodVariance * priorMean) /
      (priorVariance + likelihoodVariance),
    priorVariance * likelihoodVariance / (priorVariance + likelihoodVariance))

@[trust_claim] theorem posterior_site :
    posteriorGaussian = gaussian.subst (callSite posteriorArgument) :=
  rfl

/-- Every reading of the posterior program denotes the Normal law at the
posterior parameters. Its arguments evaluate to `Gaussian.posteriorMean` and
`Gaussian.posteriorVariance` by definition. -/
@[trust_claim] theorem posteriorGaussian_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      posteriorGaussian)
    (parameters : Conjugate.Parameters) :
    reading.kernel (encode parameters) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  revert reading
  rw [posterior_site]
  intro reading
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_call
      (carrier := Polar.Proposal.parameterOrder) reading ⟨Polar.Family.Kernel.gaussian_safe⟩ rfl
      (encode parameters)
      (value := RePPL.Distributions.Normal.encode (Conjugate.posteriorParameters parameters))
      (by simp only [posteriorArgument, phrase_eval, Var.get] <;> rfl)]
  exact Polar.Family.Kernel.gaussian_kernel _ _

/-! ### The score -/

/-- The model's context once the latent is bound. -/
abbrev latentEnvironment : FirstOrderContext (.real .all :: Context) :=
  FirstOrderContext.cons (.real .all) environment

/-- The exponent `-((observation - latent)² ⊘ (2 * likelihoodVariance))`. -/
def exponent : (Context, ℝ) ⊢ ℝ :=
  ch% observation, priorMean, priorVariance, likelihoodVariance, latent ⊢
    -((observation - latent) * (observation - latent) / ((2 : ℝ>0) * likelihoodVariance))

/-- `2vπ`, positive. -/
def spread : (Context, ℝ) ⊢ ℝ>0 :=
  ch% observation, priorMean, priorVariance, likelihoodVariance, latent ⊢
    ((2 : ℝ>0) * likelihoodVariance) * π

/-- The scored weight, the exponential over the root, read as a weight with no
clamp. -/
def weight : (Context, ℝ) ⊢ ℝ≥0 := ch% toNNReal ((exp exponent : ℝ>0) / sqrt spread)

/-- The model is safe everywhere: the prior call through its pure argument,
then the pure weight and the returned latent. The model is the prior draw
followed by the score; the two trees agree by definition, which this type
checks. -/
theorem model_safe : Meaning.Safe model Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.call gaussian rfl Polar.Family.Kernel.gaussian_safe)
    (Meaning.Safe.bind (Meaning.Safe.score (Meaning.Safe.of_pure (phrase := weight) rfl _))
      (Meaning.Safe.ret
        (Meaning.Safe.var (context := .unit :: .real .all :: Context) (.tail .head))))

/-! ### The weight is the likelihood -/

/-- The scored weight at a latent is the likelihood density:
`Gaussian.normalizer` is the root of `2πv` with the same π, and the weight's
root reads `2vπ`. -/
@[trust_claim] theorem weight_value (parameters : Conjugate.Parameters) (latent : Carrier) :
    weight.eval base rfl (Carrier.Stock.Real.realLift latent, encode parameters) =
      Conjugate.likelihoodDensity parameters latent := by
  apply NNReal.ext
  rw [Conjugate.likelihoodDensity, Gaussian.density_toReal]
  simp only [weight, exponent, spread, phrase_eval, Var.get]
  show div _
      (sqrt (NNReal.ofReal
        (mul (mul (selection.ofRat 2) (Conjugate.likelihoodVariance parameters)) pi))).val =
    div _
      (sqrt (NNReal.ofReal
        (mul (mul (selection.ofRat 2) pi) (Conjugate.likelihoodVariance parameters)))).toReal
  rw [mul_assoc, mul_comm (Conjugate.likelihoodVariance parameters) pi, ← mul_assoc]
  rfl

/-! ### The model's law -/

/-- At a latent, every reading of the score is the likelihood-weighted point
mass. -/
@[trust_claim] theorem score_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation latentEnvironment (.real .all)
      (Code.bind (.score weight) (.ret (.var (.tail .head)))))
    (parameters : Conjugate.Parameters) (latent : Carrier) :
    reading.kernel (Carrier.Stock.Real.realLift latent, encode parameters) =
      (Conjugate.weightedDirac parameters latent).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit reading
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := .real .all) rfl),
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply _ rfl, Measure.smul_bind,
    Measure.dirac_bind, Kernel.precomp_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rfl, weight_value]
  show _ = (Measure.smul _ (Measure.dirac borel latent)).map Carrier.Stock.Real.realLift
      Carrier.Stock.Real.realLift_measurable
  rw [Measure.map_smul, Measure.map_dirac]
  simp only [phrase_eval, Var.get] <;> rfl

/-- Every reading of the model denotes the unnormalized posterior. -/
@[trust_claim] theorem model_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) model)
    (parameters : Conjugate.Parameters) :
    reading.kernel (encode parameters) =
      (Conjugate.unnormalizedPosterior parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (source := prior)
      (body := Code.bind (.score weight) (.ret (.var (.tail .head)))) (.real .all) reading
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := FirstOrder.unit)
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.score (weight := weight) rfl)
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := .real .all) rfl))
      (encode parameters)).trans
    ?_
  rw [prior_law, ← Conjugate.bind_weightedDirac, Measure.bind_map, Measure.map_bind]
  refine congrArg (Measure.bind (Conjugate.priorKernel parameters)) (Kernel.ext fun latent => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.map_apply]
  exact score_law _ parameters latent

/-- The model's mass is the evidence. -/
@[trust_claim] theorem model_mass
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) model)
    (parameters : Conjugate.Parameters) :
    reading.kernel (encode parameters) Set.univ = ENNReal.finite (Conjugate.evidence parameters) :=
  (congrArg (fun measure : Measure (FirstOrder.real .all).space => measure Set.univ)
      (model_law reading parameters)).trans
    ((Measure.map_apply _ _ _ (FirstOrder.real .all).space.univ).trans
      (Conjugate.unnormalizedPosterior_mass parameters))

/-- The model has positive finite mass at every input, since both variances
are positive by their type. -/
@[trust_claim] theorem model_normalizable
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) model)
    (input : Env base Context) : Measure.IsNormalizable (reading.kernel input) := by
  rw [← encode_parametersOf input, model_law]
  exact (Conjugate.normalizable (parametersOf input)).map Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable

/-- Conjugacy: normalizing the model's measure gives the Normal law at the
posterior parameters, which is what `posteriorGaussian` denotes. -/
@[trust_claim] theorem posterior_conjugacy
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) model)
    (parameters : Conjugate.Parameters) :
    Measure.normalize (reading.kernel (encode parameters))
        (model_normalizable reading (encode parameters)) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  apply Measure.normalize_eq_of_smul_eq
  rw [model_mass, model_law, Conjugate.unnormalizedPosterior_apply, Measure.map_smul]

/-! ### The posterior program -/

/-- The call `model observation priorMean priorVariance likelihoodVariance` in
`posterior` passes each parameter to itself. -/
def modelSite : Substitution Context Context :=
  (Assignment.cons
    (ch% observation, priorMean, priorVariance, likelihoodVariance ⊢ likelihoodVariance : Context ⊢ ℝ>0)
    (Assignment.cons
      (ch% observation, priorMean, priorVariance, likelihoodVariance ⊢ priorVariance : Context ⊢ ℝ>0)
      (Assignment.cons
        (ch% observation, priorMean, priorVariance, likelihoodVariance ⊢ priorMean : Context ⊢ ℝ)
        (Assignment.cons
          (ch% observation, priorMean, priorVariance, likelihoodVariance ⊢ observation : Context ⊢ ℝ)
          Assignment.nil)))).substitution

@[trust_claim] theorem posterior_call :
    posterior =
      (.promote (Code.normalizeOk (model.subst modelSite)) : Code Context .prob (.real .all)) :=
  rfl

@[trust_claim] theorem modelSite_measurable :
    MeasurableSubstitution environment environment modelSite where
  pure := fun bound => by
    cases bound with
    | head => rfl
    | tail bound =>
        cases bound with
        | head => rfl
        | tail bound =>
            cases bound with
            | head => rfl
            | tail bound =>
                cases bound with
                | head => rfl
                | tail bound => exact nomatch bound
  measurable := fun bound => by
    cases bound with
    | head => exact ValueMeasurable.var environment _
    | tail bound =>
        cases bound with
        | head => exact ValueMeasurable.var environment _
        | tail bound =>
            cases bound with
            | head => exact ValueMeasurable.var environment _
            | tail bound =>
                cases bound with
                | head => exact ValueMeasurable.var environment _
                | tail bound => exact nomatch bound

/-- The call passes each parameter to itself: evaluated, it is the identity. -/
theorem modelSite_eval (input : Env base Context) :
    Substitution.eval base modelSite modelSite_measurable.pure input = input := by
  simp only [Substitution.eval, Env.tabulate]
  change (Phrase.eval base (.var .head : Context ⊢ ℝ>0) _ input,
    Phrase.eval base (.var (.tail .head) : Context ⊢ ℝ>0) _ input,
    Phrase.eval base (.var (.tail (.tail .head)) : Context ⊢ ℝ) _ input,
    Phrase.eval base (.var (.tail (.tail (.tail .head))) : Context ⊢ ℝ) _ input, ()) = _
  simp only [phrase_eval, Var.get] <;> rfl

theorem modelSite_images {ty : Ty} (boundVar : Var Context ty) :
    Meaning.Safe (modelSite boundVar) Set.univ :=
  Meaning.Safe.of_pure (modelSite_measurable.pure boundVar) _

/-- The posterior's model, under the call's substitution, has positive finite
mass at every input for every reading of it. -/
@[trust_claim] theorem model_subst_normalizable
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (model.subst modelSite))
    (input : Env base Context) : Measure.IsNormalizable (reading.kernel input) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply reading ⟨model_safe⟩
      modelSite_measurable.pure modelSite_images]
  exact model_normalizable _ _

/-- The model has positive finite mass at every input, so the posterior is
safe, stated at the call's own substitution `modelSite`. `derive` does not read
it: it opens the posterior to its model and cites the library's facts. -/
theorem posterior_safe : Meaning.Safe posterior Set.univ :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.promoteNormalizeOk (e := environment)
    (o := .real .all)
    (⟨Meaning.Safe.subst model modelSite modelSite_images model_safe⟩ :
      Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
        (model.subst modelSite))
    (model_subst_normalizable _)).safe

/-- Every reading of the posterior program denotes the conjugate posterior. -/
@[trust_claim] theorem posterior_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) posterior)
    (parameters : Conjugate.Parameters) :
    reading.kernel (encode parameters) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  revert reading
  rw [posterior_call]
  intro reading
  let body : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (model.subst modelSite) := ⟨Meaning.Safe.subst model modelSite modelSite_images model_safe⟩
  let source : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) model :=
    ⟨model_safe⟩
  have same := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply body source
    modelSite_measurable.pure modelSite_images (encode parameters)
  rw [modelSite_eval] at same
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promoteNormalizeOk_apply
      (source := model.subst modelSite) reading body (encode parameters)
      (model_subst_normalizable body _)).trans
    ?_
  exact (Measure.normalize_congr same _ (model_normalizable source _)).trans
    (posterior_conjugacy source parameters)

/-- Conjugacy as a rewrite: at every input every reading of the posterior is
one draw from `gaussian` at the posterior parameters. -/
@[church, trust_claim]
theorem posterior_conjugate
    (left : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all) posterior)
    (right : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      posteriorGaussian)
    (input : Env base Context) : left.kernel input = right.kernel input :=
  (posterior_law left (parametersOf input)).trans
    (posteriorGaussian_law right (parametersOf input)).symm

/-! ### The one-parameter view -/

/-- The ambient tuple `((observation, priorMean), (priorVariance,
likelihoodVariance))`, all real. The requests are stated over it. -/
abbrev Tuple : Ty := ty% (ℝ × ℝ) × ℝ × ℝ

/-- The ambient tuple is Euclidean, which a directional request asks of its
parameter. -/
def euclidean : RePPL.Inference.ADEV.Requests.Directional.Euclidean Tuple :=
  .product (.product .real .real) (.product .real .real)

/-- Both variances are positive. A valid tuple is a conjugate parameter. -/
def ValidTuple (tuple : Tuple.denote base) : Prop := lt zero tuple.2.1.val ∧ lt zero tuple.2.2.val

/-- The programs' parameter: the same tuple with positive variances. -/
abbrev TypedTuple : Ty := ty% (ℝ × ℝ) × ℝ>0 × ℝ>0

theorem typedEnvironment : FirstOrderContext [TypedTuple] :=
  ⟨.product (.product (.real .all) (.real .all)) (.product (.real .positive) (.real .positive)),
    True.intro⟩

/-- A conjugate parameter as the typed tuple. -/
def typedOf (parameters : Conjugate.Parameters) : TypedTuple.denote base :=
  ((⟨parameters.val.1.1, base.in_all _⟩, ⟨parameters.val.1.2, base.in_all _⟩),
    (⟨parameters.val.2.1, parameters.property.1⟩, ⟨parameters.val.2.2, parameters.property.2⟩))

/-- Every typed tuple is a conjugate parameter. -/
def ofTyped (tuple : TypedTuple.denote base) : Conjugate.Parameters :=
  ⟨((tuple.1.1.val, tuple.1.2.val), (tuple.2.1.val, tuple.2.2.val)),
    ⟨tuple.2.1.property, tuple.2.2.property⟩⟩

/-- The four arguments `family` and `posteriorDraw` pass: the tuple's four
coordinates. -/
def tupleSite : Substitution Context [TypedTuple] :=
  (Assignment.cons (ch% tuple ⊢ tuple.2.2 : [TypedTuple] ⊢ ℝ>0)
    (Assignment.cons (ch% tuple ⊢ tuple.2.1 : [TypedTuple] ⊢ ℝ>0)
      (Assignment.cons (ch% tuple ⊢ tuple.1.2 : [TypedTuple] ⊢ ℝ)
        (Assignment.cons (ch% tuple ⊢ tuple.1.1 : [TypedTuple] ⊢ ℝ)
          Assignment.nil)))).substitution

/-- The typed tuple's call substitution is its four coordinate replacements. -/
@[spelling, trust_claim] theorem tupleSite_call {ty : Ty} :
    tupleSite (ty := ty) =
      (Assignment.cons (.snd (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0)
        (Assignment.cons (.fst (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0)
          (Assignment.cons (.snd (.fst (.var .head)) : [TypedTuple] ⊢ ℝ)
            (Assignment.cons (.fst (.fst (.var .head)) : [TypedTuple] ⊢ ℝ)
              Assignment.nil)))).substitution :=
  rfl

@[trust_claim] theorem family_call : family = posterior.subst tupleSite := rfl

@[trust_claim] theorem posteriorDraw_call : posteriorDraw = posteriorGaussian.subst tupleSite := rfl

/-- Each of the typed tuple's coordinate replacements is a pure value. -/
@[trust_claim] theorem tupleSite_pure {ty : Ty} (bound : Var Context ty) :
    Pure (tupleSite bound) := by
  cases bound with
  | head => rfl
  | tail bound =>
      cases bound with
      | head => rfl
      | tail bound =>
          cases bound with
          | head => rfl
          | tail bound =>
              cases bound with
              | head => rfl
              | tail bound => exact nomatch bound

theorem tupleSite_images {ty : Ty} (boundVar : Var Context ty) :
    Meaning.Safe (tupleSite boundVar) Set.univ :=
  Meaning.Safe.of_pure (tupleSite_pure boundVar) _

/-- Every reading of the family denotes the conjugate posterior at every
conjugate parameter. -/
@[trust_claim] theorem family_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation typedEnvironment (.real .all)
      family)
    (parameters : Conjugate.Parameters) :
    reading.kernel (typedOf parameters, ()) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  revert reading
  rw [family_call]
  intro reading
  have point : Substitution.eval base tupleSite tupleSite_pure (typedOf parameters, ()) =
      encode parameters := by
    simp only [Substitution.eval, Env.tabulate]
    change (Phrase.eval base (.snd (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0) _ (typedOf parameters, ()),
      Phrase.eval base (.fst (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0) _ (typedOf parameters, ()),
      Phrase.eval base (.snd (.fst (.var .head)) : [TypedTuple] ⊢ ℝ) _ (typedOf parameters, ()),
      Phrase.eval base (.fst (.fst (.var .head)) : [TypedTuple] ⊢ ℝ) _ (typedOf parameters, ()),
      ()) = _
    simp only [phrase_eval, Var.get] <;> rfl
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply reading ⟨posterior_safe⟩
      tupleSite_pure tupleSite_images,
    point]
  exact posterior_law _ parameters

/-- Every reading of the posterior sampler denotes the conjugate posterior at
every conjugate parameter. -/
@[trust_claim] theorem posteriorDraw_law
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation typedEnvironment (.real .all)
      posteriorDraw)
    (parameters : Conjugate.Parameters) :
    reading.kernel (typedOf parameters, ()) =
      (Conjugate.posteriorKernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  revert reading
  rw [posteriorDraw_call]
  intro reading
  have point : Substitution.eval base tupleSite tupleSite_pure (typedOf parameters, ()) =
      encode parameters := by
    simp only [Substitution.eval, Env.tabulate]
    change (Phrase.eval base (.snd (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0) _ (typedOf parameters, ()),
      Phrase.eval base (.fst (.snd (.var .head)) : [TypedTuple] ⊢ ℝ>0) _ (typedOf parameters, ()),
      Phrase.eval base (.snd (.fst (.var .head)) : [TypedTuple] ⊢ ℝ) _ (typedOf parameters, ()),
      Phrase.eval base (.fst (.fst (.var .head)) : [TypedTuple] ⊢ ℝ) _ (typedOf parameters, ()),
      ()) = _
    simp only [phrase_eval, Var.get] <;> rfl
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply reading
      ⟨Meaning.Safe.call gaussian rfl Polar.Family.Kernel.gaussian_safe⟩ tupleSite_pure
      tupleSite_images,
    point]
  exact posteriorGaussian_law _ parameters

/-- Conjugacy over the tuple: at every typed tuple every reading of the family
is the posterior sampler. -/
@[church, trust_claim]
theorem family_conjugate
    (left : Meaning.Safe.FirstOrder.FirstOrderInterpretation typedEnvironment (.real .all) family)
    (right : Meaning.Safe.FirstOrder.FirstOrderInterpretation typedEnvironment (.real .all)
      posteriorDraw)
    (input : Env base [TypedTuple]) : left.kernel input = right.kernel input :=
  (family_law left (ofTyped input.1)).trans (posteriorDraw_law right (ofTyped input.1)).symm

end Examples.Studies.ConjugateGaussian.Conjugacy
