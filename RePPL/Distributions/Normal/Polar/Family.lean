import RePPL.Distributions.Normal.Affine
import RePPL.Distributions.Normal.Polar.Standard
import RePPL.Ch.Semantics.Loop
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.HigherOrder.RecurKernel
import RePPL.Ag.Continuous.Registry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Family

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

-- Stays `def … := ch%`: `ch def`'s mdata changes the cbv proof of
-- `zero_budget` in Tests.NormalFamily.
/-- Runtime parameters are `(mean, variance)`, with a positive variance. The
successful payload is an independent Normal pair, and the finish reads its
first coordinate through the variance's root. The root of a positive real is a
value, so the finish is total. -/
def affinePoint : [parameterType, pointType] ⊢ Prob ℝ := ch% parameters, point ⊢ do
  return parameters.1 + toReal (sqrt parameters.2) * point.1

theorem affineEnvironment : FirstOrderContext [pointType, parameterType] :=
  ⟨pointOrder, parameterOrder, True.intro⟩

/-- `mean + toReal (sqrt variance) * point.1`, the parameters below the point. -/
ch def affineValue (parameters : parameterType) (point : pointType) ⊢ ℝ :=
  parameters.1 + toReal (sqrt parameters.2) * point.1

@[trust_claim] theorem affineValue_measurable : ValueMeasurable affineEnvironment .real affineValue rfl :=
  ValueMeasurable.realAdd
    (ValueMeasurable.fst (leftType := .real) (rightType := .positive)
      (ValueMeasurable.var affineEnvironment (.tail .head)))
    (ValueMeasurable.realMul
      (ValueMeasurable.positiveToReal (ValueMeasurable.positiveSqrt
        (ValueMeasurable.snd (leftType := .real) (rightType := .positive)
          (ValueMeasurable.var affineEnvironment (.tail .head)))))
      (ValueMeasurable.fst (leftType := .real) (rightType := .real)
        (ValueMeasurable.var affineEnvironment .head)))

@[trust_claim] noncomputable def affineMeaning : Interpretation affineEnvironment .real affinePoint :=
  Interpretation.ret affineValue affineValue_measurable

@[trust_claim] theorem affinePoint_law (parameters : Normal.Typed) (point : Carrier × Carrier) :
    affineMeaning.meaning.kernel (point, (parameters, ())) =
      Measure.dirac borel (Normal.affine (Normal.decode parameters).val point.1) :=
  congrArg (Measure.dirac borel) rfl

/-- Insert the tagged outcome between the successful point and the captured parameters. -/
def affineParameters :
    Renaming [pointType, parameterType] [pointType, .sum .unit pointType, parameterType]
  | _, .head => .head
  | _, .tail .head => .tail (.tail .head)

theorem outcomeEnvironment : FirstOrderContext [.sum .unit pointType, parameterType] :=
  ⟨.sum .unit pointOrder, parameterOrder, True.intro⟩

theorem successEnvironment : FirstOrderContext [pointType, .sum .unit pointType, parameterType] :=
  ⟨pointOrder, .sum .unit pointOrder, parameterOrder, True.intro⟩

/-- Exhaustion skips the analytic branch; success reads the original runtime parameters. -/
def finish : [parameterType, Option pointType] ⊢ Prob (Option ℝ) :=
  .sumCases (.var .head) (.ret (.inl .unit))
    (.bind (affinePoint.rename affineParameters) (.ret (.inr (.var .head))))

@[trust_claim] noncomputable def finishMeaning : Interpretation outcomeEnvironment (.sum .unit .real) finish :=
  Interpretation.sumCases .unit pointOrder (.var .head) (ValueMeasurable.var outcomeEnvironment .head)
    (Interpretation.ret _ (ValueMeasurable.inl .real
      (ValueMeasurable.unit (FirstOrderContext.cons .unit outcomeEnvironment))))
    ((affineMeaning.rename successEnvironment affineParameters).bind
      (Interpretation.ret _ (ValueMeasurable.inr .unit
        (ValueMeasurable.var (FirstOrderContext.cons .real successEnvironment) .head))))

theorem parameterEnvironment : FirstOrderContext [parameterType] := ⟨parameterOrder, True.intro⟩

def closedParameters : Renaming [] [parameterType] := fun boundVar => nomatch boundVar

/-- A Uniform-only Normal-family source with runtime mean/variance and explicit finite-budget exhaustion. -/
def sample (count : Nat) : [parameterType] ⊢ Prob (Option ℝ) :=
  .bind ((Polar.sample count).rename closedParameters) finish

@[trust_claim] noncomputable def sampleMeaning (count : Nat) :
    Interpretation parameterEnvironment (.sum .unit .real) (sample count) :=
  ((Polar.sampleMeaning count).rename parameterEnvironment closedParameters).bind finishMeaning

noncomputable def pointMap (parameters : Normal.Typed) (point : Carrier × Carrier) : Carrier :=
  Normal.affine (Normal.decode parameters).val point.1

@[trust_claim] theorem pointMap_measurable (parameters : Normal.Typed) :
    MeasurableMap (Space.product borel borel) borel (pointMap parameters) :=
  MeasurableMap.comp (Normal.affine_measurable (Normal.decode parameters).val)
    (Space.first_measurable borel borel)

noncomputable def outcomeMap (parameters : Normal.Typed) : Unit ⊕ (Carrier × Carrier) → Unit ⊕ Carrier :=
  Sum.map id (pointMap parameters)

@[trust_claim] theorem outcomeMap_measurable (parameters : Normal.Typed) : MeasurableMap
    (Space.sum (Space.discrete Unit) (Space.product borel borel)) (Space.sum (Space.discrete Unit) borel)
    (outcomeMap parameters) :=
  MeasurableMap.sum_map (MeasurableMap.identity _) (pointMap_measurable parameters)

@[trust_claim] theorem finish_law (parameters : Normal.Typed) (outcome : Unit ⊕ (Carrier × Carrier)) :
    finishMeaning.meaning.kernel (outcome, (parameters, ())) =
      Measure.dirac (Space.sum (Space.discrete Unit) borel) (outcomeMap parameters outcome) := by
  cases outcome with
  | inl value => cases value; rfl
  | inr point =>
    change ((affineMeaning.rename successEnvironment affineParameters).bind
      (Interpretation.ret _ (ValueMeasurable.inr .unit
        (ValueMeasurable.var (FirstOrderContext.cons .real successEnvironment) .head)))).meaning.kernel
          (point, (Sum.inr point, (parameters, ()))) = _
    rw [Interpretation.bind_ret_apply, Interpretation.rename_apply]
    change (affineMeaning.meaning.kernel (point, (parameters, ()))).map _ _ = _
    rw [affinePoint_law]
    exact Measure.map_dirac _ _ _

/-- The parameterized Church source maps exactly the original polar law without changing its random draws. -/
@[trust_claim] theorem sample_law (count : Nat) (parameters : Normal.Typed) :
    (sampleMeaning count).meaning.kernel (parameters, ()) =
      ((Polar.sampleMeaning count).meaning.kernel ()).map
        (outcomeMap parameters) (outcomeMap_measurable parameters) := by
  apply (Meaning.bind_apply
    ((Polar.sampleMeaning count).rename parameterEnvironment closedParameters).meaning
    finishMeaning.meaning (parameters, ())).trans
  change Measure.bind ((Polar.sampleMeaning count).meaning.kernel ()) _ = _
  apply Eq.trans _ (Measure.bind_deterministic _ (outcomeMap parameters) (outcomeMap_measurable parameters))
  apply congrArg (Measure.bind ((Polar.sampleMeaning count).meaning.kernel ()))
  apply Kernel.ext
  intro outcome
  exact finish_law parameters outcome

@[trust_claim] theorem sample_probability (count : Nat) (parameters : Normal.Typed) :
    Measure.IsProbability ((sampleMeaning count).meaning.kernel (parameters, ())) :=
  (sampleMeaning count).probability (parameters, ())

private theorem mapped_failure (parameters : Normal.Typed)
    (measure : Measure (Space.sum (Space.discrete Unit) (Space.product borel borel))) :
    (measure.map (outcomeMap parameters) (outcomeMap_measurable parameters)) (Sum.elim Set.univ (fun _ => False)) =
      measure (Sum.elim Set.univ (fun _ => False)) := by
  rw [Measure.map_apply _ _ _ (show
    (Space.sum (Space.discrete Unit) borel).Measurable (Sum.elim Set.univ (fun _ => False)) from
      ⟨(Space.discrete Unit).univ, borel.empty⟩)]
  apply congrArg measure
  funext outcome
  cases outcome <;> rfl

/-- Changing distribution parameters preserves the precise probability of exhaustion. -/
@[trust_claim] theorem sample_exhausted (count : Nat) (parameters : Normal.Typed) :
    (sampleMeaning count).meaning.kernel (parameters, ()) (Sum.elim Set.univ (fun _ => False)) =
      (Polar.sampleMeaning count).meaning.kernel () (Sum.elim Set.univ (fun _ => False)) :=
  (congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) borel) =>
    measure (Sum.elim Set.univ (fun _ => False))) (sample_law count parameters)).trans (mapped_failure parameters _)

private theorem mapped_success (parameters : Normal.Typed)
    (measure : Measure (Space.sum (Space.discrete Unit) (Space.product borel borel))) :
    (measure.map (outcomeMap parameters) (outcomeMap_measurable parameters)).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) borel) =
      (measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel))).map
        (pointMap parameters) (pointMap_measurable parameters) := by
  apply Measure.ext
  intro region measurable
  rw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit) borel).image_measurable region measurable),
    Measure.map_apply _ _ _ measurable,
    Measure.comap_apply _ _ (pointMap_measurable parameters measurable)]
  apply congrArg measure
  apply Set.ext
  intro outcome
  cases outcome <;> simp [Set.preimage, Set.image, outcomeMap]

/-- Accepted outputs are precisely the affine first marginal of accepted polar pairs. -/
@[trust_claim] theorem sample_accepted (count : Nat) (parameters : Normal.Typed) :
    Interpretation.retryAccepted .real (sampleMeaning count) (parameters, ()) =
      (Interpretation.retryAccepted pointOrder (Polar.sampleMeaning count) ()).map
        (pointMap parameters) (pointMap_measurable parameters) :=
  (congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) borel) =>
    measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) borel)) (sample_law count parameters)).trans
      (mapped_success parameters _)

/-- Every positive budget can be conditioned on success, for every runtime parameter tuple. -/
@[trust_claim] theorem sample_success_normalizable (count : Nat) (parameters : Normal.Typed) :
    Measure.IsNormalizable (Interpretation.retryAccepted .real (sampleMeaning (count + 1)) (parameters, ())) := by
  rw [sample_accepted]
  exact (Polar.sample_success_normalizable count).map (pointMap parameters) (pointMap_measurable parameters)

/-- The exact law of the family's deterministic standardization, on its positive-variance domain. -/
@[trust_claim] theorem standardPair_affine (parameters : Normal.Parameters) :
    standardPair.map (pointMap (Normal.encode parameters)) (pointMap_measurable (Normal.encode parameters)) = Normal.kernel parameters := by
  have combined := Measure.map_comp standardPair Prod.fst (Normal.affine parameters.val)
    (Space.first_measurable borel borel) (Normal.affine_measurable parameters.val)
  exact combined.symm.trans ((congrArg (fun measure : Measure borel =>
    measure.map (Normal.affine parameters.val) (Normal.affine_measurable parameters.val)) standardPair_first).trans
      (Normal.affine_law parameters))

/-- The actual Church source, conditioned on successful finite-budget execution, has the existing Normal kernel law. -/
@[trust_claim] theorem sample_normal (count : Nat) (parameters : Normal.Parameters) :
    Measure.normalize (Interpretation.retryAccepted .real (sampleMeaning (count + 1)) (Normal.encode parameters, ()))
      (sample_success_normalizable count (Normal.encode parameters)) = Normal.kernel parameters := by
  have defined := Polar.sample_success_normalizable count
  exact (Measure.normalize_congr (sample_accepted (count + 1) (Normal.encode parameters))
    (sample_success_normalizable count (Normal.encode parameters))
    (defined.map (pointMap (Normal.encode parameters)) (pointMap_measurable (Normal.encode parameters)))).trans
      ((Measure.normalize_map _ defined (pointMap (Normal.encode parameters)) (pointMap_measurable (Normal.encode parameters))).trans
        ((congrArg (fun measure : Measure (Space.product borel borel) =>
          measure.map (pointMap (Normal.encode parameters)) (pointMap_measurable (Normal.encode parameters))) (sample_standardPair count)).trans
            (standardPair_affine parameters)))

/-! ### The unbounded Gaussian sampler

`sample count` spends a budget and reports exhaustion. `gaussian` retries the
same single attempt under `Code.loop`, so its program size does not depend on
how many attempts it may take. Its law is the conditional law the budgeted
source already had, and the budgeted source stays as the internal contract.
-/

/-- One attempt of the runtime family: a single polar proposal carried through
the affine finish, still reporting rejection explicitly. -/
@[trust_claim] def attempt : [parameterType] ⊢ Prob (Option ℝ) := sample 1

@[trust_claim] noncomputable def attemptMeaning : Interpretation parameterEnvironment (.sum .unit .real) attempt :=
  sampleMeaning 1

@[trust_claim] theorem attempt_admitted : attempt.admitted = true := by
  have attempts := Code.retry_admitted Polar.attempt rfl rfl 1
  simp only [attempt, sample, Polar.sample, Polar.acceptedPoint, Phrase.admitted,
    Phrase.admitted_rename, attempts, Bool.true_and]
  rfl

/-- The accept decision reads only the Uniform draws. Accepted mass is the
polar proposal's at every runtime parameter tuple, because the affine finish is
total and mass preserving. -/
@[trust_claim] theorem attempt_acceptance_parameter_free (parameters : Normal.Typed) :
    Interpretation.retryAccepted .real attemptMeaning (parameters, ()) Set.univ =
      Interpretation.retryAccepted pointOrder (Polar.sampleMeaning 1) () Set.univ := by
  have mapped := congrArg (fun measure : Measure borel => measure Set.univ)
    (sample_accepted 1 parameters)
  rw [Measure.map_apply _ _ _ borel.univ] at mapped
  exact mapped

/-- Acceptance is positive at every runtime parameter tuple, which is the
guarded loop's side condition. -/
@[trust_claim] theorem attempt_accepts : Interpretation.LoopAccepts (.real : FirstOrder (ty% ℝ)) attemptMeaning := by
  intro input
  obtain ⟨parameters, rest⟩ := input
  cases rest
  rw [attempt_acceptance_parameter_free parameters]
  refine ⟨ENNReal.zero_le _, fun bound => ?_⟩
  exact (Polar.sample_success_normalizable 0).nonzero
    (ENNReal.le_antisymm bound (ENNReal.zero_le _))

/-- The Gaussian sampler as a named Church function over the runtime parameter
pair, a real mean and a positive variance. It draws only from Uniform and
retries until the proposal is accepted. -/
@[trust_claim] ch def gaussian (parameters : ℝ × ℝ>0) ⊢ Prob ℝ := loop attempt

@[trust_claim] noncomputable def gaussianMeaning : Interpretation parameterEnvironment (.real : FirstOrder (ty% ℝ))
    gaussian :=
  Interpretation.loop (.real : FirstOrder .real) attemptMeaning attempt_admitted
    attempt_accepts

/-- Its size does not grow with an attempt budget. -/
@[trust_claim] theorem gaussian_size : gaussian.size = attempt.size + 8 :=
  Code.loop_size attempt

/-- Law summary. The sampler denotes the Normal kernel at every parameter,
with no conditioning left to do and no exhaustion result. -/
@[trust_claim] theorem gaussian_law (parameters : Normal.Parameters) :
    gaussianMeaning.meaning.kernel (Normal.encode parameters, ()) = Normal.kernel parameters := by
  have normalized := Kernel.loop_retry_eq_normalize
    (Interpretation.retryWeight (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retryWeight_measurable (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retryAccepted (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retry_conservative (.real : FirstOrder .real) attemptMeaning)
    (Normal.encode parameters, ()) (attempt_accepts (Normal.encode parameters, ()))
  exact (Interpretation.loopKernel_eq (.real : FirstOrder .real) attemptMeaning attempt_admitted
    attempt_accepts (Normal.encode parameters, ()) (attempt_accepts (Normal.encode parameters, ()))).trans
    (normalized.trans (sample_normal 0 parameters))

/-- The law at a typed argument is the Normal kernel at the parameter it
reads as. -/
@[trust_claim] theorem gaussian_law_at (argument : Normal.Typed) :
    gaussianMeaning.meaning.kernel (argument, ()) = Normal.kernel (Normal.decode argument) :=
  gaussian_law (Normal.decode argument)

/-- The sampler's law is a probability law at every parameter. -/
@[trust_claim] theorem gaussian_probability (parameters : Normal.Parameters) :
    Measure.IsProbability (gaussianMeaning.meaning.kernel (Normal.encode parameters, ())) :=
  gaussianMeaning.probability (Normal.encode parameters, ())

/-- The density supremum bound the registry consumes: the Normal density never
exceeds the reciprocal of `sqrt(2*pi*variance)`, uniformly in mean and value. -/
@[trust_claim] theorem gaussian_density_bound (parameters : Normal.Parameters) (value : Carrier) :
    NNReal.le (Normal.density parameters value)
      (NNReal.ofReal (inverse
        (Problib.Analysis.Gaussian.normalizer parameters.val.2).toReal)) :=
  Problib.Analysis.Gaussian.density_bound parameters.val.2 parameters.property
    parameters.val.1 value

end RePPL.Distributions.Normal.Polar.Family

/-! ### Readiness, registered with the sampler

The facts that close a call's retry loop are registered here, beside the
sampler, so every module that can name `gaussian` reaches them whatever else it
imports: the attempt's positive acceptance (`attempt_accepts`, and
`attempt_lawAccepts` on the law side), its admission (`attempt_admitted`), the
proved interpretations of the attempt and the sampler, and the sampler's
law-side domain (`gaussian_lawInterpretable`). `derive` reads each at a call
through the call's substitution, so no call reflects the polar attempt again.
-/

namespace RePPL.Distributions.Normal

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Polar Polar.Family

attribute [church] Family.attempt_accepts Family.attempt_admitted Family.attemptMeaning
  Family.gaussianMeaning

/-- The polar attempt accepts with positive mass on the law side too, at every
law interpretation of it: its kernel is the kernel interpretation's
(`kernel_ofInterpretation`), whose acceptance `attempt_accepts` proves. -/
@[church, trust_claim] theorem attempt_lawAccepts
    (a : HigherOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit .real)
      Family.attempt) :
    HigherOrder.FirstOrderInterpretation.LoopAccepts (o := .real) a := by
  intro ρ
  show Problib.Real.ENNReal.lt _ (Kernel.accepted
    (HigherOrder.FirstOrderInterpretation.ofInterpretation
      Family.attemptMeaning).kernel ρ Set.univ)
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
  exact attempt_accepts ρ

/-- The polar attempt's domain, read off its text: every condition it asks
holds by computation. -/
@[trust_claim] theorem attempt_lawInterpretable : HigherOrder.Interpretable Family.attempt := by
  repeat' first | exact True.intro | refine And.intro ?_ ?_

/-- `gaussian`'s domain on the law side: its attempt's, and its loop's
acceptance (`attempt_lawAccepts`). Registered, it answers the domain at every
call through the call's own substitution, so no call reflects the polar body
again. -/
@[church, trust_claim] theorem gaussian_lawInterpretable :
    HigherOrder.Interpretable Family.gaussian :=
  HigherOrder.Interpretable.loop (o := .real) ⟨attempt_lawInterpretable⟩ (attempt_lawAccepts _)

end RePPL.Distributions.Normal
