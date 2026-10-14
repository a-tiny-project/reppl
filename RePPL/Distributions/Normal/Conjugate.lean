import Problib.Analysis.Gaussian.Conjugate
import RePPL.Distributions.Normal.Moments
import Trust.Claim

set_option autoImplicit false

/-! The scalar conjugate Gaussian model, stated on kernels over its runtime
parameter space.

All four model parameters arrive at run time: the observation, the prior mean,
the prior variance and the likelihood variance. The two variances are carried
in a subtype that keeps them strictly positive, so one compiled function serves
every configuration. The unnormalized posterior kernel is the prior scored by
the likelihood density, and it equals the evidence times a Normal kernel at the
posterior parameters. Nothing here is an executable procedure or a numerical
claim.
-/

namespace RePPL.Distributions.Normal.Conjugate

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis

/-- Runtime parameters: `((observation, prior mean), (prior variance,
likelihood variance))`, with both variances strictly positive. -/
abbrev Parameters :=
  { tuple : (Carrier × Carrier) × (Carrier × Carrier) //
    lt zero tuple.2.1 ∧ lt zero tuple.2.2 }

@[reducible] def observation (parameters : Parameters) : Carrier := parameters.val.1.1

@[reducible] def priorMean (parameters : Parameters) : Carrier := parameters.val.1.2

@[reducible] def priorVariance (parameters : Parameters) : Carrier := parameters.val.2.1

@[reducible] def likelihoodVariance (parameters : Parameters) : Carrier := parameters.val.2.2

/-- The parameter domain inherits the product Borel structure of its tuple. -/
def parameterSpace : Space Parameters :=
  Space.comap (fun parameters : Parameters => parameters.val)
    (Space.product (Space.product borel borel) (Space.product borel borel))

/-- Measurability into a pullback space is measurability of the composite. -/
private theorem comap_lift {source target carrier : Type}
    {domain : Space source} {codomain : Space carrier} {embed : target → carrier}
    {map : source → target}
    (composed : MeasurableMap domain codomain (fun input => embed (map input))) :
    MeasurableMap domain (Space.comap embed codomain) map := by
  intro region measurable
  rcases (Space.comap_measurable_iff embed codomain region).mp measurable with
    ⟨targetRegion, targetMeasurable, rewritten⟩
  rw [rewritten]
  exact composed targetMeasurable

private theorem tuple_measurable :
    MeasurableMap parameterSpace
      (Space.product (Space.product borel borel) (Space.product borel borel))
      (fun parameters : Parameters => parameters.val) :=
  Space.comap_map _ _

private theorem observation_measurable : MeasurableMap parameterSpace borel observation :=
  MeasurableMap.comp (Space.first_measurable borel borel)
    (MeasurableMap.comp (Space.first_measurable _ _) tuple_measurable)

private theorem priorMean_measurable : MeasurableMap parameterSpace borel priorMean :=
  MeasurableMap.comp (Space.second_measurable borel borel)
    (MeasurableMap.comp (Space.first_measurable _ _) tuple_measurable)

private theorem priorVariance_measurable : MeasurableMap parameterSpace borel priorVariance :=
  MeasurableMap.comp (Space.first_measurable borel borel)
    (MeasurableMap.comp (Space.second_measurable _ _) tuple_measurable)

private theorem likelihoodVariance_measurable :
    MeasurableMap parameterSpace borel likelihoodVariance :=
  MeasurableMap.comp (Space.second_measurable borel borel)
    (MeasurableMap.comp (Space.second_measurable _ _) tuple_measurable)

/-! ### The three Normal parameter tuples a conjugate update names -/

/-- The prior's own Normal parameters. -/
noncomputable def priorParameters (parameters : Parameters) : Normal.Parameters :=
  ⟨(priorMean parameters, priorVariance parameters), parameters.property.1⟩

/-- The evidence's Normal parameters: the prior mean at the summed variance. -/
noncomputable def evidenceParameters (parameters : Parameters) : Normal.Parameters :=
  ⟨(priorMean parameters, add (priorVariance parameters) (likelihoodVariance parameters)),
    add_positive parameters.property.1 parameters.property.2⟩

/-- The posterior's Normal parameters, both computed from the runtime tuple. -/
noncomputable def posteriorParameters (parameters : Parameters) : Normal.Parameters :=
  ⟨(Gaussian.posteriorMean (observation parameters) (priorMean parameters) (priorVariance parameters)
      (likelihoodVariance parameters),
    Gaussian.posteriorVariance (priorVariance parameters) (likelihoodVariance parameters)),
    Gaussian.posteriorVariance_positive parameters.property.1 parameters.property.2⟩

/-- The posterior mean as a function of the runtime parameters. -/
@[reducible] noncomputable def posteriorMeanValue (parameters : Parameters) : Carrier :=
  (posteriorParameters parameters).val.1

/-- The posterior variance as a function of the runtime parameters. -/
@[reducible] noncomputable def posteriorVarianceValue (parameters : Parameters) : Carrier :=
  (posteriorParameters parameters).val.2

@[trust_claim] theorem posteriorMeanValue_eq (parameters : Parameters) :
    posteriorMeanValue parameters =
      div (add (mul (priorVariance parameters) (observation parameters))
          (mul (likelihoodVariance parameters) (priorMean parameters)))
        (add (priorVariance parameters) (likelihoodVariance parameters)) := rfl

@[trust_claim] theorem posteriorVarianceValue_eq (parameters : Parameters) :
    posteriorVarianceValue parameters =
      div (mul (priorVariance parameters) (likelihoodVariance parameters))
        (add (priorVariance parameters) (likelihoodVariance parameters)) := rfl

private theorem priorParameters_measurable :
    MeasurableMap parameterSpace Normal.parameterSpace priorParameters :=
  comap_lift (Space.pair_measurable priorMean_measurable priorVariance_measurable)

private theorem posteriorParameters_measurable :
    MeasurableMap parameterSpace Normal.parameterSpace posteriorParameters :=
  comap_lift (Space.pair_measurable
    (measurable_div (measurable_add
        (measurable_mul priorVariance_measurable observation_measurable)
        (measurable_mul likelihoodVariance_measurable priorMean_measurable))
      (measurable_add priorVariance_measurable likelihoodVariance_measurable))
    (measurable_div (measurable_mul priorVariance_measurable likelihoodVariance_measurable)
      (measurable_add priorVariance_measurable likelihoodVariance_measurable)))

/-! ### The model's kernels -/

/-- The prior law over the latent, at the runtime prior parameters. -/
noncomputable def priorKernel : Kernel parameterSpace borel :=
  Normal.kernel.precomp priorParameters priorParameters_measurable

/-- The posterior law over the latent, at the runtime posterior parameters. -/
noncomputable def posteriorKernel : Kernel parameterSpace borel :=
  Normal.kernel.precomp posteriorParameters posteriorParameters_measurable

@[trust_claim] theorem priorKernel_probability (parameters : Parameters) :
    Measure.IsProbability (priorKernel parameters) :=
  Normal.probability (priorParameters parameters)

@[trust_claim] theorem posteriorKernel_probability (parameters : Parameters) :
    Measure.IsProbability (posteriorKernel parameters) :=
  Normal.probability (posteriorParameters parameters)

@[trust_claim] theorem priorKernel_finite : Kernel.IsFinite priorKernel :=
  ⟨⟨ENNReal.one, True.intro, fun parameters => by
    rw [(priorKernel_probability parameters).univ_eq_one]
    exact ENNReal.le_refl _⟩⟩

noncomputable def priorKernelSFinite : Kernel.IsSFinite priorKernel :=
  priorKernel_finite.toSFinite

/-- The likelihood density of the observation given the latent, at the runtime
likelihood variance. It is a density in the observation, and a weight in the
latent. -/
noncomputable def likelihoodDensity (parameters : Parameters) (latent : Carrier) : NNReal :=
  Gaussian.density latent (likelihoodVariance parameters) (observation parameters)

/-- The evidence: the Normal density of the observation at the prior mean and
the summed variance. -/
noncomputable def evidence (parameters : Parameters) : NNReal :=
  Gaussian.density (priorMean parameters)
    (add (priorVariance parameters) (likelihoodVariance parameters)) (observation parameters)

@[trust_claim] theorem evidence_eq (parameters : Parameters) :
    evidence parameters = Normal.density (evidenceParameters parameters) (observation parameters) :=
  rfl

/-- The evidence is strictly positive at every parameter in the domain, because
the summed variance is positive there. -/
@[trust_claim] theorem evidence_positive (parameters : Parameters) :
    lt zero (evidence parameters).toReal :=
  Gaussian.density_positive _ _ (add_positive parameters.property.1 parameters.property.2) _

@[trust_claim] theorem evidence_nonzero (parameters : Parameters) : evidence parameters ≠ NNReal.zero :=
  (NNReal.zero_lt_iff_ne_zero _).mp (evidence_positive parameters)

/-- The evidence is finite by construction: it is a value of the density, which
is `NNReal`, so its extended image is never `top`. -/
@[trust_claim] theorem evidence_finite (parameters : Parameters) :
    ENNReal.Finite (ENNReal.finite (evidence parameters)) := True.intro

@[trust_claim] theorem likelihoodDensity_measurable :
    ENNRealMeasurable (Space.product parameterSpace borel)
      (fun pair : Parameters × Carrier =>
        ENNReal.finite (likelihoodDensity pair.1 pair.2)) := by
  have variance : MeasurableMap (Space.product parameterSpace borel) borel
      (fun pair : Parameters × Carrier => likelihoodVariance pair.1) :=
    MeasurableMap.comp likelihoodVariance_measurable
      (Space.first_measurable parameterSpace borel)
  have value : MeasurableMap (Space.product parameterSpace borel) borel
      (fun pair : Parameters × Carrier => observation pair.1) :=
    MeasurableMap.comp observation_measurable (Space.first_measurable parameterSpace borel)
  have arranged : MeasurableMap (Space.product parameterSpace borel)
      (Space.product (Space.product borel borel) borel)
      (fun pair : Parameters × Carrier => ((pair.2, likelihoodVariance pair.1),
        observation pair.1)) :=
    Space.pair_measurable
      (Space.pair_measurable (Space.second_measurable parameterSpace borel) variance) value
  exact ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Gaussian.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : Parameters × Carrier =>
      ((pair.2, likelihoodVariance pair.1), observation pair.1))
    Gaussian.density_measurable arranged

/-- The unnormalized posterior: the prior reweighted by the likelihood of the
observation. This is exactly what a Church `score` followed by a return
denotes, by `Interpretation.condition_apply`. -/
noncomputable def unnormalizedPosterior : Kernel parameterSpace borel :=
  priorKernel.withDensity priorKernelSFinite
    (fun parameters latent => ENNReal.finite (likelihoodDensity parameters latent))
    likelihoodDensity_measurable

/-! ### The conjugacy theorem -/

/-- The unnormalized posterior kernel: the prior scored by the likelihood of the
observation equals the evidence times the Normal kernel at the posterior
parameters. Both variances are runtime values, and the identity holds at every
parameter in the domain. -/
@[trust_claim] theorem unnormalizedPosterior_apply (parameters : Parameters) :
    unnormalizedPosterior parameters =
      Measure.smul (ENNReal.finite (evidence parameters)) (posteriorKernel parameters) := by
  have prior : priorKernel parameters =
      volume.withDensity (fun latent =>
        ENNReal.finite (Gaussian.density (priorMean parameters) (priorVariance parameters)
          latent)) :=
    Gaussian.law_eq_withDensity (priorMean parameters) (priorVariance parameters)
      (priorParameters parameters).property
  have posterior : posteriorKernel parameters =
      volume.withDensity (fun latent =>
        ENNReal.finite (Gaussian.density (posteriorMeanValue parameters)
          (posteriorVarianceValue parameters) latent)) :=
    Gaussian.law_eq_withDensity (posteriorMeanValue parameters)
      (posteriorVarianceValue parameters) (posteriorParameters parameters).property
  change (priorKernel parameters).withDensity
    (fun latent => ENNReal.finite (likelihoodDensity parameters latent)) = _
  rw [prior, Measure.withDensity_withDensity volume
      (Gaussian.density_measurable_slice (priorMean parameters) (priorVariance parameters))
      (by
        exact ENNRealMeasurable.comp
          (map := fun triple : (Carrier × Carrier) × Carrier =>
            ENNReal.finite (Gaussian.density triple.1.1 triple.1.2 triple.2))
          (before := fun latent : Carrier =>
            ((latent, likelihoodVariance parameters), observation parameters))
          Gaussian.density_measurable
          (Space.pair_measurable
            (Space.pair_measurable (MeasurableMap.identity borel)
              (MeasurableMap.constant borel borel (likelihoodVariance parameters)))
            (MeasurableMap.constant borel borel (observation parameters)))),
    posterior,
    Measure.smul_withDensity volume (ENNReal.finite (evidence parameters))
      (Gaussian.density_measurable_slice (posteriorMeanValue parameters)
        (posteriorVarianceValue parameters))]
  apply congrArg (Measure.withDensity volume)
  funext latent
  rw [ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
  exact congrArg ENNReal.finite
    (Gaussian.density_conjugate parameters.property.1 parameters.property.2
      (observation parameters) (priorMean parameters) latent)

/-! ### The score-and-return form

A Church program that scores the prior draw by the likelihood and returns it
denotes the prior bound to a scaled Dirac measure. That kernel is the shape the
engine's registered rule will match, and it is the same measure as the density
reweighting above.
-/

/-- The weight-and-return kernel of a fixed parameter tuple. -/
@[trust_claim] noncomputable def weightedDirac (parameters : Parameters) : Kernel borel borel where
  toFun := fun latent => Measure.smul (ENNReal.finite (likelihoodDensity parameters latent))
    (Measure.dirac borel latent)
  measurable := by
    intro region regionMeasurable
    have slice : ENNRealMeasurable borel
        (fun latent => ENNReal.finite (likelihoodDensity parameters latent)) :=
      ENNRealMeasurable.comp
        (map := fun triple : (Carrier × Carrier) × Carrier =>
          ENNReal.finite (Gaussian.density triple.1.1 triple.1.2 triple.2))
        (before := fun latent : Carrier =>
          ((latent, likelihoodVariance parameters), observation parameters))
        Gaussian.density_measurable
        (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.identity borel)
            (MeasurableMap.constant borel borel (likelihoodVariance parameters)))
          (MeasurableMap.constant borel borel (observation parameters)))
    have equal : (fun latent => Measure.smul
          (ENNReal.finite (likelihoodDensity parameters latent))
          (Measure.dirac borel latent) region) =
        ennrealIndicator region
          (fun latent => ENNReal.finite (likelihoodDensity parameters latent)) := by
      classical
      funext latent
      rw [Measure.smul_apply_measurable _ _ regionMeasurable,
        Measure.dirac_apply borel latent regionMeasurable]
      unfold ennrealIndicator ennrealPiecewise
      by_cases member : region latent
      · rw [ite_eq_left member, ite_eq_left member, ENNReal.mul_one]
      · rw [ite_eq_right member, ite_eq_right member, ENNReal.mul_zero]
    rw [equal]
    exact slice.indicator regionMeasurable

/-- Scoring the prior draw and returning it denotes the unnormalized posterior. -/
@[trust_claim] theorem bind_weightedDirac (parameters : Parameters) :
    Measure.bind (priorKernel parameters) (weightedDirac parameters) =
      unnormalizedPosterior parameters := by
  apply Measure.ext
  intro region regionMeasurable
  rw [Measure.bind_apply _ _ regionMeasurable]
  change lintegral (priorKernel parameters)
    (fun latent => Measure.smul (ENNReal.finite (likelihoodDensity parameters latent))
      (Measure.dirac borel latent) region) = _
  have equal : (fun latent => Measure.smul
        (ENNReal.finite (likelihoodDensity parameters latent))
        (Measure.dirac borel latent) region) =
      ennrealIndicator region
        (fun latent => ENNReal.finite (likelihoodDensity parameters latent)) := by
    classical
    funext latent
    rw [Measure.smul_apply_measurable _ _ regionMeasurable,
      Measure.dirac_apply borel latent regionMeasurable]
    unfold ennrealIndicator ennrealPiecewise
    by_cases member : region latent
    · rw [ite_eq_left member, ite_eq_left member, ENNReal.mul_one]
    · rw [ite_eq_right member, ite_eq_right member, ENNReal.mul_zero]
  rw [equal, lintegral_indicator (priorKernel parameters) region regionMeasurable]
  change _ = (priorKernel parameters).withDensity
    (fun latent => ENNReal.finite (likelihoodDensity parameters latent)) region
  rw [Measure.withDensity_apply _ _ regionMeasurable]

/-- The score-and-return program's law is the evidence times the posterior. -/
@[trust_claim] theorem bind_weightedDirac_apply (parameters : Parameters) :
    Measure.bind (priorKernel parameters) (weightedDirac parameters) =
      Measure.smul (ENNReal.finite (evidence parameters)) (posteriorKernel parameters) :=
  (bind_weightedDirac parameters).trans (unnormalizedPosterior_apply parameters)

/-! ### Normalizability and the posterior law -/

/-- The total unnormalized mass is exactly the evidence. -/
@[trust_claim] theorem unnormalizedPosterior_mass (parameters : Parameters) :
    unnormalizedPosterior parameters Set.univ = ENNReal.finite (evidence parameters) := by
  rw [unnormalizedPosterior_apply, Measure.smul_apply_measurable _ _ borel.univ,
    (posteriorKernel_probability parameters).univ_eq_one, ENNReal.mul_one]

/-- The unnormalized posterior can be conditioned at every parameter in the
domain, because the evidence is positive and finite there. -/
@[trust_claim] theorem normalizable (parameters : Parameters) :
    Measure.IsNormalizable (unnormalizedPosterior parameters) where
  finite := ⟨by rw [unnormalizedPosterior_mass]; exact True.intro⟩
  nonzero := by
    rw [unnormalizedPosterior_mass]
    intro vanished
    exact evidence_nonzero parameters (ENNReal.finite_injective vanished)

/-- The normalized posterior is the Normal law at the posterior parameters. No
premise is left for the caller. -/
@[trust_claim] theorem normalize_eq (parameters : Parameters) :
    Measure.normalize (unnormalizedPosterior parameters) (normalizable parameters) =
      posteriorKernel parameters := by
  apply Measure.normalize_eq_of_smul_eq
  rw [unnormalizedPosterior_mass]
  exact (unnormalizedPosterior_apply parameters).symm

@[trust_claim] theorem normalize_probability (parameters : Parameters) :
    Measure.IsProbability
      (Measure.normalize (unnormalizedPosterior parameters) (normalizable parameters)) :=
  Measure.normalize_isProbability _ _

/-! ### The likelihood's density bound and the posterior's moments -/

/-- The supremum bound the rejection tool and the registry consume: the
likelihood weight never exceeds the reciprocal of `sqrt(2*pi*likelihoodVariance)`,
uniformly in the latent. -/
@[trust_claim] theorem likelihoodDensity_bound (parameters : Parameters) (latent : Carrier) :
    NNReal.le (likelihoodDensity parameters latent)
      (NNReal.ofReal (inverse
        (Gaussian.normalizer (likelihoodVariance parameters)).toReal)) :=
  Gaussian.density_bound (likelihoodVariance parameters) parameters.property.2 latent
    (observation parameters)

/-- The posterior's mean is the runtime posterior mean, with a finite signed
integral certificate. -/
@[trust_claim] theorem posterior_mean_integral (parameters : Parameters) :
    HasRealIntegral (posteriorKernel parameters) (fun latent => latent)
      (posteriorMeanValue parameters) :=
  Normal.mean_integral (posteriorParameters parameters)

/-- The posterior's variance is the runtime posterior variance, with a finite
signed integral certificate for the centered square. -/
@[trust_claim] theorem posterior_variance_integral (parameters : Parameters) :
    HasRealIntegral (posteriorKernel parameters)
      (Normal.centeredSquare (posteriorParameters parameters))
      (posteriorVarianceValue parameters) :=
  Normal.variance_integral (posteriorParameters parameters)

/-- The posterior's raw second moment. -/
@[trust_claim] theorem posterior_second_moment_integral (parameters : Parameters) :
    HasRealIntegral (posteriorKernel parameters) (fun latent => mul latent latent)
      (Normal.secondMomentValue (posteriorParameters parameters)) :=
  Normal.second_moment_integral (posteriorParameters parameters)

end RePPL.Distributions.Normal.Conjugate
