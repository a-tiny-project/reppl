module
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ConjugateGaussian.Requests
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.ConjugateGaussian.Predictive

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Inference.Derive.Bracket RePPL.Inference.Derive.Bracket.Likelihood RePPL.Inference.Derive.Bracket.Runs RePPL.Inference.Derive.Bracket.Sequential RePPL.Inference.Derive.Continuous RePPL.Inference.Derive.Match RePPL.Inference.Density.Registry RePPL.Inference.Density.Densities.Categorical RePPL.Inference.Density.Densities.Gaussian RePPL.Inference.Density.Densities.Jacobian RePPL.Inference.Density.Densities.Jacobian.Line RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Likelihood.Threshold RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Density.Support RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Presentation RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Safe.Call (callSite)

open Examples.Studies.ConjugateGaussian.Model Examples.Studies.ConjugateGaussian.Conjugacy Examples.Studies.ConjugateGaussian.Requests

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
        (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters))
        region := by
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
    have measurable := (Gaussian.kernel.measurable regionMeasurable).comp (Space.pair_measurable
      (MeasurableMap.identity borel)
      (MeasurableMap.constant borel borel (Conjugate.likelihoodVariance parameters)))
    simp only [Gaussian.kernel_apply] at measurable
    exact measurable
  calc
    _ = lintegral volume (fun latent =>
      ENNReal.mul
        (ENNReal.finite (Gaussian.density (Conjugate.priorMean parameters)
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
    _ = lintegral (volume.restrict region)
        (fun observation => lintegral volume (fun latent => joint (latent, observation))) :=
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
      rw [Gaussian.law_eq_withDensity _ _ parameters.property.1,
        lintegral_withDensity volume
          (Gaussian.density_measurable_slice (Conjugate.priorMean parameters)
            (Conjugate.priorVariance parameters))
          (ENNRealMeasurable.comp
            (map := fun pair : Carrier × Carrier =>
              ENNReal.finite
                (Gaussian.density pair.1 (Conjugate.likelihoodVariance parameters) pair.2))
            (before := fun latent : Carrier => (latent, observation))
            (likelihood_measurable (Conjugate.likelihoodVariance parameters))
            (Space.pair_measurable (MeasurableMap.identity borel)
              (MeasurableMap.constant borel borel observation)))]
    _ = _ :=
      (Gaussian.law_apply _ _ (add_positive parameters.property.1 parameters.property.2)
        regionMeasurable).symm

/-- The prior predictive denotes the evidence law, the Normal at the prior mean
and the summed variance, at every valid tuple. -/
@[trust_claim] theorem predictive_law (parameters : Conjugate.Parameters) :
    (predictiveMeaning).kernel (typedOf parameters, ()) =
      (kernel (Conjugate.evidenceParameters parameters)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  have gaussianReading : FirstOrderInterpretation Polar.Family.Kernel.parameterEnvironment
      (.real .all) gaussian := ⟨Polar.Family.Kernel.gaussian_safe⟩
  have call : FirstOrderInterpretation typedEnvironment (.real .all)
      (.bind (gaussian.subst (callSite priorDrawArgument))
        (gaussian.subst (callSite predictiveLikelihoodArgument))) := predictiveMeaning
  have likelihoodReading : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .all) typedEnvironment) (.real .all)
      (gaussian.subst (callSite predictiveLikelihoodArgument)) := by derive
  rw [FirstOrderInterpretation.kernel_congr predictiveMeaning call predictive_call]
  erw [FirstOrderInterpretation.kernel_bind_apply (.real .all) call likelihoodReading
    (typedOf parameters, ())]
  have priorReading : FirstOrderInterpretation typedEnvironment (.real .all)
      (gaussian.subst (callSite priorDrawArgument)) := call.source
  have prior : priorReading.kernel (typedOf parameters, ()) =
      (kernel (Conjugate.priorParameters parameters)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
    rw [FirstOrderInterpretation.kernel_call (carrier := Polar.Proposal.parameterOrder) priorReading
        gaussianReading rfl _ (priorDrawArgument_eval parameters)]
    exact Polar.Family.Kernel.gaussian_kernel _ (Conjugate.priorParameters parameters)
  apply Measure.ext
  intro region regionMeasurable
  have lifted : borel.Measurable (Set.preimage Carrier.Stock.Real.realLift region) :=
    Carrier.Stock.Real.realLift_measurable regionMeasurable
  erw [Measure.bind_apply _ _ regionMeasurable, prior]
  have likelihood : ∀ latent : (Ty.real .all).denote base,
      likelihoodReading.kernel (latent, typedOf parameters, ()) region =
        Gaussian.law latent.val (Conjugate.likelihoodVariance parameters)
          (Set.preimage Carrier.Stock.Real.realLift region) := fun latent => by
    rw [FirstOrderInterpretation.kernel_call (carrier := Polar.Proposal.parameterOrder)
        likelihoodReading gaussianReading rfl _ rfl]
    erw [Polar.Family.Kernel.gaussian_kernel_at gaussianReading]
    rw [Measure.map_apply _ _ _ regionMeasurable]
    change (RePPL.Distributions.Normal.kernel (RePPL.Distributions.Normal.decode
      (Phrase.eval base predictiveLikelihoodArgument _ (latent, typedOf parameters, ()))))
        (Set.preimage Carrier.Stock.Real.realLift region) = _
    simp only [predictiveLikelihoodArgument, phrase_eval, Var.get] <;> rfl
  have kernelMeasurable : ENNRealMeasurable borel (fun latent =>
    Gaussian.law latent (Conjugate.likelihoodVariance parameters)
      (Set.preimage Carrier.Stock.Real.realLift region)) := by
    have measurable := (Gaussian.kernel.measurable lifted).comp (Space.pair_measurable
      (MeasurableMap.identity borel)
      (MeasurableMap.constant borel borel (Conjugate.likelihoodVariance parameters)))
    simp only [Gaussian.kernel_apply] at measurable
    exact measurable
  refine Eq.trans (lintegral_congr _ likelihood) ?_
  rw [lintegral_map _ _ Carrier.Stock.Real.realLift_measurable
      (ENNRealMeasurable.comp kernelMeasurable (Space.comap_map Subtype.val borel)),
    Measure.map_apply _ _ _ regionMeasurable]
  change lintegral (Gaussian.law (Conjugate.priorMean parameters) (Conjugate.priorVariance parameters))
      (fun latent => Gaussian.law latent (Conjugate.likelihoodVariance parameters)
        (Set.preimage Carrier.Stock.Real.realLift region)) =
    Gaussian.law (Conjugate.priorMean parameters)
      (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters))
      (Set.preimage Carrier.Stock.Real.realLift region)
  exact predictive_region parameters lifted
end Examples.Studies.ConjugateGaussian.Predictive
