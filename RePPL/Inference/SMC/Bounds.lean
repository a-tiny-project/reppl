module

public import RePPL.Inference.Core.Bounds
public import RePPL.Inference.Exact.Forms.Bounds
public import RePPL.Inference.Weighted.Bounds
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.SMC.SIR
public import RePPL.Inference.SMC.Meta
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Bounds

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Requests
open RePPL.Inference.Exact.Encoded
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Weighted.Answer
open RePPL.Inference.Weighted.Estimate
open RePPL.Inference.Weighted.Estimators.Reciprocal
open RePPL.Inference.Weighted.LogEstimate
open RePPL.Inference.Weighted.Bounds
open RePPL.Inference.SMC.Forms.Population
open RePPL.Inference.SMC.Particle
open RePPL.Inference.SMC.SIR
open RePPL.Inference.SMC.Meta
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section MetaInferenceBounds

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- Automatic AIDE `upperBoundExt` on `KL(P ‖ Q)` for any two inference
programs equipped with `MetaInferencePair`s (covering SIR/CIS, multi-step
SMC/CSMC, and RAVI uniformly), realized by `Code.aideKLDraw`. -/
@[trust_claim] theorem metaPair_aide_kl_upperBoundExt
    {pProg qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pMeaning : FirstOrderInterpretation environment result pProg)
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (pairP : MetaInferencePair source environment result pProg reference encoding)
    (pairQ : MetaInferencePair source environment result qProg reference encoding)
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (pMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter)))
    (integrableWhenPos : ∀ parameter,
      Measure.AbsolutelyContinuous (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness pairP.reciprocal parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
      ((pMeaning.kernel (encoding.encode parameter)).semiproduct
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral (strictReciprocalWitness pairP.reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((pMeaning.kernel (encoding.encode parameter)).semiproduct
            (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
              (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideKLDraw pairP.reciprocal.exhibit pairQ.densityEstimate.exhibit),
      upperBoundExt
        (fun parameter => klEReal (pMeaning.kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  aide_kl_upperBoundExt_of_answers pMeaning qMeaning refSigma
    pairP.reciprocal pairQ.densityEstimate pDenMeas qDenMeas hpDen hqDen qUnbiased
    integrableWhenPos

/-- Automatic AIDE `upperBoundExt` on Jeffreys divergence `J(P, Q)` for any two
inference programs equipped with `MetaInferencePair`s (SIR/CIS, CSMC, or RAVI),
realized by `Code.aideJeffreysDraw`. -/
@[trust_claim] theorem metaPair_aide_jeffreys_upperBoundExt
    {pProg qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pMeaning : FirstOrderInterpretation environment result pProg)
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (pairP : MetaInferencePair source environment result pProg reference encoding)
    (pairQ : MetaInferencePair source environment result qProg reference encoding)
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (pMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter)))
    (pUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (pDen parameter z))
        (pairP.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter)))
    (fwdInt : ∀ parameter,
      Measure.AbsolutelyContinuous (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness pairP.reciprocal parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
      ((pMeaning.kernel (encoding.encode parameter)).semiproduct
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral (strictReciprocalWitness pairP.reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((pMeaning.kernel (encoding.encode parameter)).semiproduct
            (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
              (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (revInt : ∀ parameter,
      Measure.AbsolutelyContinuous (qMeaning.kernel (encoding.encode parameter))
        (pMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness pairQ.reciprocal parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
      ((qMeaning.kernel (encoding.encode parameter)).semiproduct
        (pairP.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entQ negLogP negLogR negLogEst : Carrier,
        HasRealIntegral (qMeaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (qDen parameter z).toReal) entQ ∧
        HasRealIntegral (qMeaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (pDen parameter z).toReal)) negLogP ∧
        HasRealIntegral (strictReciprocalWitness pairQ.reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((qMeaning.kernel (encoding.encode parameter)).semiproduct
            (pairP.densityEstimate.witness.precomp (fun z => (parameter, z))
              (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideJeffreysDraw pairP.reciprocal.exhibit pairQ.reciprocal.exhibit
          pairQ.densityEstimate.exhibit pairP.densityEstimate.exhibit),
      upperBoundExt
        (fun parameter => jeffreysEReal (pMeaning.kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ := by
  obtain ⟨fwdReading, fwdBound⟩ := metaPair_aide_kl_upperBoundExt pMeaning qMeaning refSigma
    pairP pairQ pDenMeas qDenMeas hpDen hqDen qUnbiased fwdInt
  obtain ⟨revReading, revBound⟩ := metaPair_aide_kl_upperBoundExt qMeaning pMeaning refSigma
    pairQ pairP qDenMeas pDenMeas hqDen hpDen pUnbiased revInt
  exact aide_jeffreys_upperBoundExt_of_answers pMeaning qMeaning
    pairP.reciprocal pairQ.reciprocal pairQ.densityEstimate pairP.densityEstimate
    fwdReading revReading fwdBound revBound

/-- Automatic Stochastic SDOS fiber upper bound on `Jeffreys(posterior, Q)` for
any approximate posterior `Q` equipped with a `MetaInferencePair` (SIR/CIS,
multi-step CSMC, or RAVI), cancelling `log Z` pointwise on every draw. -/
@[trust_claim] theorem metaPair_stochastic_sdos_fiber_bound
    {qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (pairQ : MetaInferencePair source environment result qProg reference encoding)
    (parameter : α)
    (refSigma : Measure.SigmaFinite (reference parameter))
    {posterior : Measure result.space} (postProb : Measure.IsProbability posterior)
    {pNorm pTilde qDen : ty.denote base → NNReal}
    (pNormMeas : MeasurableMap result.space nonnegativeBorel pNorm)
    (qMeas : MeasurableMap result.space nonnegativeBorel qDen)
    (hpNorm : Measure.IsDensity posterior (reference parameter) (fun z => ENNReal.finite (pNorm z)))
    (hq : Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
      (fun z => ENNReal.finite (qDen z)))
    (hAC1 : Measure.AbsolutelyContinuous posterior (qMeaning.kernel (encoding.encode parameter)))
    (hAC2 : Measure.AbsolutelyContinuous (qMeaning.kernel (encoding.encode parameter)) posterior)
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero)
    (scaleEq : ∀ z, pTilde z = NNReal.mul Z (pNorm z))
    (rPosAE : (strictReciprocalWitness pairQ.reciprocal parameter).AE (fun draw => draw.2 ≠ NNReal.zero))
    (qUnbiased : UnbiasedEstimate (fun z => ENNReal.finite (qDen z))
      (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
        (Kernel.pair_left_measurable parameter)))
    (estPosAE : (posterior.semiproduct
      (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
        (Kernel.pair_left_measurable parameter))
      (Kernel.IsSFinite.ofMarkov qUnbiased.probability)).AE (fun pair => pair.2 ≠ NNReal.zero))
    {logPTildeP logPTildeQ negLogQP entQ negLogEst negLogR : Carrier}
    (logPTildePInt : HasRealIntegral posterior (fun z => logIntegral (pTilde z).toReal) logPTildeP)
    (logPTildeQInt : HasRealIntegral (qMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (pTilde z).toReal) logPTildeQ)
    (negLogQPInt : HasRealIntegral posterior (fun z => Dedekind.neg (logIntegral (qDen z).toReal))
      negLogQP)
    (entQInt : HasRealIntegral (qMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (qDen z).toReal) entQ)
    (estInt : HasRealIntegral (posterior.semiproduct
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov qUnbiased.probability))
      (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (rInt : HasRealIntegral (strictReciprocalWitness pairQ.reciprocal parameter)
      (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR) :
    ENNReal.le (Divergence.jeffreys posterior (qMeaning.kernel (encoding.encode parameter)))
        (ENNReal.ofReal (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
          (Dedekind.add negLogEst negLogR))) ∧
      Dedekind.le zero (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
        (Dedekind.add negLogEst negLogR)) := by
  have strictAt : StrictReciprocal (reference parameter)
      (qMeaning.kernel (encoding.encode parameter))
      (strictReciprocalWitness pairQ.reciprocal parameter) := by
    have sat := strictReciprocal_section
      ((Core.Request.pullback_sat _ _ _ _).mp pairQ.reciprocal.satisfaction) parameter
    rwa [law_target_reading_apply pairQ.reciprocal qMeaning parameter] at sat
  exact stochastic_sdos_fiber_bound refSigma postProb
    (qMeaning.kernel_isProbability (encoding.encode parameter))
    pNormMeas qMeas hpNorm hq hAC1 hAC2 ZNeZero scaleEq strictAt rPosAE qUnbiased estPosAE
    logPTildePInt logPTildeQInt negLogQPInt entQInt estInt rInt

end MetaInferenceBounds

section SIRAndCSMCBounds

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- Unconditional `Unit ⊕ ℝ` ELBO `lowerBoundExt` on `logMass target` for
`(extent + 1)`-particle weighted SIR (`Code.sirWeighted`), without requiring
almost-surely positive total weight. -/
@[trust_claim] theorem sir_elbo_lowerBoundExt (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetMeaning : FirstOrderInterpretation environment result target)
    (targetMassPos : ∀ parameter,
      ∃ Z : NNReal, Z ≠ NNReal.zero ∧
        targetMeaning.kernel (encoding.encode parameter) Set.univ = ENNReal.finite Z)
    (integrableWhenPos : ∀ parameter,
      (weightedSamplerWitness (Weighted.Law.ofLaw (o := result)
          (sirWeightedSampler extent proposalMeaning density targetMeaning)) parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
        ∃ m, HasRealIntegral
          (weightedSamplerWitness (Weighted.Law.ofLaw (o := result)
            (sirWeightedSampler extent proposalMeaning density targetMeaning)) parameter)
          (fun draw => logIntegral draw.2.toReal) m) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.elboDraw (Code.sirWeighted (extent + 1) proposal density.exhibit.value)),
      lowerBoundExt
        (fun parameter => logMass (targetMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  weighted_elbo_lowerBoundExt targetMeaning
    (Weighted.Law.ofLaw (o := result)
      (sirWeightedSampler extent proposalMeaning density targetMeaning))
    targetMassPos integrableWhenPos

/-- Automatic CIS/SIR AIDE `upperBoundExt` on `Jeffreys(sir₁, sir₂)` comparing
two SIR approximate inference programs directly via `MetaInferencePair.ofSIR`. -/
@[trust_claim] theorem sir_aide_jeffreys_upperBoundExt
    (extent₁ extent₂ : Nat)
    {target₁ target₂ : context ⊢ Measure ty} {proposal₁ proposal₂ : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (prop₁Meaning : FirstOrderInterpretation environment result proposal₁)
    (prop₂Meaning : FirstOrderInterpretation environment result proposal₂)
    (impDen₁ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₁
      (prop₁Meaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (impDen₂ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₂
      (prop₂Meaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (tgtDen₁ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₁
      reference encoding)
    (tgtDen₂ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₂
      reference encoding)
    (wPos₁ : ∀ parameter,
      (prop₁Meaning.kernel (encoding.encode parameter)).AE fun x =>
        impDen₁.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (wPos₂ : ∀ parameter,
      (prop₂Meaning.kernel (encoding.encode parameter)).AE fun x =>
        impDen₂.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (tgtSafe₁ : Meaning.Safe target₁ Set.univ)
    (tgtSafe₂ : Meaning.Safe target₂ Set.univ)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (sir₁Meaning : FirstOrderInterpretation environment result
      (Code.sir (extent₁ + 1) proposal₁ impDen₁.exhibit.value))
    (sir₂Meaning : FirstOrderInterpretation environment result
      (Code.sir (extent₂ + 1) proposal₂ impDen₂.exhibit.value))
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (sir₁Meaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (sir₂Meaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        ((MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (pUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (pDen parameter z))
        ((MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (fwdInt : ∀ parameter,
      Measure.AbsolutelyContinuous (sir₁Meaning.kernel (encoding.encode parameter))
        (sir₂Meaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness (MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
      ((sir₁Meaning.kernel (encoding.encode parameter)).semiproduct
        ((MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (sir₁Meaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (sir₁Meaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral
          (strictReciprocalWitness (MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁).reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((sir₁Meaning.kernel (encoding.encode parameter)).semiproduct
            ((MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂).densityEstimate.witness.precomp
              (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (revInt : ∀ parameter,
      Measure.AbsolutelyContinuous (sir₂Meaning.kernel (encoding.encode parameter))
        (sir₁Meaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness (MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
      ((sir₂Meaning.kernel (encoding.encode parameter)).semiproduct
        ((MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entQ negLogP negLogR negLogEst : Carrier,
        HasRealIntegral (sir₂Meaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (qDen parameter z).toReal) entQ ∧
        HasRealIntegral (sir₂Meaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (pDen parameter z).toReal)) negLogP ∧
        HasRealIntegral
          (strictReciprocalWitness (MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂).reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((sir₂Meaning.kernel (encoding.encode parameter)).semiproduct
            ((MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁).densityEstimate.witness.precomp
              (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    let pair₁ := MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁
    let pair₂ := MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideJeffreysDraw pair₁.reciprocal.exhibit pair₂.reciprocal.exhibit
          pair₂.densityEstimate.exhibit pair₁.densityEstimate.exhibit),
      upperBoundExt
        (fun parameter => jeffreysEReal (sir₁Meaning.kernel (encoding.encode parameter))
          (sir₂Meaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  metaPair_aide_jeffreys_upperBoundExt sir₁Meaning sir₂Meaning refSigma
    (MetaInferencePair.ofSIR extent₁ prop₁Meaning impDen₁ tgtDen₁ wPos₁ tgtSafe₁)
    (MetaInferencePair.ofSIR extent₂ prop₂Meaning impDen₂ tgtDen₂ wPos₂ tgtSafe₂)
    pDenMeas qDenMeas hpDen hqDen qUnbiased pUnbiased fwdInt revInt

/-- Automatic CSMC AIDE `upperBoundExt` on `Jeffreys(select forward₁, select forward₂)`
for arbitrary multi-step resampled SMC populations via `MetaInferencePair.ofCSMC`. -/
@[trust_claim] theorem csmc_aide_jeffreys_upperBoundExt
    {extent₁ extent₂ : Nat}
    {forward₁ : context ⊢ Prob (populationTy (extent₁ + 1) ty)}
    {forward₂ : context ⊢ Prob (populationTy (extent₂ + 1) ty)}
    {target₁ target₂ : context ⊢ Measure ty}
    {reference : Kernel source result.space}
    (cond₁ : Gibbs.Encoded.ChurchConditionalAnswer extent₁ source environment forward₁ target₁ encoding)
    (cond₂ : Gibbs.Encoded.ChurchConditionalAnswer extent₂ source environment forward₂ target₂ encoding)
    (fwd₁Meaning : FirstOrderInterpretation environment (populationType (extent₁ + 1) result) forward₁)
    (fwd₂Meaning : FirstOrderInterpretation environment (populationType (extent₂ + 1) result) forward₂)
    (tgtDen₁ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₁
      reference encoding)
    (tgtDen₂ : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target₂
      reference encoding)
    (pos₁ : TotalWeightPositive extent₁ environment result encoding forward₁)
    (pos₂ : TotalWeightPositive extent₂ environment result encoding forward₂)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (sel₁Meaning : FirstOrderInterpretation environment result (Code.select (extent₁ + 1) forward₁))
    (sel₂Meaning : FirstOrderInterpretation environment result (Code.select (extent₂ + 1) forward₂))
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (sel₁Meaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (sel₂Meaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        ((MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (pUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (pDen parameter z))
        ((MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (fwdInt : ∀ parameter,
      Measure.AbsolutelyContinuous (sel₁Meaning.kernel (encoding.encode parameter))
        (sel₂Meaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness (MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
      ((sel₁Meaning.kernel (encoding.encode parameter)).semiproduct
        ((MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (sel₁Meaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (sel₁Meaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral
          (strictReciprocalWitness (MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁).reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((sel₁Meaning.kernel (encoding.encode parameter)).semiproduct
            ((MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂).densityEstimate.witness.precomp
              (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (revInt : ∀ parameter,
      Measure.AbsolutelyContinuous (sel₂Meaning.kernel (encoding.encode parameter))
        (sel₁Meaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness (MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
      ((sel₂Meaning.kernel (encoding.encode parameter)).semiproduct
        ((MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entQ negLogP negLogR negLogEst : Carrier,
        HasRealIntegral (sel₂Meaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (qDen parameter z).toReal) entQ ∧
        HasRealIntegral (sel₂Meaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (pDen parameter z).toReal)) negLogP ∧
        HasRealIntegral
          (strictReciprocalWitness (MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂).reciprocal parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((sel₂Meaning.kernel (encoding.encode parameter)).semiproduct
            ((MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁).densityEstimate.witness.precomp
              (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (pUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    let pair₁ := MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁
    let pair₂ := MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideJeffreysDraw pair₁.reciprocal.exhibit pair₂.reciprocal.exhibit
          pair₂.densityEstimate.exhibit pair₁.densityEstimate.exhibit),
      upperBoundExt
        (fun parameter => jeffreysEReal (sel₁Meaning.kernel (encoding.encode parameter))
          (sel₂Meaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  metaPair_aide_jeffreys_upperBoundExt sel₁Meaning sel₂Meaning refSigma
    (MetaInferencePair.ofCSMC cond₁ fwd₁Meaning tgtDen₁ pos₁)
    (MetaInferencePair.ofCSMC cond₂ fwd₂Meaning tgtDen₂ pos₂)
    pDenMeas qDenMeas hpDen hqDen qUnbiased pUnbiased fwdInt revInt

/-- Automatic Stochastic SDOS fiber upper bound on `Jeffreys(posterior, sir)`
for an `(extent + 1)`-particle SIR proposal via `MetaInferencePair.ofSIR`,
cancelling `log Z` pointwise on every draw. -/
@[trust_claim] theorem sir_stochastic_sdos_fiber_bound (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (propMeaning : FirstOrderInterpretation environment result proposal)
    (impDen : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (propMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (tgtDen : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (wPos : ∀ parameter,
      (propMeaning.kernel (encoding.encode parameter)).AE fun x =>
        impDen.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (tgtSafe : Meaning.Safe target Set.univ)
    (sirMeaning : FirstOrderInterpretation environment result
      (Code.sir (extent + 1) proposal impDen.exhibit.value))
    (parameter : α)
    (refSigma : Measure.SigmaFinite (reference parameter))
    {posterior : Measure result.space} (postProb : Measure.IsProbability posterior)
    {pNorm pTilde qDen : ty.denote base → NNReal}
    (pNormMeas : MeasurableMap result.space nonnegativeBorel pNorm)
    (qMeas : MeasurableMap result.space nonnegativeBorel qDen)
    (hpNorm : Measure.IsDensity posterior (reference parameter) (fun z => ENNReal.finite (pNorm z)))
    (hq : Measure.IsDensity (sirMeaning.kernel (encoding.encode parameter)) (reference parameter)
      (fun z => ENNReal.finite (qDen z)))
    (hAC1 : Measure.AbsolutelyContinuous posterior (sirMeaning.kernel (encoding.encode parameter)))
    (hAC2 : Measure.AbsolutelyContinuous (sirMeaning.kernel (encoding.encode parameter)) posterior)
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero)
    (scaleEq : ∀ z, pTilde z = NNReal.mul Z (pNorm z))
    (rPosAE :
      (strictReciprocalWitness
        (MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero))
    (qUnbiased : UnbiasedEstimate (fun z => ENNReal.finite (qDen z))
      ((MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe).densityEstimate.witness.precomp
        (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (estPosAE : (posterior.semiproduct
      ((MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe).densityEstimate.witness.precomp
        (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
      (Kernel.IsSFinite.ofMarkov qUnbiased.probability)).AE (fun pair => pair.2 ≠ NNReal.zero))
    {logPTildeP logPTildeQ negLogQP entQ negLogEst negLogR : Carrier}
    (logPTildePInt : HasRealIntegral posterior (fun z => logIntegral (pTilde z).toReal) logPTildeP)
    (logPTildeQInt : HasRealIntegral (sirMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (pTilde z).toReal) logPTildeQ)
    (negLogQPInt : HasRealIntegral posterior (fun z => Dedekind.neg (logIntegral (qDen z).toReal))
      negLogQP)
    (entQInt : HasRealIntegral (sirMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (qDen z).toReal) entQ)
    (estInt : HasRealIntegral (posterior.semiproduct
        ((MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov qUnbiased.probability))
      (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (rInt : HasRealIntegral
      (strictReciprocalWitness
        (MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe).reciprocal parameter)
      (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR) :
    ENNReal.le (Divergence.jeffreys posterior (sirMeaning.kernel (encoding.encode parameter)))
        (ENNReal.ofReal (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
          (Dedekind.add negLogEst negLogR))) ∧
      Dedekind.le zero (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
        (Dedekind.add negLogEst negLogR)) :=
  metaPair_stochastic_sdos_fiber_bound sirMeaning
    (MetaInferencePair.ofSIR extent propMeaning impDen tgtDen wPos tgtSafe)
    parameter refSigma postProb pNormMeas qMeas hpNorm hq hAC1 hAC2 ZNeZero scaleEq
    rPosAE qUnbiased estPosAE logPTildePInt logPTildeQInt negLogQPInt entQInt estInt rInt

/-- Automatic Stochastic SDOS fiber upper bound on `Jeffreys(posterior, select forward)`
for an arbitrary multi-step resampled SMC proposal via `MetaInferencePair.ofCSMC`,
cancelling `log Z` pointwise on every draw. -/
@[trust_claim] theorem csmc_stochastic_sdos_fiber_bound {extent : Nat}
    {forward : context ⊢ Prob (populationTy (extent + 1) ty)}
    {target : context ⊢ Measure ty}
    {reference : Kernel source result.space}
    (cond : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target encoding)
    (fwdMeaning : FirstOrderInterpretation environment (populationType (extent + 1) result) forward)
    (tgtDen : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (pos : TotalWeightPositive extent environment result encoding forward)
    (selMeaning : FirstOrderInterpretation environment result (Code.select (extent + 1) forward))
    (parameter : α)
    (refSigma : Measure.SigmaFinite (reference parameter))
    {posterior : Measure result.space} (postProb : Measure.IsProbability posterior)
    {pNorm pTilde qDen : ty.denote base → NNReal}
    (pNormMeas : MeasurableMap result.space nonnegativeBorel pNorm)
    (qMeas : MeasurableMap result.space nonnegativeBorel qDen)
    (hpNorm : Measure.IsDensity posterior (reference parameter) (fun z => ENNReal.finite (pNorm z)))
    (hq : Measure.IsDensity (selMeaning.kernel (encoding.encode parameter)) (reference parameter)
      (fun z => ENNReal.finite (qDen z)))
    (hAC1 : Measure.AbsolutelyContinuous posterior (selMeaning.kernel (encoding.encode parameter)))
    (hAC2 : Measure.AbsolutelyContinuous (selMeaning.kernel (encoding.encode parameter)) posterior)
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero)
    (scaleEq : ∀ z, pTilde z = NNReal.mul Z (pNorm z))
    (rPosAE :
      (strictReciprocalWitness
        (MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero))
    (qUnbiased : UnbiasedEstimate (fun z => ENNReal.finite (qDen z))
      ((MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos).densityEstimate.witness.precomp
        (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (estPosAE : (posterior.semiproduct
      ((MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos).densityEstimate.witness.precomp
        (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
      (Kernel.IsSFinite.ofMarkov qUnbiased.probability)).AE (fun pair => pair.2 ≠ NNReal.zero))
    {logPTildeP logPTildeQ negLogQP entQ negLogEst negLogR : Carrier}
    (logPTildePInt : HasRealIntegral posterior (fun z => logIntegral (pTilde z).toReal) logPTildeP)
    (logPTildeQInt : HasRealIntegral (selMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (pTilde z).toReal) logPTildeQ)
    (negLogQPInt : HasRealIntegral posterior (fun z => Dedekind.neg (logIntegral (qDen z).toReal))
      negLogQP)
    (entQInt : HasRealIntegral (selMeaning.kernel (encoding.encode parameter))
      (fun z => logIntegral (qDen z).toReal) entQ)
    (estInt : HasRealIntegral (posterior.semiproduct
        ((MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos).densityEstimate.witness.precomp
          (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov qUnbiased.probability))
      (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (rInt : HasRealIntegral
      (strictReciprocalWitness
        (MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos).reciprocal parameter)
      (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR) :
    ENNReal.le (Divergence.jeffreys posterior (selMeaning.kernel (encoding.encode parameter)))
        (ENNReal.ofReal (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
          (Dedekind.add negLogEst negLogR))) ∧
      Dedekind.le zero (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
        (Dedekind.add negLogEst negLogR)) :=
  metaPair_stochastic_sdos_fiber_bound selMeaning
    (MetaInferencePair.ofCSMC cond fwdMeaning tgtDen pos)
    parameter refSigma postProb pNormMeas qMeas hpNorm hq hAC1 hAC2 ZNeZero scaleEq
    rPosAE qUnbiased estPosAE logPTildePInt logPTildeQInt negLogQPInt entQInt estInt rInt

/-- Automatic RAVI AIDE `upperBoundExt` on `KL(P ‖ Q)` comparing any
auxiliary-variable mixture `mixing >>= component` (with forward/reverse RAVI
meta-inference via `MetaInferencePair.ofRAVI`) against any other inference
program equipped with a `MetaInferencePair`. -/
@[trust_claim] theorem ravi_aide_kl_upperBoundExt
    {latent : Ty} {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    {qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (metaProposal : (context, ty) ⊢ Prob latent)
    (latentType : FirstOrder latent)
    (latentReference : Kernel source latentType.space)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (metaSampler : Exact.Encoded.SampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) metaProposal
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob
      mixing latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (fwdSupport : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target))
    (revSupport : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target))
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (pairQ : MetaInferencePair source environment result qProg reference encoding)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity ((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter))
        (reference parameter) (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter)))
    (integrableWhenPos : ∀ parameter,
      Measure.AbsolutelyContinuous
        ((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness
        (MetaInferencePair.ofRAVI metaProposal latentType latentReference mixingSampler
          componentSampler metaSampler mixingDensity componentDensity metaDensity
          mixingMeaning componentMeaning metaMeaning fwdSupport revSupport).reciprocal parameter).AE
        (fun draw => draw.2 ≠ NNReal.zero) →
      (((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter)).semiproduct
        (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral ((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral ((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral
          (strictReciprocalWitness
            (MetaInferencePair.ofRAVI metaProposal latentType latentReference mixingSampler
              componentSampler metaSampler mixingDensity componentDensity metaDensity
              mixingMeaning componentMeaning metaMeaning fwdSupport revSupport).reciprocal
            parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          (((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter)).semiproduct
            (pairQ.densityEstimate.witness.precomp (fun z => (parameter, z))
              (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    let pairP := MetaInferencePair.ofRAVI metaProposal latentType latentReference mixingSampler
      componentSampler metaSampler mixingDensity componentDensity metaDensity
      mixingMeaning componentMeaning metaMeaning fwdSupport revSupport
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideKLDraw pairP.reciprocal.exhibit pairQ.densityEstimate.exhibit),
      upperBoundExt
        (fun parameter => klEReal
          ((mixingMeaning.bind componentMeaning).kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  metaPair_aide_kl_upperBoundExt (mixingMeaning.bind componentMeaning) qMeaning refSigma
    (MetaInferencePair.ofRAVI metaProposal latentType latentReference mixingSampler
      componentSampler metaSampler mixingDensity componentDensity metaDensity
      mixingMeaning componentMeaning metaMeaning fwdSupport revSupport)
    pairQ pDenMeas qDenMeas hpDen hqDen qUnbiased integrableWhenPos

end SIRAndCSMCBounds

end RePPL.Inference.SMC.Bounds
