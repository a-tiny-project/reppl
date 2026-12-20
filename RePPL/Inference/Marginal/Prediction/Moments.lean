module

public import RePPL.Inference.Marginal.Prediction
public import RePPL.Inference.Marginal
public import RePPL.Inference.Weighted.Integration
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Collapsed

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Probability.Measure (lintegral)
open Inference.Core.Law Inference.Weighted Inference.Exact.Encoded.Observable

variable {Γ : Ctx} {A stat : Ty} {g : Grade} {model : Code Γ g A}

@[trust_claim] theorem predictMoments (collapsed : Collapsed model)
    {readback : Code (collapsed.result :: Γ) .prob A}
    (refines : Rewrite.LawRefines collapsed.readback readback)
    {X : QSpace} {encode : Hom X (environment Γ)}
    (residual : LawAnswer (Exact.Law.weightedSamplerAt encode collapsed.result) collapsed.residual)
    (x : X.Carrier)
    {test : Val [A] (.real .nonneg)} {weight : Val (collapsed.result :: Γ) (.real .nonneg)}
    {move : Val (collapsed.result :: Γ) stat}
    {after : Frame (stat :: collapsed.result :: Γ) (.unit :: A :: Γ)}
    (absorbs : collapsed.after.Absorbs (testIn test Γ) weight move after)
    (pure : Pure test := by rfl) (defined : collapsed.after.Defined := by frame_defined) :
    let averaged := (samplingLaw (Weighted.Law.bindAt residual
      (Weighted.Law.scoreAt (absorbs.residualSafe defined))) (encode x)).val
    let original := (samplingLaw (collapsed.weightedWith refines residual) (encode x)).val
    let score := SFinite.laneTest (lawTest test pure)
    lintegral averaged (fun draw => ENNReal.finite draw.2) = lintegral original score ∧
    ENNReal.le (lintegral averaged (fun draw => ENNReal.mul (.finite draw.2) (.finite draw.2)))
      (lintegral original (fun draw => ENNReal.mul (score draw) (score draw))) := by
  let read := collapsed.readbackAt refines (encode := Weighted.Law.extendEncoding collapsed.result encode)
  rw [← samplingLaw_congr (Weighted.Law.bindAt residual read) (collapsed.weightedWith refines residual) rfl]
  refine integrateMoments residual read (absorbs.residualSafe defined) (lawTest test pure) x fun state => ?_
  rw [read.target_of (lawDenotation _ collapsed.readbackSafe)]
  exact collapsed.predictiveMean absorbs defined pure (state, encode x)

end RePPL.Inference.Marginal.Frame.Collapsed
