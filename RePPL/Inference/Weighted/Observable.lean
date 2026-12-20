module

public import RePPL.Inference.Exact.Integral.Score
public import RePPL.Inference.Weighted.Request
public import Probability.Inference.SecondMoment.Mean
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Law
open Probability Probability.QuasiBorel
open Probability.Measure (lintegral)
open Probability.Real (ENNReal)
open Core.Law Exact Exact.Encoded.Observable

variable {Γ : Ctx} {A : Ty} {g : Grade} {model : Code Γ g A}
  {X : QSpace} {encode : Hom X (environment Γ)}

noncomputable def samplingLaw
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model) :
    LawFamily (environment Γ) (SFinite.Lane (space A)) :=
  sampler.witness

theorem samplingLaw_eq (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model)
    (safe : Safe sampler.exhibit Measure.Set.univ) :
    samplingLaw sampler = law sampler.exhibit safe := by
  obtain ⟨_, eq⟩ := sampler.realization
  exact eq

theorem samplingLaw_congr {h : Grade} {other : Code Γ h A}
    {Y : QSpace} {otherEncode : Hom Y (environment Γ)}
    (left : LawAnswer (Exact.Law.weightedSamplerAt encode A) model)
    (right : LawAnswer (Exact.Law.weightedSamplerAt otherEncode A) other)
    (same : left.exhibit = right.exhibit) : samplingLaw left = samplingLaw right := by
  obtain ⟨l, _⟩ := left.realization
  obtain ⟨r, _⟩ := right.realization
  rw [samplingLaw_eq left l, samplingLaw_eq right r]
  exact congrArg (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob (space (.product A (.real .nonneg)))))
    (Safe.Meaning.meaning_congr l r same)

theorem samplingLaw_probability
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model)
    (input : (environment Γ).Carrier) :
    Measure.Measure.IsProbability (samplingLaw sampler input).val := by
  obtain ⟨safe, _⟩ := sampler.realization
  rw [samplingLaw_eq sampler safe]
  exact SFinite.ofProbability_probability _

@[trust_claim] theorem expectedTest
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model)
    (test : Hom (space A) SFinite.weightSpace) (x : X.Carrier) :
    lintegral (samplingLaw sampler (encode x)).val (SFinite.laneTest test) =
      lintegral (sampler.target (encode x)).val test := by
  have proper : SFinite.bind (samplingLaw sampler (encode x)) (SFinite.weightedLane (space A)) =
      sampler.target (encode x) := sampler.satisfaction x
  rw [← proper, SFinite.bind_val, Measure.Measure.lintegral_bind _ _
    (SFinite.weight_measurable test)]
  apply congrArg (lintegral _)
  funext pair
  exact (SFinite.lintegral_weightedLane test pair).symm

@[trust_claim] theorem expectedWeight
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model) (x : X.Carrier) :
    lintegral (samplingLaw sampler (encode x)).val (fun draw => ENNReal.finite draw.2) =
      SFinite.mass (space A) (sampler.target (encode x)) := by
  have expected := expectedTest sampler (Hom.constant (space A) SFinite.weightSpace ENNReal.one) x
  refine Eq.trans ?_ (expected.trans (Exact.Law.Continuous.Law.integral_one _ _))
  apply congrArg (lintegral _)
  funext draw
  exact (ENNReal.mul_one (ENNReal.finite draw.2)).symm

variable {test : Val [A] (.real .nonneg)}

@[trust_claim] theorem expectedScore
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode .unit) (scoreResult model test))
    (modelSafe : Safe model Measure.Set.univ) (pure : Pure test) (x : X.Carrier) :
    lintegral (samplingLaw sampler (encode x)).val (fun draw => ENNReal.finite draw.2) =
      lintegral (law model modelSafe (encode x)).val (lawIntegrand test pure) := by
  have expected := expectedWeight sampler x
  rw [sampler.target_of (lawDenotation _ (Score.resultSafe modelSafe (Safe.of_pure pure _)))] at expected
  exact expected.trans (Score.resultMass modelSafe pure (encode x))

@[trust_claim] theorem conditionalSquare_le
    (sampler : LawAnswer (Exact.Law.weightedSamplerAt encode A) model)
    (test : Hom (space A) SFinite.weightSpace)
    (x : X.Carrier) (weight : ENNReal) :
    let value := ENNReal.mul weight (lintegral (sampler.target (encode x)).val test)
    let sample := fun draw => ENNReal.mul weight (SFinite.laneTest test draw)
    ENNReal.le (ENNReal.mul value value) (lintegral (samplingLaw sampler (encode x)).val
      (fun draw => ENNReal.mul (sample draw) (sample draw))) := by
  have measurable := SFinite.weight_measurable (SFinite.laneTest test)
  have jensen := Probability.Inference.square_lintegral_le
    (samplingLaw_probability sampler (encode x))
    ((Measure.ENNRealMeasurable.constant _ weight).mul measurable)
  rw [Measure.lintegral_smul _ weight measurable, expectedTest sampler] at jensen
  exact jensen

end RePPL.Inference.Weighted
