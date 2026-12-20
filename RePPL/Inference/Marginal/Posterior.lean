module
meta import Trust.Claim

public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Weighted.Answer

@[expose] public section

set_option autoImplicit false

/-! # Exact posterior factorization requests

`posteriorRequest` asks for a normalized probability law whose product with a
program's total mass equals the program's unnormalized law at every input.
`factorizedAnswers` packages a finite pure mass scalar and a probability code
satisfying that pointwise factorization into an exact total-mass `IntegralAnswer`
and a `posteriorRequest` `LawAnswer`. -/

namespace RePPL.Inference.Marginal

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning

/-- Request a posterior: a probability law the target's law is its own mass
times, at every input. On a zero-mass input the posterior is unconstrained. -/
noncomputable def posteriorRequest (context : Ctx) (result : Ty) :
    Inference.Core.Request (Inference.Core.Law.LawFamily (environment context) (space result)) :=
  Inference.Core.Request.request (Inference.Exact.Law.lawInterface context result) fun target posterior =>
    ∀ input,
      target input =
        SFinite.scale (space result) (SFinite.mass (space result) (target input), posterior input)

/-- A pure mass scalar and a probability code whose product is the source's law
at every input deliver both its exact total mass and its posterior. -/
@[trust_claim] noncomputable def factorizedAnswers
    {context : Ctx} {grade : Grade} {result : Ty} {source : Code context grade result}
    (sourceSafe : Safe source Measure.Set.univ)
    (massValue : Inference.Exact.Law.Continuous.Law.Scalar context)
    {posteriorCode : Code context .prob result} (posteriorSafe : Safe posteriorCode Measure.Set.univ)
    (scored : ∀ input,
      Laws.embed grade (space result) (meaning source sourceSafe input) =
        SFinite.scale (space result)
          (Real.ENNReal.finite (massValue.eval input),
            Laws.embed .prob (space result) (meaning posteriorCode posteriorSafe input))) :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer (Hom.identity _) source
        (fun _ => Real.ENNReal.one) ×
      Inference.Core.Law.LawAnswer (posteriorRequest context result) source :=
  have massAt : ∀ input,
      SFinite.mass (space result)
          (Laws.embed grade (space result) (meaning source sourceSafe input)) =
        Real.ENNReal.finite (massValue.eval input) := fun input => by
    rw [scored input, SFinite.mass_scale, SFinite.mass_apply]
    exact congrArg (Real.ENNReal.mul _) (SFinite.ofProbability_univ _) |>.trans
      (Real.ENNReal.mul_one _)
  (Inference.Exact.Law.Continuous.Law.integralAnswer source sourceSafe
      (fun input =>
        (Inference.Exact.Law.Continuous.Law.integral_one
            (Hom.comp (Laws.embed grade (space result)) (meaning source sourceSafe)) input).trans
          (massAt input))
      ⟨massValue, fun _ => rfl⟩,
    { exhibit := posteriorCode
      holds :=
        ⟨Hom.comp (Laws.embed grade (space result)) (meaning source sourceSafe),
          Hom.comp (Laws.embed .prob (space result)) (meaning posteriorCode posteriorSafe),
          Inference.Core.Law.lawDenotation _ sourceSafe,
          fun input =>
            (scored input).trans (congrArg
              (fun weight =>
                SFinite.scale (space result)
                  (weight, Laws.embed .prob (space result) (meaning posteriorCode posteriorSafe input)))
              (massAt input).symm),
          ⟨posteriorSafe, rfl⟩⟩ })

/-- A certified two-stage collapsed posterior consumer separating the sufficient-statistic
residual weighted sampler (run once to obtain `(stat, weight)`) from the normalized
conditional posterior readback sampler (run arbitrarily many times given `stat`). -/
structure FactoredCollapsed {context : Ctx} {grade : Grade} {result : Ty}
    {X : Inference.Core.Law.QSpace} (encode : Hom X (environment context))
    (source : Code context grade result) where
  /-- Sufficient-statistic carrier type produced by the collapsed residual pass. -/
  statTy : Ty
  /-- Weighted sampler executing the collapsed residual once to yield `(stat, weight)`. -/
  residualSampler : Code context .prob (.product statTy (.real .nonneg))
  /-- Normalized conditional posterior sampler drawing from `result` given `stat`. -/
  conditionalDraw : Code (statTy :: context) .prob result
  /-- Global safety of the source program. -/
  sourceSafe : Safe source Measure.Set.univ
  /-- Global safety of the sufficient-statistic weighted sampler. -/
  residualSafe : Safe residualSampler Measure.Set.univ
  /-- Global safety of the conditional posterior draw. -/
  conditionalSafe : Safe conditionalDraw Measure.Set.univ
  /-- Weighting `(stat, weight) ← residualSampler` then drawing from `conditionalDraw`
  recovers `source`'s exact unnormalized measure law at every encoded parameter. -/
  proper : ∀ x,
    SFinite.bind (SFinite.ofProbability (meaning residualSampler residualSafe (encode x)))
        (Hom.comp (SFinite.scale (space result))
          (Space.pair
            (Hom.comp finiteWeight (Space.second (space statTy) (space (.real .nonneg))))
            (Hom.comp (Laws.embed .prob (space result))
              (Hom.comp (meaning conditionalDraw conditionalSafe)
                (Space.pair (Space.first (space statTy) (space (.real .nonneg)))
                  (Hom.constant _ (environment context) (encode x))))))) =
      Laws.embed grade (space result) (meaning source sourceSafe (encode x))

/-- Expected weight of `factored.residualSampler` equals the source program's exact total mass. -/
theorem FactoredCollapsed.mass_eq {context : Ctx} {grade : Grade} {result : Ty}
    {X : Inference.Core.Law.QSpace} {encode : Hom X (environment context)}
    {source : Code context grade result}
    (factored : FactoredCollapsed encode source) (x : X.Carrier) :
    SFinite.mass (space result)
        (Laws.embed grade (space result) (meaning source factored.sourceSafe (encode x))) =
      SFinite.mass (space factored.statTy)
        (SFinite.bind
          (SFinite.ofProbability (meaning factored.residualSampler factored.residualSafe (encode x)))
          (SFinite.weightedLane (space factored.statTy))) := by
  rw [← factored.proper x]
  have hMass : ∀ (p : (space (.product factored.statTy (.real .nonneg))).Carrier),
      SFinite.mass (space result)
        (SFinite.scale (space result)
          (finiteWeight p.2,
            Laws.embed .prob (space result)
              (meaning factored.conditionalDraw factored.conditionalSafe (p.1, encode x)))) =
      SFinite.mass (space factored.statTy)
        (SFinite.weightedLane (space factored.statTy) p) := by
    intro ⟨stat, weight⟩
    rw [SFinite.mass_scale, SFinite.mass_apply]
    have hProb : (Laws.embed .prob (space result)
        (meaning factored.conditionalDraw factored.conditionalSafe (stat, encode x))).val
        Measure.Set.univ = Real.ENNReal.one :=
      SFinite.ofProbability_univ _
    rw [hProb, Real.ENNReal.mul_one]
    change _ = SFinite.mass (space factored.statTy)
      (SFinite.scale (space factored.statTy) (finiteWeight weight, SFinite.pure _ stat))
    rw [SFinite.mass_scale, SFinite.mass_pure, Real.ENNReal.mul_one]
  exact (SFinite.mass_bind _ _).trans
    ((Probability.Measure.lintegral_congr _ fun p => hMass p).trans
      (SFinite.mass_bind _ _).symm)

/-- Factors a `Collapsed source` witness and a weighted sampler for its `residual`
into a two-stage `FactoredCollapsed` consumer (run `residualSampler` once to get
`(sufficientStats, weight)`, then run `conditionalDraw` arbitrarily many times). -/
@[api marginalization, macro_inline] def Frame.Collapsed.factoredAt
    {context : Ctx} {grade : Grade} {result : Ty} {source : Code context grade result}
    (collapsed : Frame.Collapsed source)
    {X : Inference.Core.Law.QSpace} {encode : Hom X (environment context)}
    (residual : Inference.Core.Law.LawAnswer
      (Inference.Exact.Law.weightedSamplerAt encode collapsed.exhibit.result)
      collapsed.exhibit.residual) :
    FactoredCollapsed encode source where
  statTy := collapsed.exhibit.result
  residualSampler := residual.exhibit
  conditionalDraw := collapsed.exhibit.readback
  sourceSafe := collapsed.sourceSafe
  residualSafe := by
    obtain ⟨_, _, _, _, resSafe, _⟩ := residual.holds
    exact resSafe
  conditionalSafe := collapsed.readbackSafe
  proper := by
    obtain ⟨_, _, resDenotes, resSat, resSafe, resReal⟩ := residual.holds
    obtain ⟨_, rfl⟩ := resDenotes
    intro x
    have resWeighted :
        SFinite.bind (SFinite.ofProbability (meaning residual.exhibit resSafe (encode x)))
            (SFinite.weightedLane (space collapsed.exhibit.result)) =
          Marginal.law collapsed.exhibit.residual collapsed.residualSafe (encode x) := by
      have satX := resSat x
      rw [resReal] at satX
      exact satX
    have collapseEq :
        Marginal.law source collapsed.sourceSafe (encode x) =
          SFinite.bind (Marginal.law collapsed.exhibit.residual collapsed.residualSafe (encode x))
            (Hom.comp (Marginal.law collapsed.exhibit.readback collapsed.readbackSafe)
              (Space.pair (Hom.identity _) (Hom.constant _ (environment context) (encode x)))) :=
      (collapsed.law (encode x)).trans
        (Marginal.law_bind collapsed.exhibit.residual collapsed.exhibit.readback
          collapsed.programSafe collapsed.residualSafe collapsed.readbackSafe (encode x))
    show _ = Marginal.law source collapsed.sourceSafe (encode x)
    rw [collapseEq, ← resWeighted, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun ⟨stat, weight⟩ => ?_
    show SFinite.scale (space result)
        (finiteWeight weight,
          Marginal.law collapsed.exhibit.readback collapsed.readbackSafe (stat, encode x)) =
      SFinite.bind (SFinite.scale (space collapsed.exhibit.result)
          (finiteWeight weight, SFinite.pure (space collapsed.exhibit.result) stat))
        (Hom.comp (Marginal.law collapsed.exhibit.readback collapsed.readbackSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ (environment context) (encode x))))
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    rfl

/-- Encoded surface entry point for `Frame.Collapsed.factoredAt`: delivers a
`FactoredCollapsed` separating the sufficient-statistic filter pass from conditional
posterior draws. -/
@[api marginalization, macro_inline] def Frame.Collapsed.factored
    {context : Ctx} {grade : Grade} {result : Ty} {source : Code context grade result}
    (collapsed : Frame.Collapsed source)
    {α : Type} {parameters : Probability.Measure.Space α}
    {inputs : Ch.Carrier.Space.FirstOrderContext context}
    {encoding : Inference.Exact.Encoded.Encoding parameters inputs}
    (residual : Inference.Weighted.Answer.Encoded.WeightedSamplerAnswer
      parameters inputs collapsed.exhibit.residual encoding) :
    FactoredCollapsed (Inference.Exact.Encoded.lawEncoding encoding.measurable) source :=
  collapsed.factoredAt residual

end RePPL.Inference.Marginal
