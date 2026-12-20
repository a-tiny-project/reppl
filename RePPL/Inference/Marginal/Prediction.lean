module

public import RePPL.Inference.Marginal.Integral
public import RePPL.Inference.Marginal.Frame.Absorb
public import RePPL.Inference.Marginal.Frame.Tactic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Inference.Core Inference.Exact Exact.Encoded.Observable

variable {Γ Δ : Ctx} {A stat : Ty} {g : Grade}

theorem Frame.entryMass (frame : Frame Δ (A :: Γ)) (defined : frame.Defined)
    (state : (environment Δ).Carrier) :
    SFinite.mass _ ((frame.drawn defined).entry state) = ENNReal.one := by
  have whole := law_mass frame.readback (Law.readback_safe frame defined) state
  rw [Law.law_readback frame defined, mass_bind_unit] at whole
  exact whole

theorem Frame.Absorbs.mean {frame : Frame Δ (A :: Γ)} {test : Val [A] (.real .nonneg)}
    {weight : Val Δ (.real .nonneg)} {move : Val Δ stat}
    {after : Frame (stat :: Δ) (.unit :: A :: Γ)}
    (absorbs : frame.Absorbs (testIn test Γ) weight move after)
    (defined : frame.Defined) (pure : Pure test) (state : (environment Δ).Carrier) :
    ENNReal.finite (Safe.Meaning.meaning weight (absorbs.residualSafe defined) state) =
      Measure.lintegral (law frame.readback (Law.readback_safe frame defined) state).val
        (lawIntegrand test pure) := by
  have mass := congrArg (SFinite.mass _) (absorbs.entry defined state)
  rw [SFinite.mass_bind, SFinite.mass_scale, after.entryMass, ENNReal.mul_one] at mass
  rw [Law.law_readback frame defined]
  change _ = Measure.lintegral (SFinite.map (Space.first _ _) ((frame.drawn defined).entry state)).val _
  rw [SFinite.map_val, Measure.lintegral_map _ _ _ (lawIntegrand_measurable test pure)]
  refine mass.symm.trans ?_
  apply congrArg (Measure.lintegral _)
  funext input
  rw [kept_score _ _ absorbs.weightSafe, SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]
  have rename := Safe.Meaning.rename test (Safe.of_pure pure _)
    (testRenaming (ty := A) (context := Γ))
  exact congrArg ENNReal.finite (congrArg (fun f => f input) rename)

namespace Collapsed

variable {model : Code Γ g A} (collapsed : Collapsed model)
    {test : Val [A] (.real .nonneg)} {weight : Val (collapsed.result :: Γ) (.real .nonneg)}
    {move : Val (collapsed.result :: Γ) stat}
    {after : Frame (stat :: collapsed.result :: Γ) (.unit :: A :: Γ)}
    (absorbs : collapsed.after.Absorbs (testIn test Γ) weight move after)

theorem predictiveMean (defined : collapsed.after.Defined) (pure : Pure test)
    (state : (environment (collapsed.result :: Γ)).Carrier) :
    ENNReal.finite (Safe.Meaning.meaning weight (absorbs.residualSafe defined) state) =
      Measure.lintegral (Marginal.law collapsed.readback collapsed.readbackSafe state).val (lawIntegrand test pure) := by
  have eq : Marginal.law collapsed.after.readback (Law.readback_safe collapsed.after defined) =
      Marginal.law collapsed.readback collapsed.readbackSafe :=
    congrArg (Hom.comp (Space.Monad.Laws.embed .prob (space A)))
      (Safe.Meaning.meaning_congr _ _ collapsed.realizes.reads)
  rw [← eq]
  exact absorbs.mean defined pure state

/-- Integrate the test against the exit frame of a collapsed model. Any
existing observation rule for the frame can supply the predictive weight.
The new program keeps the residual and scores the weight. It needs neither
the updated statistic nor a sample from the conditional law. -/
@[api marginalization, macro_inline, trust_claim] def predict
    (pure : Pure test := by rfl)
    (defined : collapsed.after.Defined := by frame_defined) :
    ProgramRewrite (scoreResult model test) where
  val := scoreBy collapsed.residual weight
  property := Score.refines collapsed.sourceSafe pure collapsed.residualSafe
    collapsed.readbackSafe collapsed.law (absorbs.residualSafe defined)
    (collapsed.predictiveMean absorbs defined pure)

end Collapsed

end RePPL.Inference.Marginal.Frame
