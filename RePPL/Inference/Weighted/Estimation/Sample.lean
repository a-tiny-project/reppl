module

public import RePPL.Inference.Weighted.Estimation.Mass
public import Probability.QuasiBorel.SFinite.Probability.Monad
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! Sampling a draw and estimating the continuation at the sample estimates
the continuation's integral against the draw. The rule holds in any context,
so a coupled draw uses it at its joint law and a shared draw at the diagonal
family. -/

namespace RePPL.Inference.Weighted.Estimation.Sample

open RePPL.Ch
open Probability Probability.QuasiBorel Probability.Real

variable {X Y Z : QuasiBorel.Space SFinite.realSource}

/-- An estimator's mean is the mass of scoring its draws. -/
@[trust_claim] theorem mean_eq_mass
    (law : Probability.Law (Meaning.Space.Types.space (.real .nonneg))) :
    Measure.lintegral law.val.val ENNReal.finite =
      SFinite.mass (Meaning.Space.Types.space .unit)
        (SFinite.bind (SFinite.ofProbability law) Meaning.Space.Primitive.scoreValue) := by
  rw [SFinite.mass_bind]
  exact congrArg (Measure.lintegral _)
    (funext fun weight => ((SFinite.mass_map _ _).trans (SFinite.mass_score _)).symm)

/-- SAMPLE: draw from `p`, then run the continuation's estimator at the draw.
Its mean is the mass of the continuation integrated against `p`. -/
@[trust_claim] theorem estimatesMass_bindContext {p : Hom X (Probability.object Y)}
    {μ : Hom (QuasiBorel.Space.product X Y) (SFinite.object Z)}
    {e : Hom (QuasiBorel.Space.product X Y)
      (Probability.object (Meaning.Space.Types.space (.real .nonneg)))}
    (correct : Mass.EstimatesMass μ e) :
    Mass.EstimatesMass (SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom Y) p) μ)
      (Probability.bindContext p e) := by
  intro x
  rw [mean_eq_mass, Probability.bindContext_apply, SFinite.bindContext_apply,
    SFinite.ofProbability_bind, SFinite.bind_assoc, SFinite.mass_bind, SFinite.mass_bind]
  exact congrArg (Measure.lintegral _)
    (funext fun y => (mean_eq_mass (e (x, y))).symm.trans (correct (x, y)))

end RePPL.Inference.Weighted.Estimation.Sample
