import RePPL.Ch.HigherOrder.Estimation.Mass
import Problib.QuasiBorel.SFinite.Probability.Monad
import Trust.Claim

set_option autoImplicit false

/-! Sampling a draw and estimating the continuation at the sample estimates
the continuation's integral against the draw. The rule holds in any context,
so a coupled draw uses it at its joint law and a shared draw at the diagonal
family. -/

namespace RePPL.Ch.HigherOrder.Estimation

open Problib Problib.QuasiBorel Problib.Real

variable {X Y Z : QuasiBorel.Space SFinite.realSource}

/-- An estimator's mean is the mass of scoring its draws. -/
@[trust_claim] theorem mean_eq_mass (law : Probability.Law (space .nnreal)) :
    Measure.lintegral law.val.val ENNReal.finite =
      SFinite.mass (space .unit) (SFinite.bind (SFinite.ofProbability law) scoreValue) := by
  rw [SFinite.mass_bind]
  exact congrArg (Measure.lintegral _) (funext fun weight =>
    ((SFinite.mass_map _ _).trans (SFinite.mass_score _)).symm)

/-- SAMPLE: draw from `p`, then run the continuation's estimator at the draw.
Its mean is the mass of the continuation integrated against `p`. -/
@[trust_claim] theorem estimatesMass_bindContext {p : Hom X (Probability.object Y)}
    {μ : Hom (QuasiBorel.Space.product X Y) (SFinite.object Z)}
    {e : Hom (QuasiBorel.Space.product X Y) (Probability.object (space .nnreal))}
    (correct : EstimatesMass μ e) :
    EstimatesMass (SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom Y) p) μ)
      (Probability.bindContext p e) := by
  intro x
  rw [mean_eq_mass, Probability.bindContext_apply, SFinite.bindContext_apply,
    SFinite.ofProbability_bind, SFinite.bind_assoc, SFinite.mass_bind, SFinite.mass_bind]
  exact congrArg (Measure.lintegral _) (funext fun y =>
    (mean_eq_mass (e (x, y))).symm.trans (correct (x, y)))

end RePPL.Ch.HigherOrder.Estimation
