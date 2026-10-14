import RePPL.Ch.HigherOrder.Laws
import Problib.QuasiBorel.SFinite.Weight
import Trust.Claim

set_option autoImplicit false

/-! A probability law of finite nonnegative draws estimates a suspended law's
mass. The parameter space may retain functions and thunks. Means are extended
nonnegative, including zero and infinity. Scoring the draw preserves the unit
law and every continuation that receives only its unit result. -/

namespace RePPL.Ch.HigherOrder.Estimation

open Problib Problib.QuasiBorel Problib.Real

variable {X Y Z : QuasiBorel.Space SFinite.realSource} {Γ : Ctx} {g : Grade} {τ : Ty}

/-- Correctness at every parameter, with probability and finite draws enforced
by the estimator's carrier. Finite draws need not have a finite mean. -/
@[trust_claim] def EstimatesMass (μ : Hom X (SFinite.object Y))
    (e : Hom X (Probability.object (space .nnreal))) : Prop :=
  ∀ x, Measure.lintegral (e x).val.val ENNReal.finite = SFinite.mass Y (μ x)

/-- Discard the result while retaining the law's mass. -/
@[trust_claim] noncomputable def discardLaw (μ : Hom X (SFinite.object Y)) :
    Hom X (SFinite.object (space .unit)) :=
  Hom.comp (SFinite.map (Hom.constant Y (space .unit) ())) μ

@[trust_claim] def discard (p : Code Γ g τ) : Code Γ (Grade.join g .prob) .unit :=
  Phrase.bind p (Phrase.ret Phrase.unit)

@[trust_claim] theorem discard_interpretable {p : Code Γ g τ} (h : Interpretable p) :
    Interpretable (discard p) := ⟨h, trivial⟩

@[trust_claim] theorem discard_law {p : Code Γ g τ} (h : Interpretable p) :
    Hom.comp (Laws.embed (Grade.join g .prob) (space .unit))
      (interpret (discard p) (discard_interpretable h)) =
    discardLaw (Hom.comp (Laws.embed g (space τ)) (interpret p h)) := by
  apply Hom.ext
  intro input
  exact (interpret_bind_embed p (Phrase.ret Phrase.unit)
    (discard_interpretable h) input).trans rfl

private theorem unit_mass_ext (left right : SFinite.Law (space .unit))
    (same : SFinite.mass (space .unit) left = SFinite.mass (space .unit) right) :
    left = right := by
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  by_cases member : region ()
  · have equal : region = Measure.Set.univ := by
      apply Measure.Set.ext
      intro point
      cases point
      exact ⟨fun _ => trivial, fun _ => member⟩
    rw [equal]
    exact same
  · have equal : region = Measure.Set.empty := by
      apply Measure.Set.ext
      intro point
      cases point
      exact ⟨fun present => member present, False.elim⟩
    rw [equal, Measure.Measure.empty_apply, Measure.Measure.empty_apply]

private theorem discard_scaled (μ : Hom X (SFinite.object Y)) (x : X.Carrier) :
    discardLaw μ x = SFinite.scale (space .unit)
      (SFinite.mass Y (μ x), SFinite.pure (space .unit) ()) := by
  apply unit_mass_ext
  rw [SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]
  exact SFinite.mass_map _ _

/-- Unit's sole density value is the discarded law's mass, with no positivity
or finite-mass premise and no choice of version on a null point. -/
@[trust_claim] theorem discard_density_iff (μ : Hom X (SFinite.object Y)) (x : X.Carrier)
    (d : Unit → ENNReal) :
    Measure.Measure.IsDensity (discardLaw μ x).val
      (Measure.Measure.dirac (space .unit).toMeasurable ()) d ↔
    ∀ u, d u = SFinite.mass Y (μ x) := by
  have constant : d = fun _ => d () := funext fun point => by cases point; rfl
  constructor
  · intro density
    change _ = (Measure.Measure.dirac _ ()).withDensity d at density
    rw [constant, Measure.Measure.withDensity_const] at density
    have same := congrArg (fun law => law Measure.Set.univ) density
    rw [Measure.Measure.smul_apply_measurable _ _ (by exact (space .unit).toMeasurable.univ),
      Measure.Measure.dirac_apply_univ, ENNReal.mul_one] at same
    intro point
    cases point
    exact same.symm.trans (SFinite.mass_map _ _)
  · intro equal
    change _ = (Measure.Measure.dirac _ ()).withDensity d
    rw [funext equal, Measure.Measure.withDensity_const, discard_scaled,
      SFinite.scale_val, SFinite.pure_val]

@[trust_claim] theorem estimatesMass_exact {μ : Hom X (SFinite.object Y)}
    (a : Hom X (space .nnreal))
    (correct : ∀ x, ENNReal.finite (a x) = SFinite.mass Y (μ x)) :
    EstimatesMass μ (Hom.comp (Probability.unit (space .nnreal)) a) := by
  intro x
  change Measure.lintegral (Measure.Measure.dirac (space .nnreal).toMeasurable (a x))
    ENNReal.finite = _
  have measurable : Measure.ENNRealMeasurable (space .nnreal).toMeasurable ENNReal.finite :=
    SFinite.weight_measurable
      (Hom.ofMeasurable (Measure.Space.comap_map ENNReal.finite Measure.ennrealBorel))
  rw [Measure.lintegral_dirac _ _ measurable]
  exact correct x

/-- The estimate may enter a score: marginalizing its draw recovers discard. -/
@[trust_claim] theorem estimate_score {μ : Hom X (SFinite.object Y)}
    {e : Hom X (Probability.object (space .nnreal))} (correct : EstimatesMass μ e)
    (x : X.Carrier) :
    discardLaw μ x = SFinite.bind (SFinite.ofProbability (e x)) scoreValue := by
  apply unit_mass_ext
  rw [SFinite.mass_bind]
  have scored : (fun w => SFinite.mass (space .unit) (scoreValue w)) = ENNReal.finite :=
    funext fun w => (SFinite.mass_map _ _).trans (SFinite.mass_score _)
  rw [scored]
  exact (SFinite.mass_map _ _).trans (correct x).symm

/-- The continuation receives Unit, so the sampled weight is used only by score. -/
@[trust_claim] theorem estimate_score_continuation {μ : Hom X (SFinite.object Y)}
    {e : Hom X (Probability.object (space .nnreal))} (correct : EstimatesMass μ e)
    (k : Hom (space .unit) (SFinite.object Z)) (x : X.Carrier) :
    SFinite.bind (discardLaw μ x) k =
      SFinite.bind (SFinite.ofProbability (e x)) (Hom.comp (SFinite.extend k) scoreValue) := by
  rw [estimate_score correct x, SFinite.bind_assoc]

end RePPL.Ch.HigherOrder.Estimation
