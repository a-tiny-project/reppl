module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Safe.Rules
public import Probability.QuasiBorel.SFinite.Weight
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! A probability law of finite nonnegative draws estimates a suspended law's
mass. The parameter space may retain functions and thunks. Means are extended
nonnegative, including zero and infinity. Scoring the draw preserves the unit
law and every continuation that receives only its unit result. -/

namespace RePPL.Inference.Weighted.Estimation.Mass

open RePPL.Ch
open Probability Probability.QuasiBorel Probability.Real

variable {X Y Z : QuasiBorel.Space SFinite.realSource} {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade}
  {τ : Syntax.Type.Ty}

/-- Correctness at every parameter, with probability and finite draws enforced
by the estimator's carrier. Finite draws need not have a finite mean. -/
@[trust_claim] def EstimatesMass (μ : Hom X (SFinite.object Y))
    (e : Hom X (Probability.object (Meaning.Space.Types.space (.real .nonneg)))) : Prop :=
  ∀ x, Measure.lintegral (e x).val.val ENNReal.finite = SFinite.mass Y (μ x)

/-- Discard the result while retaining the law's mass. -/
@[trust_claim] noncomputable def discardLaw (μ : Hom X (SFinite.object Y)) :
    Hom X (SFinite.object (Meaning.Space.Types.space .unit)) :=
  Hom.comp (SFinite.map (Hom.constant Y (Meaning.Space.Types.space .unit) ())) μ

@[trust_claim] def discard (p : Syntax.Core.Code Γ g τ) :
    Syntax.Core.Code Γ (Syntax.Type.Grade.join g .prob) .unit :=
  ch% do
    let discarded ← p
    return ()

end RePPL.Inference.Weighted.Estimation.Mass

namespace RePPL.Inference.Weighted.Estimation.Mass

open RePPL.Ch
open Probability Probability.QuasiBorel Estimation.Mass

variable {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade} {τ : Syntax.Type.Ty}

/-- Discarding a result keeps it safe on its region. -/
@[trust_claim] theorem discard_safe_on {p : Syntax.Core.Code Γ g τ} {region : Meaning.Safe.Region Γ}
    (h : Meaning.Safe p region) : Meaning.Safe (discard p) region :=
  Meaning.Safe.Meaning.bind_safe p (Syntax.Core.Phrase.ret Syntax.Core.Phrase.unit) h
    (Meaning.Safe.ret Meaning.Safe.unit)

/-- A discarded law keeps the regional meaning's mass, through the bind law. -/
@[trust_claim] theorem discard_law_on {p : Syntax.Core.Code Γ g τ} {region : Meaning.Safe.Region Γ}
    (h : Meaning.Safe p region) :
    Hom.comp
        (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join g .prob)
          (Meaning.Space.Types.space .unit))
        (Meaning.Safe.meaningOn (discard p) region (discard_safe_on h)) =
      discardLaw (Hom.comp (Meaning.Space.Monad.Laws.embed g (Meaning.Space.Types.space τ))
        (Meaning.Safe.meaningOn p region h)) :=
  Hom.ext fun point =>
    (Meaning.Safe.Meaning.bind_embed p (Syntax.Core.Phrase.ret Syntax.Core.Phrase.unit)
        (discard_safe_on h) h (Meaning.Safe.ret Meaning.Safe.unit) point).trans
      (by rw [Meaning.Safe.Meaning.ret_eq]; rfl)

/-- Discarding a result safe everywhere is safe everywhere. -/
@[trust_claim] theorem discard_safe {p : Syntax.Core.Code Γ g τ}
    (h : Meaning.Safe p Measure.Set.univ) : Meaning.Safe (discard p) Measure.Set.univ :=
  discard_safe_on h

/-- A discarded law keeps the global meaning's mass. -/
@[trust_claim] theorem discard_law {p : Syntax.Core.Code Γ g τ}
    (h : Meaning.Safe p Measure.Set.univ) :
    Hom.comp
        (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join g .prob)
          (Meaning.Space.Types.space .unit))
        (Meaning.Safe.Meaning.meaning (discard p) (discard_safe h)) =
      discardLaw (Hom.comp (Meaning.Space.Monad.Laws.embed g (Meaning.Space.Types.space τ))
        (Meaning.Safe.Meaning.meaning p h)) := Hom.ext fun input => by
  rw [Meaning.Safe.Meaning.meaning_eq_comp, Meaning.Safe.Meaning.meaning_eq_comp]
  exact congrArg (fun law => Hom.toFun law (Meaning.Safe.Region.everywhere Γ input))
    (discard_law_on h)

end RePPL.Inference.Weighted.Estimation.Mass

namespace RePPL.Inference.Weighted.Estimation.Mass

open RePPL.Ch
open Probability Probability.QuasiBorel Probability.Real

variable {X Y Z : QuasiBorel.Space SFinite.realSource}

private theorem unit_mass_ext (left right : SFinite.Law (Meaning.Space.Types.space .unit))
    (same : SFinite.mass (Meaning.Space.Types.space .unit) left =
      SFinite.mass (Meaning.Space.Types.space .unit) right) : left = right := by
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
    discardLaw μ x =
      SFinite.scale (Meaning.Space.Types.space .unit)
        (SFinite.mass Y (μ x), SFinite.pure (Meaning.Space.Types.space .unit) ()) := by
  apply unit_mass_ext
  rw [SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]
  exact SFinite.mass_map _ _

/-- Unit's sole density value is the discarded law's mass, with no positivity
or finite-mass premise and no choice of version on a null point. -/
@[trust_claim] theorem discard_density_iff (μ : Hom X (SFinite.object Y)) (x : X.Carrier)
    (d : Unit → ENNReal) :
    Measure.Measure.IsDensity (discardLaw μ x).val
        (Measure.Measure.dirac (Meaning.Space.Types.space .unit).toMeasurable ()) d ↔
      ∀ u, d u = SFinite.mass Y (μ x) := by
  have constant : d = fun _ => d () := funext fun point => by cases point; rfl
  constructor
  · intro density
    change _ = (Measure.Measure.dirac _ ()).withDensity d at density
    rw [constant, Measure.Measure.withDensity_const] at density
    have same := congrArg (fun law => law Measure.Set.univ) density
    rw [Measure.Measure.smul_apply_measurable _ _
        (by exact (Meaning.Space.Types.space .unit).toMeasurable.univ),
      Measure.Measure.dirac_apply_univ, ENNReal.mul_one] at same
    intro point
    cases point
    exact same.symm.trans (SFinite.mass_map _ _)
  · intro equal
    change _ = (Measure.Measure.dirac _ ()).withDensity d
    rw [funext equal, Measure.Measure.withDensity_const, discard_scaled, SFinite.scale_val,
      SFinite.pure_val]

@[trust_claim] theorem estimatesMass_exact {μ : Hom X (SFinite.object Y)}
    (a : Hom X (Meaning.Space.Types.space (.real .nonneg)))
    (correct : ∀ x, ENNReal.finite (a x) = SFinite.mass Y (μ x)) :
    EstimatesMass μ
      (Hom.comp (Probability.unit (Meaning.Space.Types.space (.real .nonneg))) a) := by
  intro x
  change Measure.lintegral (Measure.Measure.dirac (Meaning.Space.Types.space (.real .nonneg)).toMeasurable (a x))
    ENNReal.finite = _
  have measurable : Measure.ENNRealMeasurable
      (Meaning.Space.Types.space (.real .nonneg)).toMeasurable ENNReal.finite :=
    SFinite.weight_measurable (Hom.ofMeasurable (Measure.MeasurableMap.comp
      (Probability.Measure.Real.finite_measurable) (Probability.Measure.MeasurableMap.identity _)))
  rw [Measure.lintegral_dirac _ _ measurable]
  exact correct x

/-- The estimate may enter a score: marginalizing its draw recovers discard. -/
@[trust_claim] theorem estimate_score {μ : Hom X (SFinite.object Y)}
    {e : Hom X (Probability.object (Meaning.Space.Types.space (.real .nonneg)))}
    (correct : EstimatesMass μ e) (x : X.Carrier) :
    discardLaw μ x =
      SFinite.bind (SFinite.ofProbability (e x)) Meaning.Space.Primitive.scoreValue := by
  apply unit_mass_ext
  rw [SFinite.mass_bind]
  have scored : (fun w =>
        SFinite.mass (Meaning.Space.Types.space .unit) (Meaning.Space.Primitive.scoreValue w)) =
      ENNReal.finite := funext fun w => (SFinite.mass_map _ _).trans (SFinite.mass_score _)
  rw [scored]
  exact (SFinite.mass_map _ _).trans (correct x).symm

/-- The continuation receives Unit, so the sampled weight is used only by score. -/
@[trust_claim] theorem estimate_score_continuation {μ : Hom X (SFinite.object Y)}
    {e : Hom X (Probability.object (Meaning.Space.Types.space (.real .nonneg)))}
    (correct : EstimatesMass μ e) (k : Hom (Meaning.Space.Types.space .unit) (SFinite.object Z))
    (x : X.Carrier) :
    SFinite.bind (discardLaw μ x) k =
      SFinite.bind (SFinite.ofProbability (e x))
        (Hom.comp (SFinite.extend k) Meaning.Space.Primitive.scoreValue) := by
  rw [estimate_score correct x, SFinite.bind_assoc]

end RePPL.Inference.Weighted.Estimation.Mass
