module

public import RePPL.Distributions.Gamma.Direct
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Promote
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Boost

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Meaning
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

@[trust_claim] theorem boostDraw_eq :
    Code.boostDraw = .bind (Code.asDomain .positive Code.boostRemainder) (.lift Code.boostResult) :=
  rfl

@[trust_claim] theorem boostTail_eq : Code.boostTail = .promote (.bind Uniform Code.boostDraw) :=
  rfl

theorem boostRemainder_safe : Safe (Val.classify .positive Code.boostRemainder) Set.univ := by
  unfold Code.boostRemainder; safe

theorem boostResult_safe
    (scope : Safe.Region [.real .positive, .real .unitInterval, .real .positive, .unit,
      .real .positive, .real .positive]) : Safe (.lift Code.boostResult) scope := by
  unfold Code.boostResult; safe

@[trust_claim] theorem boostDraw_safe : Safe Code.boostDraw Set.univ := by
  rw [boostDraw_eq]
  exact Safe.Cast.bind_cast_safe (Val.classify .positive Code.boostRemainder)
    (.lift Code.boostResult) boostRemainder_safe (boostResult_safe _)

/-- The value used only for the mathematical endpoint extension. The runtime
source rejects `u = 1`; its agreement with this value is stated off that point. -/
noncomputable def boostPoint (shape rate point : base.Refined .positive) (draw : UnitInterval) :
    base.Refined .positive :=
  BinaryOp.eval base (.div (d := .positive) (e := .positive) rfl)
    (BinaryOp.eval base (.mul (d := .positive) (e := .positive) rfl) point
      (UnaryOp.eval base .exp
        ⟨div (Analysis.Logarithm.logIntegral (sub one draw.val)) shape.val, True.intro⟩))
    rate

private theorem remainder_positive (draw : UnitInterval) (away : draw ≠ unitOne) :
    lt zero (sub one draw.val) :=
  sub_positive_iff.mpr (Classical.byContradiction fun above =>
    away (Subtype.ext (le_antisymm draw.property.2 (not_lt_iff_le.mp above))))

/-- At every non-endpoint draw, the raw finish is exactly its positive return. -/
@[trust_claim] theorem boostDraw_apply
    (point : (Space.Types.environment
      [.real .unitInterval, .real .positive, .unit, .real .positive, .real .positive]).Carrier)
    (away : point.1 ≠ unitOne) :
    Safe.Meaning.meaning Code.boostDraw boostDraw_safe point =
      QuasiBorel.SFinite.pure _ (boostPoint point.2.2.2.2.1 point.2.2.2.1 point.2.1 point.1) := by
  have positive := remainder_positive point.1 away
  have cast := Safe.Cast.bind_cast_get (Val.classify .positive Code.boostRemainder)
    (.lift Code.boostResult) boostRemainder_safe (boostResult_safe _) ⟨point, trivial⟩
  have spelled : ∀ safe : Safe (Val.classify .positive (Val.sub (Val.rat .all ⟨1, rfl⟩)
        (Val.widen rfl (Val.var .head))) :
        Val [.real .unitInterval, .real .positive, .unit, .real .positive, .real .positive] (.sum .unit (.real .positive))) Set.univ,
      Safe.Meaning.meaning _ safe point = .inr ⟨sub one point.1.val, positive⟩ := by
    intro safe
    simp (disch := safe) only [meaning_simps]
    show base.classify .positive (sub (selection.ofRat 1) point.1.val) = _
    rw [ofRat_one, toPositive_of_positive positive]
  simp only [← Safe.meaningOn_eq_get] at cast
  rw [show Safe.meaningOn (Val.classify .positive Code.boostRemainder) Set.univ boostRemainder_safe
        ⟨point, trivial⟩ = .inr ⟨sub one point.1.val, positive⟩
      from (Safe.Meaning.meaning_apply _ _ _).symm.trans (spelled boostRemainder_safe)] at cast
  dsimp only at cast
  rw [Safe.Meaning.meaning_apply]
  refine cast.trans
    ((congrArg (fun law => Space.Monad.Laws.embed Grade.sfin _ law)
        ((Safe.Meaning.meaningOn_eq_meaning _ (boostResult_safe _) _ _).trans
          (Safe.Rules.lift_ret_apply _ (boostResult_safe _) (by safe) _))).trans
      ?_)
  simp (disch := safe) only [meaning_simps]
  rfl

/-- The raw boost has mass one away from the single Uniform-null endpoint. -/
@[trust_claim] theorem boostTail_safe : Safe Code.boostTail Set.univ := by
  rw [boostTail_eq]
  refine Safe.promote_bind_ae Uniform Code.boostDraw (Safe.prim _ Safe.argsNil) boostDraw_safe
    fun input => ?_
  exact (Safe.Promote.uniform_ae_ne input unitOne).mono fun draw away => by
    change QuasiBorel.SFinite.mass (Space.Types.space (.real .positive))
      (Safe.Meaning.meaning Code.boostDraw boostDraw_safe (draw, input)) = ENNReal.one
    rw [boostDraw_apply (draw, input) away]
    exact QuasiBorel.SFinite.mass_pure _

@[trust_claim] theorem boost_safe : Safe Code.boost Set.univ :=
  Safe.Meaning.bind_safe _ _ Direct.boostCall_safe boostTail_safe

/-- Both shape branches are safe at every typed parameter. -/
@[trust_claim] theorem body_safe : Safe Code.body Set.univ := by
  unfold Code.body
  exact Safe.sumCases
    (by unfold Code.boosted; safe) (Safe.safe_restrict _ (fun _ _ => trivial) Direct.direct_safe)
    (Safe.safe_restrict _ (fun _ _ => trivial) boost_safe)

/-- The canonical Gamma sampler is safe at every positive shape and rate. -/
@[trust_claim] theorem gamma_safe : Safe Code.gamma Set.univ := body_safe

end RePPL.Distributions.Gamma.Boost
