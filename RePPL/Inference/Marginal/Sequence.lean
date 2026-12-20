module

public import RePPL.Inference.Marginal.Family

@[expose] public section

/-! # A family absorbs a sequence of observations

A cell family that absorbs one observation absorbs any finite sequence: the
draw reweighted by the product of the observations' likelihoods is the product
of the predictive weights, each at the statistic the earlier observations
reached, times the draw at the statistic all of them reach. A
keyed table is the instance whose observations are key and observation pairs
(`CellTable.table`), so a run of residual pairs at keys is one draw at the
final table, scaled by its evidence. -/

set_option autoImplicit false

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- A density reweights a scaled law as it reweights the law. -/
theorem weight_scale {space : Space.{0, 0} SFinite.realSource} (density : Hom space SFinite.weightSpace)
    (factor : Real.ENNReal) (law : SFinite.Law space) :
    SFinite.weight density (SFinite.scale space (factor, law)) =
      SFinite.scale space (factor, SFinite.weight density law) := by
  have commuted := congrArg (fun kernel => kernel law)
    (SFinite.weight_comm density (Hom.constant space _ factor))
  rw [Hom.comp_apply, Hom.comp_apply] at commuted
  rw [SFinite.weight_const, SFinite.weight_const] at commuted
  exact commuted

namespace CellFamily

variable {stat value obs : Ty} (F : CellFamily stat value obs)

/-- The statistic a sequence of observations moves a statistic to. -/
noncomputable def movesAt : List (space obs).Carrier → (space stat).Carrier → (space stat).Carrier
  | [], statistic => statistic
  | observation :: rest, statistic => movesAt rest (F.moveAt observation statistic)

/-- The product of the predictive weights, each at the statistic the earlier
observations reached. -/
noncomputable def evidenceOver : List (space obs).Carrier → (space stat).Carrier → Real.ENNReal
  | [], _ => Real.ENNReal.one
  | observation :: rest, statistic =>
      Real.ENNReal.mul (F.weightAt observation statistic) (evidenceOver rest (F.moveAt observation statistic))

/-- The product of the observations' likelihoods at the latent. -/
noncomputable def likelihoodsAt : List (space obs).Carrier → Hom (space value) SFinite.weightSpace
  | [] => Hom.constant _ _ Real.ENNReal.one
  | observation :: rest => Hom.comp SFinite.weightMul (Space.pair (F.likelihoodAt observation) (likelihoodsAt rest))

/-- **A family absorbs a sequence.** -/
theorem absorbs_sequence (absorbs : F.Absorbs) :
    ∀ (observations : List (space obs).Carrier) (statistic : (space stat).Carrier),
      SFinite.weight (F.likelihoodsAt observations) (F.drawLaw statistic) =
        SFinite.scale _ (F.evidenceOver observations statistic, F.drawLaw (F.movesAt observations statistic))
  | [], statistic => by
      show SFinite.weight (Hom.constant _ _ Real.ENNReal.one) (F.drawLaw statistic) =
        SFinite.scale _ (Real.ENNReal.one, F.drawLaw statistic)
      exact SFinite.weight_const _ _
  | observation :: rest, statistic => by
      show SFinite.weight (Hom.comp SFinite.weightMul
          (Space.pair (F.likelihoodAt observation) (F.likelihoodsAt rest))) (F.drawLaw statistic) =
        SFinite.scale _ (Real.ENNReal.mul (F.weightAt observation statistic)
          (F.evidenceOver rest (F.moveAt observation statistic)),
          F.drawLaw (F.movesAt rest (F.moveAt observation statistic)))
      rw [← SFinite.weight_weight, absorbs statistic observation, weight_scale,
        absorbs_sequence absorbs rest _, SFinite.scale_scale]

theorem movesAt_perm
    (commute : ∀ left right start,
      F.moveAt left (F.moveAt right start) = F.moveAt right (F.moveAt left start))
    {xs ys : List (space obs).Carrier} (perm : xs.Perm ys) (start : (space stat).Carrier) :
    F.movesAt xs start = F.movesAt ys start := by
  induction perm generalizing start with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y tail => exact congrArg (F.movesAt tail) (commute x y start)
  | trans _ _ left right => exact (left start).trans (right start)

end CellFamily

end RePPL.Inference.Marginal
