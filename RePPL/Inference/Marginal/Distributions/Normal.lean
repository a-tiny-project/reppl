module
public import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Distributions.Normal.Absorption
public import RePPL.Inference.Marginal.Distributions.Normal.Family
public import RePPL.Inference.Marginal.Distributions.Normal.Belief

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Distributions.Normal.Family
open RePPL.Inference.Marginal.Distributions.Normal.Arithmetic (Point Scale times square evidenceVar updateVar)
open RePPL.Inference.Marginal.Distributions.Normal.Family (likelihood_weight_subst_at)
open _root_.RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)

local macro "item_goals" : tactic => `(tactic| (
  all_goals first
    | images_safe
    | exact RePPL.Inference.Marginal.Distributions.Normal.Family.normalDraw.call_safe _ (by safe)
    | exact Safe.bind (RePPL.Inference.Marginal.Distributions.Normal.Family.normalDraw.call_safe _ (by safe)) (by safe)
    | safe
    | read_meaning))

abbrev VObs : Ty := .product (.real .all) (.product (.real .positive) (.real .all))

@[reducible] ch def varianceLikelihood (row : ℝ × (ℝ>0 × ℝ)) (x : ℝ) ⊢ ℝ≥0 :=
  toNNReal (Distributions.Normal.VarianceLikelihood.likelihood row.1 (row.2.2 * x) row.2.1)

@[reducible] ch def varianceEvidence (row : ℝ × (ℝ>0 × ℝ)) (statistic : ℝ × ℝ>0) ⊢ ℝ≥0 :=
  toNNReal (Distributions.Normal.VarianceLikelihood.likelihood row.1 (row.2.2 * statistic.1)
    (row.2.1 + toNNReal (row.2.2 * row.2.2) * toNNReal statistic.2))

@[reducible] ch def varianceUpdate (row : ℝ × (ℝ>0 × ℝ)) (statistic : ℝ × ℝ>0) ⊢ ℝ × ℝ>0 :=
  ((toReal row.2.1 * statistic.1 + toReal statistic.2 * row.2.2 * row.1) /
      (row.2.1 + toNNReal (row.2.2 * row.2.2) * toNNReal statistic.2),
    (statistic.2 * row.2.1) /
      (row.2.1 + toNNReal (row.2.2 * row.2.2) * toNNReal statistic.2))

theorem varianceLikelihood_safe : Safe varianceLikelihood Measure.Set.univ := by safe

theorem varianceEvidence_safe : Safe varianceEvidence Measure.Set.univ := by safe

theorem varianceUpdate_safe : Safe varianceUpdate Measure.Set.univ := by safe

noncomputable def varianceCell : CellFamily Stat (.real .all) VObs where
  draw := gaussian
  likelihood := varianceLikelihood
  weight := varianceEvidence
  move := varianceUpdate
  drawSafe := gaussian_safe
  likelihoodSafe := varianceLikelihood_safe
  weightSafe := varianceEvidence_safe
  moveSafe := varianceUpdate_safe

theorem varianceCell_drawLaw : varianceCell.drawLaw = Inference.Marginal.Distributions.Normal.Belief.belief := rfl

theorem varianceCell_reads (row : (space VObs).Carrier) (latent : (space (.real .all)).Carrier) :
    varianceCell.likelihoodAt row latent =
      Real.ENNReal.finite (Analysis.Gaussian.density (times row.2.2 latent).val
        row.2.1.val row.1.val) := by
  show Real.ENNReal.finite (Safe.Meaning.meaning varianceLikelihood varianceLikelihood_safe
    (latent, row, ())) = _
  refine (congrArg Real.ENNReal.finite (likelihood_weight_subst_at _ ?images _ _)).trans ?_
  all_goals item_goals

theorem varianceCell_weighs (row : (space VObs).Carrier) (statistic : (space Stat).Carrier) :
    varianceCell.weightAt row statistic = evidenceVar row.2.2 row.2.1 row.1 statistic := by
  show Real.ENNReal.finite (Safe.Meaning.meaning varianceEvidence varianceEvidence_safe
    (statistic, row, ())) = _
  refine (congrArg Real.ENNReal.finite (likelihood_weight_subst_at _ ?images _ _)).trans ?_
  all_goals item_goals

theorem varianceCell_moves (row : (space VObs).Carrier) (statistic : (space Stat).Carrier) :
    varianceCell.moveAt row statistic = updateVar row.2.2 row.2.1 row.1 statistic := by
  show Safe.Meaning.meaning varianceUpdate varianceUpdate_safe (statistic, row, ()) = _
  read_meaning

/-- Certifies the exact scalar Normal-Normal conjugate Bayes update: observing a
linear Gaussian measurement scales the total mass by the exact predictive
Gaussian density and updates the latent mean and variance analytically.

Discharges `CellFamily.Absorbs` for the scalar Normal belief family
`varianceCell`. -/
theorem varianceCell_absorbs : varianceCell.Absorbs := by
  intro statistic row
  rw [varianceCell_weighs, varianceCell_moves, varianceCell_drawLaw]
  exact Inference.Marginal.Distributions.Normal.Absorption.leaf_scores_var row.2.2 row.2.1 row.1 _ (varianceCell_reads row) statistic

end RePPL.Inference.Marginal.Distributions.Normal
