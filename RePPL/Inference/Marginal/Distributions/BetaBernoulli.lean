module

public import RePPL.Inference.Marginal.Family
import RePPL.Ch.Meaning.Safe.Reading
public import RePPL.Inference.Density.Distributions.Beta
public import Probability.Analysis.Beta.Conjugate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.BetaBernoulli

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Distributions.Beta.Code (beta)

abbrev Shapes : Ty := .product (.real .positive) (.real .positive)

@[reducible] ch def coinDraw (shapes : ℝ>0 × ℝ>0) ⊢ Prob 𝕀 := beta shapes.1 shapes.2

@[reducible] ch def coinLikelihood (heads : 𝔹) (bias : 𝕀) ⊢ ℝ≥0 :=
  if heads then toNNReal (toReal bias) else toNNReal (1 - toReal bias)

@[reducible] ch def coinEvidence (heads : 𝔹) (shapes : ℝ>0 × ℝ>0) ⊢ ℝ≥0 :=
  if heads then toNNReal (toReal (shapes.1 / (shapes.1 + shapes.2)))
  else toNNReal (toReal (shapes.2 / (shapes.1 + shapes.2)))

@[reducible] ch def coinUpdate (heads : 𝔹) (shapes : ℝ>0 × ℝ>0) ⊢ ℝ>0 × ℝ>0 :=
  if heads then (shapes.1 + 1, shapes.2) else (shapes.1, shapes.2 + 1)

theorem coinDraw_safe : Safe coinDraw Measure.Set.univ :=
  Safe.subst _ _ (by images_safe) RePPL.Distributions.Beta.Law.beta_safe
theorem coinLikelihood_safe : Safe coinLikelihood Measure.Set.univ := by safe
theorem coinEvidence_safe : Safe coinEvidence Measure.Set.univ := by safe
theorem coinUpdate_safe : Safe coinUpdate Measure.Set.univ := by safe

noncomputable def coinCell : CellFamily Shapes (.real .unitInterval) .bool where
  draw := coinDraw
  likelihood := coinLikelihood
  weight := coinEvidence
  move := coinUpdate
  drawSafe := coinDraw_safe
  likelihoodSafe := coinLikelihood_safe
  weightSafe := coinEvidence_safe
  moveSafe := coinUpdate_safe

open Ch.Meaning.FirstOrder.Values in

theorem coinDraw_reading (shapes : (space Shapes).Carrier) :
    lawMeasure .sfin (.real .unitInterval) (coinCell.drawLaw shapes) =
      (Analysis.Beta.law shapes.1.val shapes.2.val).comap
        RePPL.Distributions.Beta.Code.unitInclusion :=
  (coinCell.drawLaw_reading
      (⟨RePPL.Distributions.Beta.Law.beta_safe⟩ : Safe.FirstOrder.FirstOrderInterpretation
        RePPL.Distributions.Beta.Code.betaEnvironment (.real .unitInterval) beta)
      (fun shapes => (shapes.2, (shapes.1, ())))
      (fun shapes => Safe.Meaning.subst_at beta RePPL.Distributions.Beta.Law.beta_safe _
        (by images_safe) coinDraw_safe (shapes, ()) _ fun boundVar => by
          var_cases boundVar using read_meaning)
      shapes).trans (RePPL.Distributions.Beta.Law.beta_kernel_raw _ _ _)

open Ch.Meaning.FirstOrder.Values Probability.Measure Probability.Real.Construction.Dedekind in

/-- Certifies the exact Beta-Bernoulli conjugate Bayes update: observing a coin
flip under a `Beta(a, b)` prior scores by the exact predictive probability
`a / (a + b)` for heads or `b / (a + b)` for tails, and increments the
corresponding pseudo-count to `Beta(a + 1, b)` or `Beta(a, b + 1)`.

Discharges `CellFamily.Absorbs` for the Beta-Bernoulli belief family `coinCell`. -/
theorem coinCell_absorbs : coinCell.Absorbs :=
  coinCell.absorbs_of_reading (.real .unitInterval) coinDraw_reading fun shapes heads => by
    cases heads with
    | true =>
      have reads : (fun entry => coinCell.likelihoodAt true
            (Space.Comparison.ofAtomic (.real .unitInterval) entry)) =
          fun entry => Real.ENNReal.ofReal (RePPL.Distributions.Beta.Code.unitInclusion.function entry) :=
        funext fun entry => by
          show Real.ENNReal.finite (Safe.Meaning.meaning coinLikelihood coinLikelihood_safe
            (Space.Comparison.ofAtomic (.real .unitInterval) entry, true, ())) = _
          read_meaning
      have weighs : coinCell.weightAt true shapes =
          Real.ENNReal.ofReal (div shapes.1.val (add shapes.1.val shapes.2.val)) := by
        show Real.ENNReal.finite (Safe.Meaning.meaning coinEvidence coinEvidence_safe
          (shapes, true, ())) = _
        read_meaning
      have first : (coinCell.moveAt true shapes).1.val = add shapes.1.val one := by
        show (Safe.Meaning.meaning coinUpdate coinUpdate_safe (shapes, true, ())).1.val = _
        read_meaning
      have second : (coinCell.moveAt true shapes).2.val = shapes.2.val := by
        show (Safe.Meaning.meaning coinUpdate coinUpdate_safe (shapes, true, ())).2.val = _
        read_meaning
      refine (congrArg (Measure.withDensity _) reads).trans ?_
      rw [← RePPL.Inference.Density.Distributions.Gamma.comap_withDensity (Analysis.Beta.law _ _)
          RePPL.Distributions.Beta.Code.unitInclusion (density := Real.ENNReal.ofReal)
          Probability.Measure.Real.ofReal_measurable,
        Analysis.Beta.law_withDensity_take shapes.1.property shapes.2.property,
        Measure.comap_smul, weighs, first, second]
    | false =>
      have reads : (fun entry => coinCell.likelihoodAt false
            (Space.Comparison.ofAtomic (.real .unitInterval) entry)) =
          fun entry => Real.ENNReal.ofReal
            (sub one (RePPL.Distributions.Beta.Code.unitInclusion.function entry)) :=
        funext fun entry => by
          show Real.ENNReal.finite (Safe.Meaning.meaning coinLikelihood coinLikelihood_safe
            (Space.Comparison.ofAtomic (.real .unitInterval) entry, false, ())) = _
          read_meaning
      have weighs : coinCell.weightAt false shapes =
          Real.ENNReal.ofReal (div shapes.2.val (add shapes.1.val shapes.2.val)) := by
        show Real.ENNReal.finite (Safe.Meaning.meaning coinEvidence coinEvidence_safe
          (shapes, false, ())) = _
        read_meaning
      have first : (coinCell.moveAt false shapes).1.val = shapes.1.val := by
        show (Safe.Meaning.meaning coinUpdate coinUpdate_safe (shapes, false, ())).1.val = _
        read_meaning
      have second : (coinCell.moveAt false shapes).2.val = add shapes.2.val one := by
        show (Safe.Meaning.meaning coinUpdate coinUpdate_safe (shapes, false, ())).2.val = _
        read_meaning
      refine (congrArg (Measure.withDensity _) reads).trans ?_
      rw [← RePPL.Inference.Density.Distributions.Gamma.comap_withDensity (Analysis.Beta.law _ _)
          RePPL.Distributions.Beta.Code.unitInclusion
          (density := fun value => Real.ENNReal.ofReal (sub one value))
          (by simpa only [Probability.Analysis.Beta.mixedPow_pass] using
            Probability.Analysis.Beta.mixedPow_measurable 0 1),
        Analysis.Beta.law_withDensity_pass shapes.1.property shapes.2.property,
        Measure.comap_smul, weighs, first, second]

end RePPL.Inference.Marginal.Distributions.BetaBernoulli
