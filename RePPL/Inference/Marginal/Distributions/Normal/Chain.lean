module
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Inference.Marginal.Distributions.Normal

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Chain

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Distributions.Normal.Family (Stat)
open RePPL.Inference.Marginal.Distributions.Normal (varianceCell varianceUpdate varianceUpdate_safe
  varianceCell_absorbs varianceCell_reads varianceCell_weighs varianceCell_moves VObs)
open RePPL.Inference.Marginal.Distributions.Normal.Arithmetic (times spreadVar evidenceVar)
open _root_.RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)

@[reducible] ch def normalStep (θ : ℝ × ℝ>0) (x : ℝ) ⊢ Prob ℝ :=
  gaussian (θ.1 * x, θ.2)

@[reducible] ch def normalGiven (given : ((ℝ × ℝ>0) × (ℝ>0 × ℝ)) × ℝ) ⊢ Prob ℝ :=
  gaussian (varianceUpdate (given.2, given.1.2) given.1.1)

@[reducible] ch def normalExtend (θ : ℝ × ℝ>0) (prior : ℝ × ℝ>0) ⊢
    (ℝ × ℝ>0) × ((ℝ × ℝ>0) × (ℝ>0 × ℝ)) :=
  ((θ.1 * prior.1, θ.2 + toNNReal (θ.1 * θ.1) * toNNReal prior.2), (prior, (θ.2, θ.1)))

theorem normalStep_safe : Safe normalStep Measure.Set.univ :=
  Inference.Marginal.Distributions.Normal.Family.normalDraw.call_safe _ (by safe)

theorem normalGiven_safe : Safe normalGiven Measure.Set.univ :=
  Inference.Marginal.Distributions.Normal.Family.normalDraw.call_safe _ (by safe)

theorem normalExtend_safe : Safe normalExtend Measure.Set.univ := by safe

noncomputable def normalChain :
    Chain varianceCell.toDrawFamily (.product (.real .all) (.real .positive)) (.real .all) where
  rootStat := Stat
  condStat := .product Stat (.product (.real .positive) (.real .all))
  root := varianceCell.toDrawFamily
  cond := ⟨normalGiven, normalGiven_safe⟩
  kernel := normalStep
  extend := normalExtend
  kernelSafe := normalStep_safe
  extendSafe := normalExtend_safe

noncomputable def rowAt (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    Hom (space (.real .all)) (space VObs) :=
  Space.pair (Hom.identity _) (Hom.constant _ _ (parameter.2, parameter.1))

noncomputable def childLikelihood (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    Hom (Space.product (space (.real .all)) (space (.real .all))) SFinite.weightSpace :=
  Hom.comp varianceCell.likelihoodJoint
    (Space.pair (Space.first _ _) (Hom.comp (rowAt parameter) (Space.second _ _)))

theorem extendAt_eq (statistic : (space Stat).Carrier)
    (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    normalChain.extendAt statistic parameter =
      ((times parameter.1 statistic.1, spreadVar parameter.1 parameter.2 statistic),
        (statistic, (parameter.2, parameter.1))) := by
  show Safe.Meaning.meaning normalExtend normalExtend_safe (statistic, parameter, ()) = _
  read_meaning

theorem kernelAt_eq (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    normalChain.kernelAt parameter = observeBy Inference.Marginal.Distributions.Normal.Belief.lebesgue (childLikelihood parameter) := by
  apply Hom.ext
  intro latent
  rw [observeBy_apply, Chain.kernelAt_apply]
  show law normalStep normalStep_safe (latent, parameter, ()) = _
  refine (Inference.Marginal.Distributions.Normal.Family.normalDraw.law_call _ (by images_safe) normalStep_safe _).trans ?_
  refine Inference.Marginal.Distributions.Normal.Belief.belief_density _ _ fun value => ?_
  refine (varianceCell_reads (value, (parameter.2, parameter.1)) latent).trans ?_
  read_meaning

theorem root_eq (statistic : (space Stat).Carrier)
    (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    normalChain.root.drawLaw (normalChain.extendAt statistic parameter).1 =
      SFinite.weight (Hom.comp (varianceCell.evidenceAt statistic) (rowAt parameter)) Inference.Marginal.Distributions.Normal.Belief.lebesgue := by
  rw [extendAt_eq]
  refine Inference.Marginal.Distributions.Normal.Belief.belief_density _ _ fun value => ?_
  exact varianceCell_weighs (value, (parameter.2, parameter.1)) statistic

theorem condAt_eq (statistic : (space Stat).Carrier)
    (parameter : (space (.product (.real .all) (.real .positive))).Carrier) :
    normalChain.condAt (normalChain.extendAt statistic parameter).2 =
      Hom.comp (varianceCell.posteriorAt statistic) (rowAt parameter) := by
  rw [extendAt_eq]
  apply Hom.ext
  intro child
  show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning normalGiven normalGiven_safe
    (((statistic, (parameter.2, parameter.1)), child), ())) =
      varianceCell.drawLaw (Safe.Meaning.meaning varianceUpdate varianceUpdate_safe
        (statistic, (child, (parameter.2, parameter.1)), ()))
  refine congrArg (Space.Monad.Laws.embed .prob _)
    ((Inference.Marginal.Distributions.Normal.Family.normalDraw.draw_subst _ (by images_safe) normalGiven_safe _).trans ?_)
  show _ = Safe.Meaning.meaning gaussian gaussian_safe (_, ())
  read_meaning

/-- Certifies exact forward-backward inversion of a scalar linear-Gaussian
Markov step: marginalizing out the parent state yields the child's exact
Gaussian marginal together with the conditional Gaussian back-sampling kernel
for the parent given the child.

Discharges `Chain.Flips` for `normalChain`. -/
theorem normalChain_flips : normalChain.Flips := fun statistic parameter => by
  rw [kernelAt_eq, root_eq, condAt_eq]
  exact draw_of_scores (varianceCell.drawLaw statistic) Inference.Marginal.Distributions.Normal.Belief.lebesgue (childLikelihood parameter)
    _ _ fun child => varianceCell_absorbs statistic (child, (parameter.2, parameter.1))

end RePPL.Inference.Marginal.Distributions.Normal.Chain
