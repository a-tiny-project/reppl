module

public import RePPL.Inference.Marginal.Family
import RePPL.Ch.Meaning.Safe.Reading
public import RePPL.Inference.Density.Distributions.Gamma
public import RePPL.Distributions.Gamma.Law
public import RePPL.Inference.Density.Distributions.Poisson
public import RePPL.Distributions.Conjugate.GammaPoisson
public import Probability.Measure.Exchangeable.Conjugate.GammaPoisson

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GammaPoisson

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Distributions.Gamma.Code (gamma)
open RePPL.Inference.Density.Distributions.Poisson (poissonMass)
open RePPL.Distributions.Conjugate.GammaPoisson (logPredictiveAt)

@[safe_rule] theorem poissonMass_safe : Safe poissonMass Measure.Set.univ := Safe.of_pure rfl _

@[safe_rule] theorem logPredictiveAt_safe : Safe logPredictiveAt Measure.Set.univ :=
  Safe.of_pure rfl _

/-- The Poisson mass code means Probability's Poisson mass at the rate and count. -/
theorem poissonMass_meaning (rate : (space (.real .positive)).Carrier) (count : Nat) :
    Safe.Meaning.meaning poissonMass poissonMass_safe (count, rate, ()) =
      Analysis.Gamma.poissonMass rate.val count :=
  (Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (Carrier.Space.FirstOrderContext.cons .nat
      (Carrier.Space.FirstOrderContext.cons (context := []) (.real .positive) True.intro))
    (.real .nonneg)
    poissonMass rfl poissonMass_safe (count, rate, ())).trans
    (RePPL.Inference.Density.Distributions.Poisson.poissonMass_eval rfl rate count)

/-- The log predictive code means Probability's log negative binomial mass. -/
theorem logPredictiveAt_meaning (shape rate : (space (.real .positive)).Carrier) (count : Nat) :
    (Safe.Meaning.meaning logPredictiveAt logPredictiveAt_safe (rate, shape, count, ())).val =
      Probability.Measure.Exchangeable.GammaPoisson.logPredictive (shape.val, rate.val) count :=
  (congrArg Subtype.val (Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (Carrier.Space.FirstOrderContext.cons (.real .positive)
      (Carrier.Space.FirstOrderContext.cons (.real .positive)
        (Carrier.Space.FirstOrderContext.cons (context := []) .nat True.intro))) (.real .all)
    logPredictiveAt rfl logPredictiveAt_safe (rate, shape, count, ()))).trans
    (by
      have law := RePPL.Distributions.Conjugate.GammaPoisson.logPredictiveOf_eval
        (c := [.real .positive, .real .positive, .nat]) (.var (.tail (.tail .head)))
        (.var (.tail .head)) (.var .head) rfl rfl rfl rfl (rate, shape, count, ())
      simp only [phrase_eval, Var.get] at law
      exact law)

/-- The Gamma statistic: a shape and a rate. -/
abbrev Rates : Ty := .product (.real .positive) (.real .positive)

@[reducible] ch def rateDraw (parameters : ℝ>0 × ℝ>0) ⊢ Prob ℝ>0 := gamma parameters.1 parameters.2

@[reducible] ch def countLikelihood (count : ℕ) (rate : ℝ>0) ⊢ ℝ≥0 := poissonMass rate count

@[reducible] ch def countLogEvidence (count : ℕ) (parameters : ℝ>0 × ℝ>0) ⊢ ℝ :=
  logPredictiveAt count parameters.1 parameters.2

@[reducible] ch def countEvidence (count : ℕ) (parameters : ℝ>0 × ℝ>0) ⊢ ℝ≥0 :=
  toNNReal (exp (logPredictiveAt count parameters.1 parameters.2) : ℝ>0)

@[reducible] ch def countUpdate (count : ℕ) (parameters : ℝ>0 × ℝ>0) ⊢ ℝ>0 × ℝ>0 :=
  (parameters.1 + toNNReal (toReal count), parameters.2 + 1)

theorem rateDraw_safe : Safe rateDraw Measure.Set.univ :=
  Safe.subst _ _ (by images_safe) RePPL.Distributions.Gamma.Boost.gamma_safe
theorem countLikelihood_safe : Safe countLikelihood Measure.Set.univ := by safe
theorem countLogEvidence_safe : Safe countLogEvidence Measure.Set.univ := by safe
theorem countEvidence_safe : Safe countEvidence Measure.Set.univ := by safe
theorem countUpdate_safe : Safe countUpdate Measure.Set.univ := by safe

/-- **The Gamma-Poisson family.** A rate drawn from the Gamma law at a shape and
rate, a count scored by its Poisson mass at the drawn rate, the negative
binomial mass as the predictive weight, and the statistic moved to the shape
plus the count and the rate plus one. -/
noncomputable def rateCell : CellFamily Rates (.real .positive) .nat where
  draw := rateDraw
  likelihood := countLikelihood
  weight := countEvidence
  move := countUpdate
  drawSafe := rateDraw_safe
  likelihoodSafe := countLikelihood_safe
  weightSafe := countEvidence_safe
  moveSafe := countUpdate_safe

theorem countLogEvidence_meaning (parameters : (space Rates).Carrier) (count : Nat) :
    (Safe.Meaning.meaning countLogEvidence countLogEvidence_safe (parameters, count, ())).val =
      Probability.Measure.Exchangeable.GammaPoisson.logPredictive
        (parameters.1.val, parameters.2.val) count :=
  (congrArg Subtype.val (Safe.Meaning.subst_at logPredictiveAt logPredictiveAt_safe _
    (by images_safe) countLogEvidence_safe (parameters, count, ())
    (parameters.2, parameters.1, count, ())
    fun boundVar => by var_cases boundVar using read_meaning)).trans
    (logPredictiveAt_meaning _ _ _)

open Ch.Meaning.FirstOrder.Values in
/-- The family's draw reads as the Gamma law on the positive reals. -/
theorem rateDraw_reading (parameters : (space Rates).Carrier) :
    lawMeasure .sfin (.real .positive) (rateCell.drawLaw parameters) =
      (Analysis.Gamma.law parameters.1.val parameters.2.val).comap
        RePPL.Distributions.Gamma.Code.inclusion :=
  (rateCell.drawLaw_reading
      (⟨RePPL.Distributions.Gamma.Boost.gamma_safe⟩ : Safe.FirstOrder.FirstOrderInterpretation
        RePPL.Distributions.Gamma.Code.gammaEnvironment (.real .positive) gamma)
      (fun parameters => (parameters.2, (parameters.1, ())))
      (fun parameters => Safe.Meaning.subst_at gamma RePPL.Distributions.Gamma.Boost.gamma_safe _
        (by images_safe) rateDraw_safe (parameters, ()) _ fun boundVar => by
          var_cases boundVar using read_meaning)
      parameters).trans (RePPL.Distributions.Gamma.BoostKernel.gamma_kernel_raw _ _ _)

open Ch.Meaning.FirstOrder.Values Probability.Measure Probability.Real.Construction.Dedekind in
open Probability.Measure.Exchangeable in
/-- **Gamma-Poisson conjugacy at the family.** The Gamma law reweighted by a
count's Poisson mass is the negative binomial mass times the Gamma law at the
moved statistic: Probability's `GammaPoisson.step`, read on the positive reals. -/
theorem rateCell_absorbs : rateCell.Absorbs :=
  rateCell.absorbs_of_reading (.real .positive) rateDraw_reading fun parameters count => by
    have reads : (fun entry => rateCell.likelihoodAt count
          (Space.Comparison.ofAtomic (.real .positive) entry)) =
        fun entry => GammaPoisson.likelihood count
          (RePPL.Distributions.Gamma.Code.inclusion.function entry) :=
      funext fun entry => congrArg Real.ENNReal.finite
        ((Safe.Meaning.subst_at poissonMass poissonMass_safe _ (by images_safe)
          countLikelihood_safe (Space.Comparison.ofAtomic (.real .positive) entry, count, ())
          (count, Space.Comparison.ofAtomic (.real .positive) entry, ())
          fun boundVar => by var_cases boundVar using read_meaning).trans
          (poissonMass_meaning _ _))
    have weighs : rateCell.weightAt count parameters =
        GammaPoisson.predictive (parameters.1.val, parameters.2.val) count := by
      show Real.ENNReal.finite (Safe.Meaning.meaning countEvidence countEvidence_safe
        (parameters, count, ())) = _
      read_meaning
      rw [GammaPoisson.predictive_eq_exp (s := (parameters.1.val, parameters.2.val))
          ⟨parameters.1.property, parameters.2.property⟩,
        ← countLogEvidence_meaning]
      refine congrArg Real.ENNReal.finite (Real.NNReal.ext ?_)
      rw [Real.NNReal.toReal_ofReal (Analysis.exp_positive _).1]
      rfl
    have first : (rateCell.moveAt count parameters).1.val =
        add parameters.1.val (GammaPoisson.count count) := by
      show (Safe.Meaning.meaning countUpdate countUpdate_safe (parameters, count, ())).1.val = _
      read_meaning
      exact congrArg (add _) (RePPL.Distributions.Conjugate.GammaPoisson.natToReal_toNNReal _)
    have second : (rateCell.moveAt count parameters).2.val = add parameters.2.val one := by
      show (Safe.Meaning.meaning countUpdate countUpdate_safe (parameters, count, ())).2.val = _
      read_meaning
    refine (congrArg (Measure.withDensity _) reads).trans ?_
    rw [← RePPL.Inference.Density.Distributions.Gamma.comap_withDensity (Analysis.Gamma.law _ _)
        RePPL.Distributions.Gamma.Code.inclusion (density := GammaPoisson.likelihood count)
        (GammaPoisson.likelihood_measurable count),
      GammaPoisson.step (s := (parameters.1.val, parameters.2.val)) count
        ⟨parameters.1.property, parameters.2.property⟩,
      Measure.comap_smul, weighs, first, second]
    rfl

end RePPL.Inference.Marginal.Distributions.GammaPoisson
