module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Likelihood
public import RePPL.Distributions.Normal.VarianceLikelihood
public import RePPL.Inference.Density.Likelihood
public import RePPL.Inference.Density.Registry
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Likelihood

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Distributions.Normal.Formula RePPL.Inference.Density.Likelihood
open Probability.Real Probability.Real.Construction.Dedekind Probability.Analysis

@[church, trust_claim]
theorem normalDensity_ceiling : CeilingFact normalDensity normalCeiling where
  value_pure := rfl
  ceiling_pure := rfl
  value_safe := Meaning.Safe.of_pure rfl _
  ceiling_safe := Meaning.Safe.of_pure rfl _
  dominates environment := by
    let context : FirstOrderContext [.real .all, .real .positive, .real .all] :=
      ⟨.real .all, .real .positive, .real .all, True.intro⟩
    change le (Meaning.Space.Comparison.toAtomic (FirstOrder.real .positive)
      (Meaning.Safe.Meaning.meaning normalDensity (Meaning.Safe.of_pure rfl _) environment)).val
      (Meaning.Space.Comparison.toAtomic (FirstOrder.real .positive)
        (Meaning.Safe.Meaning.meaning normalCeiling (Meaning.Safe.of_pure rfl _) environment)).val
    rw [Meaning.Safe.FirstOrder.toAtomic_meaning context (.real .positive) normalDensity rfl
        (Meaning.Safe.of_pure rfl _),
      Meaning.Safe.FirstOrder.toAtomic_meaning context (.real .positive) normalCeiling rfl
        (Meaning.Safe.of_pure rfl _)]
    generalize raw : Meaning.FirstOrder.Values.toAtomicEnvironment context environment = input
    obtain ⟨x, σ, μ, ⟨⟩⟩ := input
    have bound :=
      Gaussian.density_bound (mul σ.val σ.val) (mul_positive σ.property σ.property) μ.val x.val
    rw [← normalDensity_eval rfl x σ μ] at bound
    change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _)) at bound
    have denominator : le zero (Gaussian.normalizer (mul σ.val σ.val)).toReal :=
      (Gaussian.normalizer _).property
    rw [NNReal.toReal_ofReal (inverse_nonnegative denominator), ← normalPeak_eval rfl σ] at bound
    rw [normalCeiling_eval rfl x σ μ]
    exact bound

end RePPL.Distributions.Normal.Likelihood

namespace RePPL.Distributions.Normal.VarianceLikelihood

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.Density.Likelihood
open Probability.Real Probability.Real.Construction.Dedekind Probability.Analysis

@[church, trust_claim]
theorem likelihood_ceiling : CeilingFact likelihood likelihoodCeiling where
  value_pure := rfl
  ceiling_pure := rfl
  value_safe := Meaning.Safe.of_pure rfl _
  ceiling_safe := Meaning.Safe.of_pure rfl _
  dominates environment := by
    let context : FirstOrderContext [.real .positive, .real .all, .real .all] :=
      ⟨.real .positive, .real .all, .real .all, True.intro⟩
    change le (Meaning.Space.Comparison.toAtomic (FirstOrder.real .positive)
      (Meaning.Safe.Meaning.meaning likelihood (Meaning.Safe.of_pure rfl _) environment)).val
      (Meaning.Space.Comparison.toAtomic (FirstOrder.real .positive)
        (Meaning.Safe.Meaning.meaning likelihoodCeiling (Meaning.Safe.of_pure rfl _) environment)).val
    rw [Meaning.Safe.FirstOrder.toAtomic_meaning context (.real .positive) likelihood rfl
        (Meaning.Safe.of_pure rfl _),
      Meaning.Safe.FirstOrder.toAtomic_meaning context (.real .positive) likelihoodCeiling rfl
        (Meaning.Safe.of_pure rfl _)]
    generalize raw : Meaning.FirstOrder.Values.toAtomicEnvironment context environment = input
    obtain ⟨variance, latent, observation, ⟨⟩⟩ := input
    have bound := Gaussian.density_bound variance.val variance.property latent.val observation.val
    rw [← likelihood_eval rfl variance latent observation] at bound
    change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _)) at bound
    have denominator : le zero (Gaussian.normalizer variance.val).toReal :=
      (Gaussian.normalizer _).property
    rw [NNReal.toReal_ofReal (inverse_nonnegative denominator),
      ← likelihoodPeak_eval rfl variance] at bound
    rw [likelihoodCeiling_eval rfl variance latent observation]
    exact bound

end RePPL.Distributions.Normal.VarianceLikelihood
