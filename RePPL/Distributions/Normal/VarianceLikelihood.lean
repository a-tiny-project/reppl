import RePPL.Ch.Surface.Notation
import RePPL.Ch.Semantics.Substitution
import RePPL.Ag.Continuous.Likelihood
import RePPL.Ag.Continuous.Registry
import Problib.Analysis.Gaussian.Density
import Trust.Claim

/-! The Gaussian likelihood in its variance, and its registered ceiling.

`likelihood observation latent variance` is the Normal density
`exp(-(y-x)² ⊘ (2v)) / √(2vπ)`, Problib's `Gaussian.density` (`likelihood_eval`),
positive by its type, so a model scores it as `toNNReal (likelihood …)`. It is
at most its peak `1 / √(2vπ)`, and `likelihood_ceiling` registers that bound
beside it, as a call of the peak at the variance. So at a call whose variance
reads no draw `derive` bounds the likelihood for the conditioning rule, and at
one whose variance reads the draw it says why it cannot. `Normal.Likelihood`'s
`normalDensity` is the same density in the standard deviation.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open Problib.Real Problib.Real.Construction.Dedekind Problib.Analysis

/-- The Normal density of `observation` at mean `latent` and variance
`variance`. It is a value, so its exponential, root and `π` are read at `ℝ>0`
in place. -/
@[trust_claim] ch def likelihood (observation : ℝ) (latent : ℝ) (variance : ℝ>0) ⊢ ℝ>0 :=
  exp (-((observation - latent)² / (2 * variance))) / √(2 * variance * π)

/-- The likelihood's peak, which the variance alone fixes. -/
@[trust_claim] ch def likelihoodPeak (variance : ℝ>0) ⊢ ℝ>0 := 1 / √(2 * variance * π)

/-- The peak read in the likelihood's parameters, a call of `likelihoodPeak` at
the variance. -/
@[trust_claim] ch def likelihoodCeiling (observation : ℝ) (latent : ℝ) (variance : ℝ>0) ⊢ ℝ>0 :=
  likelihoodPeak variance

/-- `2vπ` is the normalizer's `2πv`. -/
theorem spread_comm (variance : selection.Carrier) :
    mul (mul (selection.ofRat 2) variance) pi = mul (mul (selection.ofRat 2) pi) variance := by
  rw [mul_assoc, mul_comm variance pi, ← mul_assoc]

/-- The likelihood's value is Problib's Gaussian density at the variance. -/
@[trust_claim] theorem likelihood_eval (pure : Pure likelihood) (variance : base.positive)
    (latent observation : selection.Carrier) :
    base.positiveToNNReal (likelihood.eval base pure (variance, latent, observation, ())) =
      Gaussian.density latent variance.val observation := by
  apply NNReal.ext
  rw [Gaussian.density_toReal]
  show div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) variance.val) pi))).val =
    div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi) variance.val))).toReal
  rw [spread_comm]
  rfl

/-- The peak's value is the reciprocal of the Gaussian normalizer at the
variance. -/
@[trust_claim] theorem likelihoodPeak_eval (pure : Pure likelihoodPeak) (variance : base.positive) :
    (likelihoodPeak.eval base pure (variance, ())).val =
      inverse (Gaussian.normalizer variance.val).toReal := by
  change div (selection.ofRat 1)
      (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) variance.val) pi))).val = _
  rw [div_eq_mul_inverse, ofRat_one, mul_comm one, mul_one, spread_comm]
  rfl

/-- The ceiling reads the peak at the variance. -/
@[trust_claim] theorem likelihoodCeiling_eval (pure : Pure likelihoodCeiling)
    (variance : base.positive) (latent observation : selection.Carrier) :
    likelihoodCeiling.eval base pure (variance, latent, observation, ()) =
      likelihoodPeak.eval base rfl (variance, ()) :=
  eval_subst_pure (value := likelihoodPeak) rfl _
    (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact nomatch boundVar)
    pure (variance, latent, observation, ())

/-- The likelihood is at most its peak: Problib's `Gaussian.density_bound` at
the variance. -/
@[church, trust_claim]
theorem likelihood_ceiling : CeilingFact likelihood likelihoodCeiling where
  value_pure := rfl
  ceiling_pure := rfl
  dominates environment := by
    obtain ⟨variance, latent, observation, ⟨⟩⟩ := environment
    have bound := Gaussian.density_bound variance.val variance.property latent observation
    rw [← likelihood_eval rfl variance latent observation] at bound
    change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _)) at bound
    have denominator : le zero (Gaussian.normalizer variance.val).toReal :=
      (Gaussian.normalizer _).property
    rw [NNReal.toReal_ofReal (inverse_nonnegative denominator),
      ← likelihoodPeak_eval rfl variance] at bound
    rw [likelihoodCeiling_eval rfl variance latent observation]
    exact bound

end RePPL.Distributions.Normal
