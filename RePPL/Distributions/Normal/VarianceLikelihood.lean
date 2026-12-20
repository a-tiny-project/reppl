module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Meaning.Measurable.Substitution
import RePPL.Ch.Meaning.Safe.TacticAttr
public import Probability.Analysis.Gaussian.Density
meta import Trust.Claim
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.VarianceLikelihood

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open Probability.Real Probability.Real.Construction.Dedekind Probability.Analysis

/-- Evaluates the Gaussian likelihood density of `observation` under a Normal
model with mean `latent` and positive `variance` (parameterized by variance
rather than standard deviation).

Implemented as a pure closed `λCh` value returning a strictly positive real
`ℝ>0` (`exp (-((observation - latent)² / (2 * variance))) / √(2 * variance * π)`),
proved equal to `Gaussian.density latent variance observation`
(`likelihood_eval`). -/
@[trust_claim] ch def likelihood (observation : ℝ) (latent : ℝ) (variance : ℝ>0) ⊢ ℝ>0 :=
  exp (-((observation - latent)² / (2 * variance))) / √(2 * variance * π)

ch def itemWeight (observation : ℝ) (latent : ℝ) (variance : ℝ>0) ⊢ ℝ≥0 :=
  toNNReal (likelihood observation latent variance)

/-- The likelihood is a closed value, safe everywhere. -/
@[safe_rule] theorem likelihood_safe : Meaning.Safe likelihood Probability.Measure.Set.univ :=
  Meaning.Safe.of_pure rfl _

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

/-- The likelihood's value is Probability's Gaussian density at the variance. -/
@[trust_claim] theorem likelihood_eval (pure : Pure likelihood) (variance : base.Refined .positive)
    (latent observation : base.Refined .all) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
        (likelihood.eval base pure (variance, latent, observation, ())) =
      Gaussian.density latent.val variance.val observation.val := by
  apply NNReal.ext
  rw [Gaussian.density_toReal]
  simp only [likelihood, phrase_eval, Var.get]
  show div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) variance.val) pi))).val =
    div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi) variance.val))).toReal
  rw [spread_comm]
  rfl

/-- The peak's value is the reciprocal of the Gaussian normalizer at the
variance. -/
@[trust_claim] theorem likelihoodPeak_eval (pure : Pure likelihoodPeak)
    (variance : base.Refined .positive) :
    (likelihoodPeak.eval base pure (variance, ())).val =
      inverse (Gaussian.normalizer variance.val).toReal := by
  simp only [likelihoodPeak, phrase_eval, Var.get]
  change div (selection.ofRat 1)
      (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) variance.val) pi))).val = _
  rw [div_eq_mul_inverse, ofRat_one, mul_comm one, mul_one, spread_comm]
  rfl

/-- The ceiling reads the peak at the variance. -/
@[trust_claim] theorem likelihoodCeiling_eval (pure : Pure likelihoodCeiling)
    (variance : base.Refined .positive) (latent observation : base.Refined .all) :
    likelihoodCeiling.eval base pure (variance, latent, observation, ()) =
      likelihoodPeak.eval base rfl (variance, ()) := by
  refine (eval_subst_pure (value := likelihoodPeak) rfl _ (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => exact nomatch boundVar) pure (variance, latent, observation, ())).trans
    ?_
  simp only [Substitution.eval, Env.tabulate]
  change Phrase.eval base likelihoodPeak _
    (Phrase.eval base (Val.var .head : Val [.real .positive, .real .all, .real .all] (.real .positive)) _
      (variance, latent, observation, ()), ()) = _
  simp only [phrase_eval, Var.get]

end RePPL.Distributions.Normal.VarianceLikelihood
