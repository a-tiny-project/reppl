module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Prelude.Normal
public import RePPL.Distributions.Normal.Formula
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Likelihood

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Distributions.Normal.Formula
open Probability.Real Probability.Real.Construction.Dedekind Probability.Analysis

/-- Evaluates the Gaussian likelihood density at an observation `x` under a
Normal model with mean `μ` and standard deviation `σ`, quantifying how well
the model prediction `(μ, σ)` explains the observed data point `x`.

Returns a strictly positive real density (`ℝ>0`) evaluated via
`gaussianFormula x μ (σ * σ)` and proved equal to `Gaussian.density μ (σ * σ) x`
(`normalDensity_eval`).

**Obligations.** Requires positive standard deviation `σ : ℝ>0`. Wrap with
`toNNReal` when passing to `score`, which expects a nonnegative weight `ℝ≥0`.

**Surface spelling.** `score (toNNReal (normalDensity pos r y))` inside a
`ch def ... ⊢ Measure τ` `do`-block (available under `open RePPL`). -/
@[api distributions, trust_claim] ch def normalDensity (μ : ℝ) (σ : ℝ>0) (x : ℝ) ⊢ ℝ>0 := gaussianFormula x μ (σ * σ)

/-- The density's peak, which the deviation alone fixes. -/
@[trust_claim] ch def normalPeak (σ : ℝ>0) ⊢ ℝ>0 := 1 / √(2 * π * (σ * σ))

/-- The peak read in the density's parameters, a call of `normalPeak` at the
deviation. -/
@[trust_claim] ch def normalCeiling (μ : ℝ) (σ : ℝ>0) (x : ℝ) ⊢ ℝ>0 := normalPeak σ

/-- The density's value is Probability's Gaussian density at variance `σ * σ`. -/
@[trust_claim] theorem normalDensity_eval (pure : Pure normalDensity) (x : base.Refined .all)
    (σ : base.Refined .positive) (μ : base.Refined .all) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl) (normalDensity.eval base pure (x, σ, μ, ())) =
      Gaussian.density μ.val (mul σ.val σ.val) x.val := by
  refine (gaussianFormula_eval (context := [.real .all, .real .positive, .real .all]) (.var .head)
    (.var (.tail (.tail .head))) (.binary (.mul rfl) (.var (.tail .head)) (.var (.tail .head)))
    rfl rfl rfl pure (x, σ, μ, ())).trans ?_
  simp only [phrase_eval, Var.get]
  rfl

/-- The peak's value is the reciprocal of the Gaussian normalizer at variance
`σ * σ`. -/
@[trust_claim] theorem normalPeak_eval (pure : Pure normalPeak) (σ : base.Refined .positive) :
    (normalPeak.eval base pure (σ, ())).val =
      inverse (Gaussian.normalizer (mul σ.val σ.val)).toReal := by
  simp only [normalPeak, phrase_eval, Var.get]
  change div (selection.ofRat 1) _ = _
  rw [div_eq_mul_inverse, ofRat_one, mul_comm one, mul_one]
  rfl

/-- The ceiling reads the peak at the deviation. -/
@[trust_claim] theorem normalCeiling_eval (pure : Pure normalCeiling) (x : base.Refined .all)
    (σ : base.Refined .positive) (μ : base.Refined .all) :
    normalCeiling.eval base pure (x, σ, μ, ()) = normalPeak.eval base rfl (σ, ()) := by
  refine (eval_subst_pure (value := normalPeak) rfl _ (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => exact nomatch boundVar) pure (x, σ, μ, ())).trans ?_
  simp only [Substitution.eval, Env.tabulate]
  change Phrase.eval base normalPeak _
    (Phrase.eval base (Val.var (.tail .head) : Val [.real .all, .real .positive, .real .all] (.real .positive)) _
      (x, σ, μ, ()), ()) = _
  simp only [phrase_eval, Var.get]

end RePPL.Distributions.Normal.Likelihood
