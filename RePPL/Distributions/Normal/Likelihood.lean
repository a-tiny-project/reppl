import RePPL.Distributions.Prelude
import RePPL.Ag.Continuous.Gaussian
import RePPL.Ag.Continuous.Registry
import Trust.Claim

/-! The Gaussian likelihood as a Church function, and its registered ceiling.

A model that observes `y` under `normal x σ` scores the Normal density of `y`
at mean `x` and deviation `σ`. `normalDensity μ σ x` is that density, in the
order `normal` takes its parameters with the point last. It calls
`GaussianCode.quotient`, the formula the Gaussian density realizers deliver,
at variance `σ * σ`, so its value is Problib's `Gaussian.density`
(`normalDensity_eval`). The value is a positive real, so a model scores it as
`toNNReal (normalDensity μ σ y)`, a weight positive by its type.

The density is at most its peak `1 / √(2π σ²)`, which the deviation alone
fixes. `normalDensity_ceiling` registers that fact under `@[church]`. The peak
is `normalPeak σ`, called through `normalCeiling`, so at a call where `σ`
reads no draw `derive` reads the peak at the caller's scope: it bounds the
likelihood for the conditioning rule, and read as a real it is the
`ChurchBound` that rejection asks.

Nothing on the `RePPL.lean` path imports this module, because it imports the
notation through the prelude.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open Problib.Real Problib.Real.Construction.Dedekind Problib.Analysis

/-- The Gaussian density's formula as a closed Church function of a point, a
mean and a positive variance, declared in that order. -/
@[trust_claim] def gaussianFormula : Val [.positive, .real, .real] .positive :=
  GaussianCode.quotient

/-- The density of `normal μ σ` at `x`: the Gaussian density at variance
`σ * σ`. -/
@[trust_claim] ch def normalDensity (μ : ℝ) (σ : ℝ>0) (x : ℝ) ⊢ ℝ>0 := gaussianFormula x μ (σ * σ)

/-- The density's peak, which the deviation alone fixes. -/
@[trust_claim] ch def normalPeak (σ : ℝ>0) ⊢ ℝ>0 := 1 / √(2 * π * (σ * σ))

/-- The peak read in the density's parameters, a call of `normalPeak` at the
deviation. -/
@[trust_claim] ch def normalCeiling (μ : ℝ) (σ : ℝ>0) (x : ℝ) ⊢ ℝ>0 := normalPeak σ

/-- Every entry of a call's substitution into a context of three parameters
is pure where each argument is. -/
local macro "call_pure" : tactic => `(tactic|
  (intro _ boundVar
   cases boundVar with
   | head => rfl
   | tail boundVar => cases boundVar with
     | head => rfl
     | tail boundVar => cases boundVar with
       | head => rfl
       | tail boundVar => exact nomatch boundVar))

/-- The density's value is Problib's Gaussian density at variance `σ * σ`. -/
@[trust_claim] theorem normalDensity_eval (pure : Pure normalDensity) (x : selection.Carrier)
    (σ : base.positive) (μ : selection.Carrier) :
    base.positiveToNNReal (normalDensity.eval base pure (x, σ, μ, ())) =
      Gaussian.density μ (mul σ.val σ.val) x :=
  (congrArg base.positiveToNNReal (eval_subst_pure (value := gaussianFormula) rfl _
    (by call_pure) pure (x, σ, μ, ()))).trans
    (GaussianCode.quotient_eval (context := []) _ μ x ())

/-- The peak's value is the reciprocal of the Gaussian normalizer at variance
`σ * σ`. -/
@[trust_claim] theorem normalPeak_eval (pure : Pure normalPeak) (σ : base.positive) :
    (normalPeak.eval base pure (σ, ())).val =
      inverse (Gaussian.normalizer (mul σ.val σ.val)).toReal := by
  change div (selection.ofRat 1) _ = _
  rw [div_eq_mul_inverse, ofRat_one, mul_comm one, mul_one]
  rfl

/-- The ceiling reads the peak at the deviation. -/
@[trust_claim] theorem normalCeiling_eval (pure : Pure normalCeiling) (x : selection.Carrier)
    (σ : base.positive) (μ : selection.Carrier) :
    normalCeiling.eval base pure (x, σ, μ, ()) = normalPeak.eval base rfl (σ, ()) :=
  eval_subst_pure (value := normalPeak) rfl _
    (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact nomatch boundVar)
    pure (x, σ, μ, ())

/-- The density is at most its peak: Problib's `Gaussian.density_bound` at
variance `σ * σ`. -/
@[church, trust_claim]
theorem normalDensity_ceiling : CeilingFact normalDensity normalCeiling where
  value_pure := rfl
  ceiling_pure := rfl
  dominates environment := by
    obtain ⟨x, σ, μ, ⟨⟩⟩ := environment
    have bound := Gaussian.density_bound (mul σ.val σ.val) (mul_positive σ.property σ.property)
      μ x
    rw [← normalDensity_eval rfl x σ μ] at bound
    change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _)) at bound
    have denominator : le zero (Gaussian.normalizer (mul σ.val σ.val)).toReal :=
      (Gaussian.normalizer _).property
    rw [NNReal.toReal_ofReal (inverse_nonnegative denominator), ← normalPeak_eval rfl σ] at bound
    rw [normalCeiling_eval rfl x σ μ]
    exact bound

end RePPL.Distributions.Prelude
