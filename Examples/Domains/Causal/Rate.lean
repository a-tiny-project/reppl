module

public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Exponential.Code
public import RePPL.Distributions.Gamma.Code
meta import RePPL.Distributions.Prelude.Bernoulli

/-! # Rate models of causal induction

This file holds the rate models of Griffiths and Tenenbaum (2005), which
`Examples/Papers/StructureStrength2005/Forward.lean` cites. It keeps the improper background
measure dλ0/λ0 and Gamma(1,λ0) conditional strength under both scale and rate conventions. Its
background measure uses existing exponential draws and a score representing uniform measure on
logλ0; it does not normalize an improper prior. The conditional count likelihood includes the
Poisson factorial term through lgamma. The convention is unresolved in the paper, regardless of
which figure one interpretation resembles. -/

@[expose] public section

namespace Examples.Domains.Causal.Rate

open RePPL.Ch RePPL.Distributions

ch def exponentialValue (x : ℝ) ⊢ ℝ>0 := exp x

ch def poissonScore (rate : ℝ>0) (count : ℕ) ⊢ ℝ≥0 :=
  toNNReal (exponentialValue (toReal count * log rate - toReal rate -
    lgamma ((1 : ℝ>0) + toNNReal (toReal count))))

ch def backgroundPrior : Measure ℝ>0 := do
  let magnitude ← Exponential.Code.exponential 1
  let aboveOne ← Prelude.Bernoulli.bernoulli (1/2)
  let rate := exponentialValue (if aboveOne then magnitude else -magnitude)
  let compensation := exponentialValue magnitude
  score (toNNReal (2 * toReal compensation))
  return rate

ch def conditionalStrength (scaleConvention : 𝔹) (background : ℝ>0) ⊢ Prob ℝ>0 :=
  Gamma.Code.gamma 1 (if scaleConvention then 1 / background else background)

ch def alternative (scaleConvention : 𝔹) (presentCount : ℕ) (absentCount : ℕ) ⊢
    Measure (ℝ>0 × ℝ>0) := do
  let background ← backgroundPrior
  let strength ← conditionalStrength scaleConvention background
  score (poissonScore (background + strength) presentCount)
  score (poissonScore background absentCount)
  return (background, strength)

ch def nullModel (presentCount : ℕ) (absentCount : ℕ) ⊢ Measure ℝ>0 := do
  let background ← backgroundPrior
  score (poissonScore background presentCount)
  score (poissonScore background absentCount)
  return background

end Examples.Domains.Causal.Rate
