module

public import Probability.Analysis.Beta.Moments
public import Probability.Measure.Integral.Density.Algebra

@[expose] public section

set_option autoImplicit false

/-! # Beta–Bernoulli conjugacy

The Beta law reweighted by the mixed power `v^t (1 - v)^p` is a scaled Beta law
at the moved shapes (`law_withDensity_mixedPow`), from the density's product
with the power (`weight_mul_mixedPow`). One observation is the case of one
count: a head reweights by `v` (`law_withDensity_take`), a tail by `1 - v`
(`law_withDensity_pass`), each scaled by its predictive probability.
-/

namespace Probability.Analysis.Beta

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

/-- The Beta law reweighted by `v^t (1 - v)^p` is the Beta law at the shapes
moved by the counts, scaled by the ratio of Beta functions. -/
theorem law_withDensity_mixedPow {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (taken passed : Nat) :
    (law first second).withDensity (mixedPow taken passed) =
      Measure.smul (ENNReal.ofReal (div (beta (add first (selection.ofRat (taken : Rat)))
          (add second (selection.ofRat (passed : Rat)))) (beta first second)))
        (law (add first (selection.ofRat (taken : Rat))) (add second (selection.ofRat (passed : Rat)))) := by
  have shiftedFirst := add_nat_positive firstPositive taken
  have shiftedSecond := add_nat_positive secondPositive passed
  rw [law_eq_withDensity firstPositive secondPositive,
    Measure.withDensity_withDensity _ (density_measurable _ _) (mixedPow_measurable taken passed),
    law_eq_withDensity shiftedFirst shiftedSecond, Measure.smul_withDensity _ _ (density_measurable _ _)]
  refine congrArg _ (funext fun value => ?_)
  have before := beta_positive firstPositive secondPositive
  have after := beta_positive shiftedFirst shiftedSecond
  rw [density, density, ENNReal.mul_assoc, weight_mul_mixedPow, ← ENNReal.mul_assoc,
    ← ofReal_mul (div_nonnegative after.1 before.1) (inverse_nonnegative after.1)]
  refine congrArg (fun factor => ENNReal.mul (ENNReal.ofReal factor) _) ?_
  rw [div_eq_mul_inverse, mul_comm (beta _ _), mul_assoc,
    mul_inverse_cancel (nonzero_of_positive after), mul_one]

/-- **One head.** The Beta law reweighted by the bias is the predictive
`a / (a + b)` times the Beta law at `(a + 1, b)`. -/
theorem law_withDensity_take {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    (law first second).withDensity ENNReal.ofReal =
      Measure.smul (ENNReal.ofReal (div first (add first second))) (law (add first one) second) := by
  have moved := law_withDensity_mixedPow firstPositive secondPositive 1 0
  rw [beta_ratio_nat firstPositive secondPositive] at moved
  simpa only [mixedPow_take, risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl,
    show ((1 : Nat) : Rat) = 1 from rfl, ofRat_zero, ofRat_one, add_zero, mul_one] using moved

/-- **One tail.** The Beta law reweighted by `1 - v` is the predictive
`b / (a + b)` times the Beta law at `(a, b + 1)`. -/
theorem law_withDensity_pass {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    (law first second).withDensity (fun value => ENNReal.ofReal (sub one value)) =
      Measure.smul (ENNReal.ofReal (div second (add first second))) (law first (add second one)) := by
  have moved := law_withDensity_mixedPow firstPositive secondPositive 0 1
  rw [beta_ratio_nat firstPositive secondPositive] at moved
  simpa only [mixedPow_pass, risingFactorial, show ((0 : Nat) : Rat) = 0 from rfl,
    show ((1 : Nat) : Rat) = 1 from rfl, ofRat_zero, ofRat_one, add_zero, mul_one, one_mul]
    using moved

end

end Probability.Analysis.Beta
