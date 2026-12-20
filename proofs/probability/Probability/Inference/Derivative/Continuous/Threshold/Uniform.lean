module

public import Probability.Inference.Derivative.Continuous.Threshold
public import Probability.Measure.Uniform
import Probability.Real.Grind

set_option autoImplicit false

namespace Probability.Inference.Derivative.Continuous.Threshold

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.Real

public theorem belowMass_scaled_uniform (weight : NNReal) {point : Carrier}
    (lower : le zero point) (upper : le point one) :
    belowMass (Measure.smul (ENNReal.finite weight) uniform01) unitInclusion point = mul weight.toReal point := by
  rw [belowMass, Measure.smul_apply_measurable _ _ (unitInclusion_measurable (measurable_iio point))]
  change ENNReal.toReal (ENNReal.mul (ENNReal.finite weight) (uniform01 (fun u => lt u.val point))) = _
  rw [uniform01_real_initial_finite lower upper]
  rfl

public theorem hasDerivative_belowMass_scaled_uniform (weight : NNReal) {point : Carrier}
    (lower : lt zero point) (upper : lt point one) :
    HasDerivative (belowMass (Measure.smul (ENNReal.finite weight) uniform01) unitInclusion)
      point weight.toReal := by
  have positive : IsNeighborhood (fun t => le zero t) point := by
    refine ⟨point, lower, fun step small => ?_⟩
    have left := (abs_lt.mp small).1
    real_grind
  have bounded : IsNeighborhood (fun t => le t one) point := by
    refine ⟨sub one point, by real_grind, fun step small => ?_⟩
    have right := (abs_lt.mp small).2
    real_grind
  have derivative := hasDerivative_smul weight.toReal (hasDerivative_identity point)
  rw [mul_one] at derivative
  exact derivative.congr_near ((positive.and bounded).mono fun _ h =>
    (belowMass_scaled_uniform weight h.1 h.2).symm)

end Probability.Inference.Derivative.Continuous.Threshold
