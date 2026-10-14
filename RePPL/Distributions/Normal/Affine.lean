import Problib.Analysis.Gaussian.Affine
import RePPL.Distributions.Normal
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- The total deterministic standardization map; its Gaussian law requires positive variance. -/
noncomputable def affine (parameters : Carrier × Carrier) (value : Carrier) : Carrier :=
  add parameters.1 (mul (Ch.Semantics.realFunction .sqrt parameters.2) value)

@[trust_claim] theorem affine_measurable (parameters : Carrier × Carrier) : MeasurableMap borel borel (affine parameters) :=
  Real.affine_measurable parameters.1 _ (Problib.Analysis.sqrt (NNReal.ofReal parameters.2)).property

/-- The standardization map at a typed argument, whose variance is positive. -/
noncomputable def affineAt (argument : Typed) (value : Carrier) : Carrier :=
  affine (decode argument).val value

@[trust_claim] theorem affineAt_measurable (argument : Typed) : MeasurableMap borel borel (affineAt argument) :=
  affine_measurable (decode argument).val

/-- The density library's Gaussian is exactly an affine image of its standard member. -/
@[trust_claim] theorem affine_law (parameters : Parameters) :
    (Problib.Analysis.Gaussian.law zero one).map (affine parameters.val)
      (affine_measurable parameters.val) = kernel parameters :=
  Problib.Analysis.Gaussian.law_standard_variance _ _ parameters.property

end RePPL.Distributions.Normal
