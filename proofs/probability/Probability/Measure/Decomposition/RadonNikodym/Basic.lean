module

public import Probability.Measure.Additive.SFinite
public import Probability.Measure.Integral.Density.Uniqueness

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real

universe u

namespace Measure

variable {alpha : Type u} {space : Space alpha}

/-- A probability density function (or importance weight ratio `dtarget / dreference`)
expressing one distribution or measure `target` in terms of a base measure
`reference`.

A *Radon-Nikodym derivative* certificate packaging a measurable density
`density : α → ENNReal` together with `IsDensity target reference density`, so
`target = reference.withDensity density` and `target` is automatically
absolutely continuous with respect to `reference`. -/
public structure RadonNikodymDerivative
    (target reference : Measure space) : Type u where
  density : alpha → ENNReal
  density_measurable : ENNRealMeasurable space density
  reconstruct : IsDensity target reference density

/-- The selected derivative reconstructs the target measure. -/
public theorem RadonNikodymDerivative.reconstruct_eq
    {target reference : Measure space}
    (derivative : RadonNikodymDerivative target reference) :
    target = reference.withDensity derivative.density :=
  derivative.reconstruct.eq_withDensity

/-- Any Radon-Nikodym derivative certificate yields absolute continuity through
its underlying density reconstruction certificate. -/
public theorem RadonNikodymDerivative.absolutelyContinuous
    {target reference : Measure space}
    (derivative : RadonNikodymDerivative target reference) :
    AbsolutelyContinuous target reference :=
  derivative.reconstruct.absolutelyContinuous

/-- Densities in two Radon-Nikodym derivative certificates for the same target
measure agree almost everywhere under a sigma-finite reference measure. -/
public theorem RadonNikodymDerivative.density_aeEq
    {target reference : Measure space}
    (left right : RadonNikodymDerivative target reference)
    (finite : SigmaFinite reference) :
    reference.AEEq left.density right.density :=
  left.reconstruct.ae_eq right.reconstruct finite
    left.density_measurable right.density_measurable

end Measure

end Probability.Measure
