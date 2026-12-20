module

public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Additive.Dirac
import Probability.Measure.Integral.Density.Algebra

set_option autoImplicit false

/-!
# A density on a point mass

Weighting a point mass by a measurable density scales it by the density at the
point (`Measure.dirac_withDensity`).
-/

namespace Probability.Measure

open Probability.Real

universe u

variable {α : Type u}

/-- A point mass weighted by a density is the density at the point times the
point mass. -/
public theorem Measure.dirac_withDensity (space : Space α) (point : α) {density : α → ENNReal}
    (densityMeasurable : ENNRealMeasurable space density) :
    (Measure.dirac space point).withDensity density =
      Measure.smul (density point) (Measure.dirac space point) := by
  have constant : MeasurableMap (Space.discrete Unit) space (fun _ : Unit => point) :=
    MeasurableMap.constant _ space point
  have pushed := Measure.map_withDensity (Measure.dirac (Space.discrete Unit) ())
    (fun _ : Unit => point) constant densityMeasurable
  rw [Measure.map_dirac] at pushed
  refine pushed.symm.trans ?_
  refine (congrArg (fun measure : Measure (Space.discrete Unit) =>
      measure.map (fun _ : Unit => point) constant)
    (Measure.withDensity_const (Measure.dirac (Space.discrete Unit) ()) (density point))).trans ?_
  rw [Measure.map_smul, Measure.map_dirac]

end Probability.Measure
