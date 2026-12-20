module

public import Probability.Measure.Kernel.Composition.Bind
public import Probability.Measure.Integral.Lebesgue.Measure

/-! # Bind over a finite sum of measures

A leaf of its own, so that `Bind` doesn't publicly expose `Lebesgue.Measure`,
which owns `Measure.listSum`. -/

set_option autoImplicit false

namespace Probability.Measure

universe u v

namespace Measure

variable {alpha : Type u} {beta : Type v}
  {source : Space alpha} {target : Space beta}

/-- Bind distributes over a finite sum of measures. -/
public theorem listSum_bind (measures : List (Measure source)) (kernel : Kernel source target) :
    (Measure.listSum measures).bind kernel =
      Measure.listSum (measures.map fun measure => measure.bind kernel) := by
  induction measures with
  | nil => exact zero_bind kernel
  | cons measure rest induction =>
      change (Measure.add measure (Measure.listSum rest)).bind kernel =
        Measure.add (measure.bind kernel) (Measure.listSum (rest.map _))
      rw [add_bind, induction]

end Measure

end Probability.Measure
