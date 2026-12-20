module

public import Probability.Measure.Kernel.Randomization.StandardBorel

set_option autoImplicit false

namespace Probability.Measure.Kernel.Randomizer

open Probability.Measure.Real

universe u v

public section

variable {alpha : Type u} {beta : Type v} {source : Space alpha} {target : Space beta}

private theorem cast_function {first second : Kernel source target} (same : first = second)
    (choice : first.Randomizer) :
    (show second.Randomizer from same ▸ choice).function = choice.function := by
  cases same
  rfl

theorem ofStandardBorel_congr (kernel : Kernel source target) (presentation : StandardBorel target)
    (normalized : ∀ input, Measure.IsProbability (kernel input)) {first second : alpha}
    (same : kernel first = kernel second) (seed : UnitInterval) :
    (ofStandardBorel kernel presentation normalized).function (first, seed) =
      (ofStandardBorel kernel presentation normalized).function (second, seed) := by
  have inhabited := (normalized first).nonempty
  have encoded : (kernel.map presentation.embedding.function presentation.embedding.measurable) first =
      (kernel.map presentation.embedding.function presentation.embedding.measurable) second := by
    rw [Kernel.map_apply, Kernel.map_apply, same]
  simp only [ofStandardBorel, dite_eq_left inhabited, ofEmbedding, cast_function, map, ofUnitInterval,
    Unit.decoder, Unit.distribution, Unit.bounds, encoded]

end
end Probability.Measure.Kernel.Randomizer
