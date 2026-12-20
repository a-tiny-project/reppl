module

public import Probability.Measure.Kernel.Composition.Bind
import Probability.Measure.Integral.Lebesgue.Measure

set_option autoImplicit false

/-!
# Bind is monotone

Measures are ordered setwise on measurable sets. Binding is monotone in that
order in both arguments: a larger measure bound against a kernel that is larger
at every input gives a larger measure. A least fixed point read through bind can
therefore be bounded through bounds on its approximants.
-/
namespace Probability.Measure

open Probability.Real

public section

universe u v

variable {α : Type u} {β : Type v} {source : Space α} {target : Space β}

namespace Measure

/-- Binding is monotone in the measure and in the kernel, on measurable sets. -/
theorem bind_le_bind {first second : Measure source} {lower upper : Kernel source target}
    (measures : ∀ set, source.Measurable set → ENNReal.le (first set) (second set))
    (kernels : ∀ input set, target.Measurable set → ENNReal.le (lower input set) (upper input set))
    (set : Set β) (measurable : target.Measurable set) :
    ENNReal.le (first.bind lower set) (second.bind upper set) := by
  rw [bind_apply _ _ measurable, bind_apply _ _ measurable]
  exact ENNReal.le_trans (lintegral_mono first fun input => kernels input set measurable)
    (lintegral_mono_measure _ first second measures)

end Measure

end

end Probability.Measure
