module

public import Probability.Measure.Giry
public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Measurable.Product
public import Probability.Measure.Kernel.Randomization.StandardBorel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Law.Giry

open Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real (borel unitBorel uniform01)

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w} {source : Probability.Measure.Space α}
  {target : Probability.Measure.Space β} {result : Probability.Measure.Space γ}

/-- Lift an everywhere-probability kernel to a quasi-Borel morphism between
spaces induced from measurable spaces over the real Borel random source. -/
@[trust_claim] noncomputable def giryKernelValue (kernel : Kernel source target)
    (normalized : ∀ input, Measure.IsProbability (kernel input)) :
    Hom (Space.ofMeasurable borel source) (Space.ofMeasurable borel (Giry.space target)) :=
  Hom.ofMeasurable (Giry.ofKernel_measurable kernel normalized)

/-- Lift Giry monadic bind to a quasi-Borel morphism between induced law
spaces. -/
@[trust_claim] noncomputable def giryBindValue (family : α → Giry.Law target)
    (measurable : MeasurableMap source (Giry.space target) family) :
    Hom (Space.ofMeasurable borel (Giry.space source))
      (Space.ofMeasurable borel (Giry.space target)) :=
  Hom.ofMeasurable (Giry.bind_measurable family measurable)

/-- Preservation of normalized probability kernel composition by quasi-Borel
morphism lifting. -/
@[trust_claim] theorem giryKernelValue_comp (first : Kernel source target)
    (firstNormalized : ∀ input, Measure.IsProbability (first input)) (second : Kernel target result)
    (secondNormalized : ∀ input, Measure.IsProbability (second input)) :
    Hom.comp
        (giryBindValue (Giry.ofKernel second secondNormalized)
          (Giry.ofKernel_measurable second secondNormalized))
        (giryKernelValue first firstNormalized) =
      giryKernelValue (first.comp second)
        (fun input => (firstNormalized input).bind second secondNormalized) := by
  apply Hom.ext
  intro input
  apply Subtype.ext
  change (first input).bind (Giry.toKernel (Giry.ofKernel second secondNormalized)
    (Giry.ofKernel_measurable second secondNormalized)) = (first input).bind second
  rw [Giry.toKernel_ofKernel]

/-- Lift Giry tensorial strength to a quasi-Borel morphism on induced product
spaces. -/
@[trust_claim] noncomputable def giryStrength (source : Probability.Measure.Space α)
    (target : Probability.Measure.Space β) :
    Hom
      (Space.product (Space.ofMeasurable borel source)
        (Space.ofMeasurable borel (Giry.space target)))
      (Space.ofMeasurable borel (Giry.space (Probability.Measure.Space.product source target))) :=
  Hom.comp (Hom.ofMeasurable (Giry.strength_measurable source target))
    (Space.productToMeasurable borel source (Giry.space target))

end RePPL.Ch.Carrier.Law.Giry
