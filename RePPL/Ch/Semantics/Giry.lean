import Problib.Measure.Giry
import RePPL.Ch.Semantics.Randomization
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure hiding Space
open Problib.Measure.Real (borel unitBorel uniform01)

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}
  {source : Problib.Measure.Space α} {target : Problib.Measure.Space β}
  {result : Problib.Measure.Space γ}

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
    (firstNormalized : ∀ input, Measure.IsProbability (first input))
    (second : Kernel target result)
    (secondNormalized : ∀ input, Measure.IsProbability (second input)) :
    Hom.comp (giryBindValue (Giry.ofKernel second secondNormalized)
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
@[trust_claim] noncomputable def giryStrength (source : Problib.Measure.Space α)
    (target : Problib.Measure.Space β) :
    Hom (Space.product (Space.ofMeasurable borel source)
        (Space.ofMeasurable borel (Giry.space target)))
      (Space.ofMeasurable borel (Giry.space (Problib.Measure.Space.product source target))) :=
  Hom.comp (Hom.ofMeasurable (Giry.strength_measurable source target))
    (Space.productToMeasurable borel source (Giry.space target))

/-- Universal semantic curried Uniform decoder parameterized by every law on
a standard-Borel result target. The law parameter space needs no standard-Borel
presentation. -/
@[trust_claim] noncomputable def giryUniformDecoder (presentation : StandardBorel target) :
    Hom (Space.ofMeasurable borel (Giry.space target))
      (Space.exponential (Space.ofMeasurable borel unitBorel) (Space.ofMeasurable borel target)) :=
  standardBorelUniformValue (Giry.evaluationKernel target) presentation
    (Giry.toKernel_probability (fun law => law) (MeasurableMap.identity (Giry.space target)))

/-- Fiber measurability of the universal standard-Borel Giry uniform decoder
with respect to the unit Borel seed space. -/
@[trust_claim] theorem giryUniformDecoder_fiber_measurable (presentation : StandardBorel target)
    (law : Giry.Law target) :
    MeasurableMap unitBorel target (fun seed => giryUniformDecoder presentation law seed) :=
  (Kernel.Randomizer.ofStandardBorel (Giry.evaluationKernel target) presentation
    (Giry.toKernel_probability (fun law => law)
      (MeasurableMap.identity (Giry.space target)))).fiber_measurable law

/-- The universal Uniform decoder pushes forward `uniform01` to the exact
parameter law. -/
@[trust_claim] theorem giryUniformDecoder_law (presentation : StandardBorel target) (law : Giry.Law target) :
    uniform01.map (fun seed => giryUniformDecoder presentation law seed)
      (giryUniformDecoder_fiber_measurable presentation law) = law.val :=
  standardBorelUniformValue_law (Giry.evaluationKernel target) presentation
    (Giry.toKernel_probability (fun law => law)
      (MeasurableMap.identity (Giry.space target))) law

/-- The universal Uniform decoder pushes forward `uniform01` on a bound input
law to the underlying measure bind of the input law and kernel continuation. -/
@[trust_claim] theorem giryUniformDecoder_bind (presentation : StandardBorel target)
    (law : Giry.Law source) (family : α → Giry.Law target)
    (measurable : MeasurableMap source (Giry.space target) family) :
    uniform01.map (fun seed => giryUniformDecoder presentation (Giry.bind law family measurable) seed)
      (giryUniformDecoder_fiber_measurable presentation
        (Giry.bind law family measurable)) =
      law.val.bind (Giry.toKernel family measurable) :=
  giryUniformDecoder_law presentation (Giry.bind law family measurable)

end RePPL.Ch.Semantics
