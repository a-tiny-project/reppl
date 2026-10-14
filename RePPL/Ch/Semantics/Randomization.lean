import Problib.QuasiBorel.CartesianClosed
import Problib.QuasiBorel.Measurable.Product
import Problib.Measure.Kernel.Randomization.StandardBorel
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure (Kernel StandardBorel Measure)
open Problib.Measure.Real (borel unitBorel uniform01)

universe u v

variable {α : Type u} {β : Type v}
  {source : Problib.Measure.Space α} {target : Problib.Measure.Space β}

/-- Turn a foundation kernel randomizer into a quasi-Borel morphism over the
real Borel random source by composing with `Space.productToMeasurable`. -/
@[trust_claim] def randomizerMorphism {kernel : Kernel source target} (selection : Kernel.Randomizer kernel) :
    Hom (Space.product (Space.ofMeasurable borel source) (Space.ofMeasurable borel unitBorel))
      (Space.ofMeasurable borel target) :=
  Hom.comp (Hom.ofMeasurable selection.measurable)
    (Space.productToMeasurable borel source unitBorel)

/-- Curried quasi-Borel function-space value representing a probability kernel
seeded by `Real.unitBorel`. -/
@[trust_claim] def randomizerValue {kernel : Kernel source target} (selection : Kernel.Randomizer kernel) :
    Hom (Space.ofMeasurable borel source)
      (Space.exponential (Space.ofMeasurable borel unitBorel) (Space.ofMeasurable borel target)) :=
  Space.curry (randomizerMorphism selection)

/-- Preservation of the kernel distribution under unit-interval Uniform
pushforward for every parameter. -/
@[trust_claim] theorem randomizerValue_law {kernel : Kernel source target}
    (selection : Kernel.Randomizer kernel) (input : α) :
    uniform01.map (fun seed => randomizerValue selection input seed)
      (selection.fiber_measurable input) = kernel input :=
  selection.law input

/-- Curried quasi-Borel decoder for a probability kernel with standard-Borel
result and arbitrary measurable parameters. -/
@[trust_claim] noncomputable def standardBorelUniformValue (kernel : Kernel source target)
    (presentation : StandardBorel target) (normalized : ∀ input, Measure.IsProbability (kernel input)) :
    Hom (Space.ofMeasurable borel source)
      (Space.exponential (Space.ofMeasurable borel unitBorel) (Space.ofMeasurable borel target)) :=
  randomizerValue (Kernel.Randomizer.ofStandardBorel kernel presentation normalized)

/-- Exact Uniform pushforward equality for the standard-Borel Uniform decoder
for every parameter. -/
@[trust_claim] theorem standardBorelUniformValue_law (kernel : Kernel source target)
    (presentation : StandardBorel target) (normalized : ∀ input, Measure.IsProbability (kernel input))
    (input : α) :
    uniform01.map (fun seed => standardBorelUniformValue kernel presentation normalized input seed)
      ((Kernel.Randomizer.ofStandardBorel kernel presentation normalized).fiber_measurable input) = kernel input :=
  randomizerValue_law (Kernel.Randomizer.ofStandardBorel kernel presentation normalized) input

end RePPL.Ch.Semantics
