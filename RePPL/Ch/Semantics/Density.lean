import Problib.Measure.Kernel.RadonNikodym
import Problib.QuasiBorel.CartesianClosed
import Problib.QuasiBorel.Measurable.Product
import Problib.Measure.Real.Borel
import Trust.Claim

set_option autoImplicit false

/-!
# Continuous kernel densities in RePPL

Lifts jointly measurable kernel Radon-Nikodym derivatives to curried quasi-Borel
function-space values with exact whole-measure and integral reconstruction.
Provides countable-source continuous kernel density values under s-finiteness
and fiberwise zero-infinity absolute continuity, as well as arbitrary-source
densities targeting standard-Borel spaces.
-/

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure (Kernel Measure ENNRealMeasurable ennrealBorel lintegral)
open Problib.Measure.Real (borel)
open Problib.Real (ENNReal)

universe u v

variable {α : Type u} {β : Type v}
  {source : Problib.Measure.Space α} {target : Problib.Measure.Space β}

/-- Curried quasi-Borel function-space value from a jointly measurable kernel
Radon-Nikodym derivative. -/
@[trust_claim] def kernelDensityValue {kernel reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) :
    Hom (Space.ofMeasurable borel source)
      (Space.exponential (Space.ofMeasurable borel target)
        (Space.ofMeasurable borel ennrealBorel)) :=
  Space.curry (Hom.comp (Hom.ofMeasurable derivative.density_measurable.measurableMap)
    (Space.productToMeasurable borel source target))

/-- Exact whole-measure fiber reconstruction for the curried kernel density value. -/
@[trust_claim] theorem kernelDensityValue_law {kernel reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (input : α) :
    (reference input).withDensity (fun output => kernelDensityValue derivative input output) =
      kernel input :=
  (derivative.reconstruct input).symm

/-- Exact integral reconstruction for the curried kernel density value. -/
@[trust_claim] theorem kernelDensityValue_integral {kernel reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (input : α)
    {integrand : β → ENNReal} (measurable : ENNRealMeasurable target integrand) :
    lintegral (kernel input) integrand = lintegral (reference input)
      (fun output => ENNReal.mul (kernelDensityValue derivative input output) (integrand output)) :=
  derivative.lintegral_eq input measurable

/-- Curried quasi-Borel density value for kernels over countable discrete sources
under global target and reference kernel s-finiteness and fiberwise zero-infinity
absolute continuity premises. -/
@[trust_claim] noncomputable def countableKernelDensityValue (code : α → Nat)
    (injective : Function.Injective code)
    {kernel reference : Kernel (Problib.Measure.Space.discrete α) target}
    (kernelFinite : Kernel.IsSFinite kernel) (referenceFinite : Kernel.IsSFinite reference)
    (continuous : ∀ input, Measure.ZeroInfinityAbsolutelyContinuous (kernel input) (reference input)) :
    Hom (Space.ofMeasurable borel (Problib.Measure.Space.discrete α))
      (Space.exponential (Space.ofMeasurable borel target)
        (Space.ofMeasurable borel ennrealBorel)) :=
  kernelDensityValue (Kernel.RadonNikodymDerivative.ofCountableSource code injective
    kernelFinite.measure referenceFinite.measure continuous)

/-- Exact whole-measure fiber reconstruction for the countable-source kernel density value. -/
@[trust_claim] theorem countableKernelDensityValue_law (code : α → Nat)
    (injective : Function.Injective code)
    {kernel reference : Kernel (Problib.Measure.Space.discrete α) target}
    (kernelFinite : Kernel.IsSFinite kernel) (referenceFinite : Kernel.IsSFinite reference)
    (continuous : ∀ input, Measure.ZeroInfinityAbsolutelyContinuous (kernel input) (reference input))
    (input : α) :
    (reference input).withDensity
      (fun output => countableKernelDensityValue code injective kernelFinite referenceFinite
        continuous input output) = kernel input :=
  kernelDensityValue_law (Kernel.RadonNikodymDerivative.ofCountableSource code injective
    kernelFinite.measure referenceFinite.measure continuous) input

/-- Curried quasi-Borel density value for kernels with arbitrary measurable source
and standard-Borel target under global kernel s-finiteness and fiberwise
zero-infinity absolute continuity premises. -/
@[trust_claim] noncomputable def standardBorelKernelDensityValue
    (presentation : Problib.Measure.StandardBorel target)
    {kernel reference : Kernel source target}
    (kernelFinite : Kernel.IsSFinite kernel) (referenceFinite : Kernel.IsSFinite reference)
    (continuous : ∀ input, Measure.ZeroInfinityAbsolutelyContinuous (kernel input) (reference input)) :
    Hom (Space.ofMeasurable borel source)
      (Space.exponential (Space.ofMeasurable borel target)
        (Space.ofMeasurable borel ennrealBorel)) :=
  kernelDensityValue (Kernel.RadonNikodymDerivative.ofStandardBorel presentation
    kernelFinite referenceFinite continuous)

/-- Exact whole-measure fiber reconstruction for the standard-Borel kernel density value. -/
@[trust_claim] theorem standardBorelKernelDensityValue_law
    (presentation : Problib.Measure.StandardBorel target)
    {kernel reference : Kernel source target}
    (kernelFinite : Kernel.IsSFinite kernel) (referenceFinite : Kernel.IsSFinite reference)
    (continuous : ∀ input, Measure.ZeroInfinityAbsolutelyContinuous (kernel input) (reference input))
    (input : α) :
    (reference input).withDensity
      (fun output => standardBorelKernelDensityValue presentation kernelFinite referenceFinite
        continuous input output) = kernel input :=
  kernelDensityValue_law (Kernel.RadonNikodymDerivative.ofStandardBorel presentation
    kernelFinite referenceFinite continuous) input

/-- Exact integral reconstruction for the standard-Borel kernel density value. -/
@[trust_claim] theorem standardBorelKernelDensityValue_integral
    (presentation : Problib.Measure.StandardBorel target)
    {kernel reference : Kernel source target}
    (kernelFinite : Kernel.IsSFinite kernel) (referenceFinite : Kernel.IsSFinite reference)
    (continuous : ∀ input, Measure.ZeroInfinityAbsolutelyContinuous (kernel input) (reference input))
    (input : α) {integrand : β → ENNReal} (measurable : ENNRealMeasurable target integrand) :
    lintegral (kernel input) integrand = lintegral (reference input)
      (fun output => ENNReal.mul
        (standardBorelKernelDensityValue presentation kernelFinite referenceFinite continuous input output)
        (integrand output)) :=
  kernelDensityValue_integral (Kernel.RadonNikodymDerivative.ofStandardBorel presentation
    kernelFinite referenceFinite continuous) input measurable

end RePPL.Ch.Semantics
