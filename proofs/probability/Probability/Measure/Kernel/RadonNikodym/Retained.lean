module

public import Probability.Measure.Kernel.RadonNikodym.Basic
public import Probability.Measure.Kernel.Product.Basic
public import Probability.Measure.Kernel.Composition
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
import Probability.Measure.Extended.Algebra.Binary

set_option autoImplicit false

/-!
# The density of a bind whose result retains its bound value

Two sequential compositions, `first` then `body` and `reference` then
`bodyReference`, are compared directly, with no third measure both are
measured against. When the bound value can be read back from the result, the
composition's density against the reference composition is the product of the
two parts' densities, read at the recovered value.

`recover` reads the bound value from the input and the result. `retained` says
that at almost every value the reference draws, the reference body puts its
mass where `recover` returns that value. Nothing is assumed of the composition
under comparison: it has a density against the reference, so it is null
wherever the reference is. Recovery under the compared composition alone does
not suffice.

The certificate is built from the two densities supplied. It does not say that
absolute continuity gives a density, which fails for s-finite references, nor
that a density is unique.

No reference measure on the result appears, and no derivative of `recover`.
The result may lie on a set that is null for every product measure, as a
returned pair `(x, x)` does.
-/

namespace Probability.Measure.Kernel

open Probability.Real

universe u v w

variable {α : Type u} {τ : Type v} {β : Type w}
  {source : Space α} {middle : Space τ} {target : Space β}

/-- The density of a retained bind: the bound value's density at the recovered
value, times the body's density there. -/
@[expose] public noncomputable def retainedDensity (outer : α → τ → ENNReal)
    (inner : (α × τ) → β → ENNReal) (recover : α × β → τ) : α → β → ENNReal :=
  fun input result =>
    ENNReal.mul (outer input (recover (input, result)))
      (inner (input, recover (input, result)) result)

public theorem retainedDensity_measurable {outer : α → τ → ENNReal}
    {inner : (α × τ) → β → ENNReal} {recover : α × β → τ}
    (outerMeasurable : ENNRealMeasurable (Space.product source middle)
      (fun pair => outer pair.1 pair.2))
    (innerMeasurable : ENNRealMeasurable (Space.product (Space.product source middle) target)
      (fun pair => inner pair.1 pair.2))
    (recoverMeasurable : MeasurableMap (Space.product source target) middle recover) :
    ENNRealMeasurable (Space.product source target)
      (fun pair => retainedDensity outer inner recover pair.1 pair.2) := by
  have recovered : MeasurableMap (Space.product source target) (Space.product source middle)
      (fun pair => (pair.1, recover pair)) :=
    Space.pair_measurable (Space.first_measurable source target) recoverMeasurable
  have lifted : MeasurableMap (Space.product source target)
      (Space.product (Space.product source middle) target)
      (fun pair => ((pair.1, recover pair), pair.2)) :=
    Space.pair_measurable recovered (Space.second_measurable source target)
  exact ENNRealMeasurable.mul
    (outerMeasurable.comp (map := fun pair : α × τ => outer pair.1 pair.2) recovered)
    (innerMeasurable.comp (map := fun pair : (α × τ) × β => inner pair.1 pair.2) lifted)

/-- A measure with a density, bound into a kernel with a density, has against
the reference bind the product of the two densities at the recovered value,
when the reference bind puts its mass where `recover` returns the bound
value. -/
public theorem Measure.bind_withDensity_retained (reference : Measure middle)
    {body bodyReference : Kernel middle target}
    {outer : τ → ENNReal} (outerMeasurable : ENNRealMeasurable middle outer)
    {inner : τ → β → ENNReal}
    (innerMeasurable : ENNRealMeasurable (Space.product middle target)
      (fun pair => inner pair.1 pair.2))
    (bodyLaw : ∀ value, body value = (bodyReference value).withDensity (inner value))
    (recover : β → τ) (recoverMeasurable : MeasurableMap target middle recover)
    (retained : reference.AE fun value =>
      (bodyReference value).AE (fun result => recover result = value)) :
    (reference.withDensity outer).bind body =
      (reference.bind bodyReference).withDensity
        (fun result => ENNReal.mul (outer (recover result)) (inner (recover result) result)) := by
  let density : β → ENNReal :=
    fun result => ENNReal.mul (outer (recover result)) (inner (recover result) result)
  have densityMeasurable : ENNRealMeasurable target density :=
    ENNRealMeasurable.mul (outerMeasurable.comp recoverMeasurable)
      (innerMeasurable.comp (map := fun pair : τ × β => inner pair.1 pair.2)
        (Space.pair_measurable recoverMeasurable (MeasurableMap.identity target)))
  change _ = (reference.bind bodyReference).withDensity density
  apply Measure.ext
  intro region regionMeasurable
  have indicated : ENNRealMeasurable target (ennrealIndicator region density) :=
    ENNRealMeasurable.indicator regionMeasurable densityMeasurable
  have pointwise : reference.AEEq
      (fun value => ENNReal.mul (outer value) (body value region))
      (fun value => lintegral (bodyReference value) (ennrealIndicator region density)) := by
    apply retained.mono
    intro value recovered
    change ENNReal.mul (outer value) (body value region) =
      lintegral (bodyReference value) (ennrealIndicator region density)
    have innerSlice : ENNRealMeasurable target (inner value) :=
      jointly_measurable_slice (density := inner) innerMeasurable value
    have reconstructed : body value region =
        lintegral (bodyReference value) (ennrealIndicator region (inner value)) := by
      rw [bodyLaw value, (bodyReference value).withDensity_apply _ regionMeasurable,
        lintegral_indicator _ region regionMeasurable]
    rw [reconstructed,
      ← lintegral_smul _ _ (ENNRealMeasurable.indicator regionMeasurable innerSlice)]
    apply lintegral_congr_ae
    apply recovered.mono
    intro result same
    change ENNReal.mul (outer value) (ennrealIndicator region (inner value) result) =
      ennrealIndicator region density result
    classical
    by_cases member : region result
    · rw [ennrealIndicator_of_mem member, ennrealIndicator_of_mem member]
      change _ = ENNReal.mul (outer (recover result)) (inner (recover result) result)
      rw [same]
    · rw [ennrealIndicator_of_not_mem member, ennrealIndicator_of_not_mem member,
        ENNReal.mul_zero]
  calc
    (reference.withDensity outer).bind body region =
        lintegral (reference.withDensity outer) (fun value => body value region) :=
      Measure.bind_apply _ _ regionMeasurable
    _ = lintegral reference (fun value => ENNReal.mul (outer value) (body value region)) :=
      Measure.lintegral_withDensity _ outerMeasurable (body.measurable regionMeasurable)
    _ = lintegral reference (fun value =>
        lintegral (bodyReference value) (ennrealIndicator region density)) :=
      lintegral_congr_ae pointwise
    _ = lintegral (reference.bind bodyReference) (ennrealIndicator region density) :=
      (Measure.lintegral_bind _ _ indicated).symm
    _ = (reference.bind bodyReference).withDensity density region := by
      rw [Measure.withDensity_apply _ _ regionMeasurable,
        lintegral_indicator _ region regionMeasurable]

/-- A bind whose result retains its bound value has, against a reference bind
of the same kind, the product of the two parts' densities at the recovered
value. `law` and `referenceLaw` state the two kernels as binds. -/
@[expose] public noncomputable def RadonNikodymDerivative.bindRetained
    {first reference : Kernel source middle}
    {body bodyReference : Kernel (Space.product source middle) target}
    {composed composedReference : Kernel source target}
    (law : ∀ input, composed input =
      (first input).bind (body.precomp (fun value => (input, value))
        (pair_left_measurable (source := source) (target := middle) input)))
    (referenceLaw : ∀ input, composedReference input =
      (reference input).bind (bodyReference.precomp (fun value => (input, value))
        (pair_left_measurable (source := source) (target := middle) input)))
    (outer : RadonNikodymDerivative first reference)
    (inner : RadonNikodymDerivative body bodyReference)
    (recover : α × β → τ)
    (recoverMeasurable : MeasurableMap (Space.product source target) middle recover)
    (retained : ∀ input, (reference input).AE fun value =>
      (bodyReference (input, value)).AE (fun result => recover (input, result) = value)) :
    RadonNikodymDerivative composed composedReference where
  density := retainedDensity outer.density inner.density recover
  density_measurable :=
    retainedDensity_measurable outer.density_measurable inner.density_measurable recoverMeasurable
  reconstruct := fun input => by
    change composed input = (composedReference input).withDensity
      (retainedDensity outer.density inner.density recover input)
    rw [law input, referenceLaw input, outer.reconstruct input]
    have attached : MeasurableMap (Space.product middle target)
        (Space.product (Space.product source middle) target)
        (fun pair => ((input, pair.1), pair.2)) :=
      Space.pair_measurable
        (MeasurableMap.comp (pair_left_measurable (source := source) (target := middle) input)
          (Space.first_measurable middle target))
        (Space.second_measurable middle target)
    exact Measure.bind_withDensity_retained (reference input)
      (body := body.precomp (fun value => (input, value))
        (pair_left_measurable (source := source) (target := middle) input))
      (bodyReference := bodyReference.precomp (fun value => (input, value))
        (pair_left_measurable (source := source) (target := middle) input))
      (jointly_measurable_slice outer.density_measurable input)
      (inner := fun value result => inner.density (input, value) result)
      (inner.density_measurable.comp
        (map := fun pair : (α × τ) × β => inner.density pair.1 pair.2) attached)
      (fun value => inner.reconstruct (input, value))
      (fun result => recover (input, result))
      (MeasurableMap.comp recoverMeasurable
        (pair_left_measurable (source := source) (target := target) input))
      (retained input)

end Probability.Measure.Kernel
