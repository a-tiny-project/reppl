module

public import Probability.Measure.Kernel.Iteration.Lumping
public import Probability.Measure.Kernel.Iteration.Minorization
public import Probability.Measure.Giry.Monad

set_option autoImplicit false

/-!
# A minorization lumps along an onto map

A step that lumps along a map onto the image space carries its minorization
there: the image step is Markov, and its iterates are bounded below by the
reference's image, with the same block length and weight.
-/

namespace Probability.Measure.Kernel

open Probability.Real

universe u v

variable {α : Type u} {β : Type v} {space : Space α} {output : Space β}

/-- A minorized step that lumps along an onto map has a minorized image step,
at the reference's image. -/
public theorem Minorization.lump {step : Kernel space space} {lump : α → β}
    {lumpMeasurable : MeasurableMap space output lump} {outputStep : Kernel output output}
    {steps : Nat} {weight : NNReal} {reference : Giry.Law space}
    (minor : Minorization step steps weight reference)
    (lumps : Lumps step lump lumpMeasurable outputStep)
    (onto : ∀ value, ∃ state, lump state = value) :
    Minorization outputStep steps weight (Giry.map lump lumpMeasurable reference) where
  markov := by
    intro value
    obtain ⟨state, rfl⟩ := onto value
    rw [← lumps state]
    exact (minor.markov state).map lump lumpMeasurable
  stepsPositive := minor.stepsPositive
  weightPositive := minor.weightPositive
  weightAtMostOne := minor.weightAtMostOne
  lower := by
    intro value event eventMeasurable
    obtain ⟨state, rfl⟩ := onto value
    change ENNReal.le
      ((Measure.smul (ENNReal.finite weight) (reference.val.map lump lumpMeasurable)) event) _
    rw [← iterate_map_of_lumps lumps steps state, ← Measure.map_smul,
      Measure.map_apply _ _ _ eventMeasurable, Measure.map_apply _ _ _ eventMeasurable]
    exact minor.lower state _ (lumpMeasurable eventMeasurable)

end Probability.Measure.Kernel
