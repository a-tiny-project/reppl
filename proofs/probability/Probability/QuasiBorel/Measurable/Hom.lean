module

public import Probability.QuasiBorel.Measurable.Basic

set_option autoImplicit false

namespace Probability.QuasiBorel

open Probability.Measure

universe u v w x

public section

variable {Ω : Type u} {α : Type v} {β : Type w}

/-- Canonical quasi-Borel morphism induced by a measurable map between
spaces over an arbitrary measurable random source. -/
@[expose] def Hom.ofMeasurable {source : Probability.Measure.Space Ω}
    {domain : Probability.Measure.Space α} {codomain : Probability.Measure.Space β}
    {function : α → β} (measurable : MeasurableMap domain codomain function) :
    Hom (Space.ofMeasurable source domain) (Space.ofMeasurable source codomain) where
  toFun := function
  map_random := fun random => MeasurableMap.comp measurable random

theorem Hom.ofMeasurable_identity (source : Probability.Measure.Space Ω)
    (target : Probability.Measure.Space α) :
    Hom.ofMeasurable (source := source) (MeasurableMap.identity target) =
      Hom.identity (Space.ofMeasurable source target) := by
  apply Hom.ext
  intro point
  rfl

theorem Hom.ofMeasurable_comp {γ : Type x} {source : Probability.Measure.Space Ω}
    {first : Probability.Measure.Space α} {second : Probability.Measure.Space β}
    {third : Probability.Measure.Space γ} {before : α → β} {after : β → γ}
    (afterMeasurable : MeasurableMap second third after)
    (beforeMeasurable : MeasurableMap first second before) :
    Hom.ofMeasurable (source := source) (MeasurableMap.comp afterMeasurable beforeMeasurable) =
      Hom.comp (Hom.ofMeasurable afterMeasurable) (Hom.ofMeasurable beforeMeasurable) := by
  apply Hom.ext
  intro point
  rfl

/-- Faithful embedding of measurable maps into quasi-Borel morphisms. -/
theorem Hom.ofMeasurable_faithful {source : Probability.Measure.Space Ω}
    {domain : Probability.Measure.Space α} {codomain : Probability.Measure.Space β}
    {left right : α → β} (leftMeasurable : MeasurableMap domain codomain left)
    (rightMeasurable : MeasurableMap domain codomain right) :
    Hom.ofMeasurable (source := source) leftMeasurable = Hom.ofMeasurable rightMeasurable ↔
      left = right := by
  constructor
  · intro equal
    exact congrArg Hom.toFun equal
  · intro equal
    apply Hom.ext
    intro point
    exact congrFun equal point

end

end Probability.QuasiBorel
