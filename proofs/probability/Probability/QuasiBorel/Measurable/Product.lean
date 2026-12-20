module

public import Probability.QuasiBorel.Measurable.Hom
public import Probability.Measure.Product

set_option autoImplicit false

namespace Probability.QuasiBorel

open Probability.Measure

universe u v w

public section

variable {Ω : Type u} {α : Type v} {β : Type w}

/-- Canonical quasi-Borel morphism from the product of generated quasi-Borel
spaces to the generated space of the binary measurable product. -/
@[expose] def Space.productToMeasurable (source : Probability.Measure.Space Ω)
    (left : Probability.Measure.Space α) (right : Probability.Measure.Space β) :
    Hom (Space.product (Space.ofMeasurable source left) (Space.ofMeasurable source right))
      (Space.ofMeasurable source (Probability.Measure.Space.product left right)) where
  toFun := fun pair => pair
  map_random := by
    intro random accepted
    exact Probability.Measure.Space.pair_measurable accepted.1 accepted.2

/-- Canonical quasi-Borel morphism from the generated space of a binary
measurable product to the product of generated quasi-Borel spaces. -/
@[expose] def Space.productOfMeasurable (source : Probability.Measure.Space Ω)
    (left : Probability.Measure.Space α) (right : Probability.Measure.Space β) :
    Hom (Space.ofMeasurable source (Probability.Measure.Space.product left right))
      (Space.product (Space.ofMeasurable source left) (Space.ofMeasurable source right)) where
  toFun := fun pair => pair
  map_random := by
    intro random accepted
    exact ⟨MeasurableMap.comp (Probability.Measure.Space.first_measurable left right) accepted,
      MeasurableMap.comp (Probability.Measure.Space.second_measurable left right) accepted⟩

theorem Space.productToMeasurable_productOfMeasurable (source : Probability.Measure.Space Ω)
    (left : Probability.Measure.Space α) (right : Probability.Measure.Space β) :
    Hom.comp (Space.productToMeasurable source left right) (Space.productOfMeasurable source left right) =
      Hom.identity (Space.ofMeasurable source (Probability.Measure.Space.product left right)) := by
  apply Hom.ext
  intro pair
  rfl

theorem Space.productOfMeasurable_productToMeasurable (source : Probability.Measure.Space Ω)
    (left : Probability.Measure.Space α) (right : Probability.Measure.Space β) :
    Hom.comp (Space.productOfMeasurable source left right) (Space.productToMeasurable source left right) =
      Hom.identity (Space.product (Space.ofMeasurable source left) (Space.ofMeasurable source right)) := by
  apply Hom.ext
  intro pair
  rfl

end

end Probability.QuasiBorel
