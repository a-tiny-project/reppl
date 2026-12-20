module

public import Probability.Measure.Kernel.Pi.Law
public import Probability.Measure.Integral.Real

/-! # Certified integrals of product laws, read by coordinates

A coordinate of a product law has that coordinate's own law
(`IsProduct.coordinate`). So a certified integral of a reading under one
coordinate's law is the integral of that reading of the coordinate under the
product law (`IsProduct.hasRealIntegral_coordinate`), and a finite sum of
coordinate readings integrates term by term
(`IsProduct.hasRealIntegral_listSum`).
-/

set_option autoImplicit false

namespace Probability.Measure.Pi

open Probability.Real Probability.Measure.Real

universe v

public section

variable {ι : Type} {α : Type v} {space : Space α}

namespace IsProduct

variable {measure : Measure (Space.pi fun _ : ι => space)} {laws : ι → Measure space}

/-- A certified integral under one coordinate's law is the integral of that
coordinate's reading under the product law. -/
theorem hasRealIntegral_coordinate (product : IsProduct measure laws) (key : ι)
    {reading : α → Carrier} {value : Carrier}
    (integral : HasRealIntegral (laws key) reading value) :
    HasRealIntegral measure (fun point => reading (point key)) value := by
  have pushed : HasRealIntegral (measure.map (fun point => point key)
      (Space.coordinate_measurable (fun _ : ι => space) key)) reading value := by
    rw [product.coordinate key]
    exact integral
  obtain ⟨parts, same⟩ := pushed
  exact ⟨parts.comap (Space.coordinate_measurable (fun _ : ι => space) key),
    (IntegralParts.comap_value _ parts).trans same⟩

/-- A finite sum of coordinate readings integrates under the product law to the
sum of the coordinates' integrals. Keys may repeat. -/
theorem hasRealIntegral_listSum (product : IsProduct measure laws) (keys : List ι)
    {reading : ι → α → Carrier} {values : ι → Carrier}
    (integrals : ∀ key, HasRealIntegral (laws key) (reading key) (values key)) :
    HasRealIntegral measure
      (fun point => Construction.Dedekind.additiveLaws.listSum
        (keys.map fun key => reading key (point key)))
      (Construction.Dedekind.additiveLaws.listSum (keys.map values)) :=
  HasRealIntegral.listSum (reading := fun key point => reading key (point key))
    (values := values) product.probability
    (fun key => product.hasRealIntegral_coordinate key (integrals key)) keys

end IsProduct

end

end Probability.Measure.Pi
