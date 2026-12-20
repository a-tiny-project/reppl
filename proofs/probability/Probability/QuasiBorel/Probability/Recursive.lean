module

public import Probability.Measure.Kernel.Pi.Recursive.Transport
public import Probability.QuasiBorel.Probability.Countable
public import Probability.Measure.Configuration.StandardBorel

@[expose] public section

set_option autoImplicit false

namespace Probability.QuasiBorel.Probability

open Probability.Measure hiding Space
open Probability.Measure.Real (borel)

variable {κ β ι : Type} {keySpace : Probability.Measure.Space κ}
  {target : Probability.Measure.Space β} {domain : Space (Source.ofMeasurable borel)}

/-- The body sees a generated key, a generated masked table, and an outer value. -/
abbrev RecursiveDomain (keySpace : Probability.Measure.Space κ)
    (target : Probability.Measure.Space β) (domain : Space (Source.ofMeasurable borel)) :=
  Space.product (Space.ofMeasurable borel keySpace)
    (Space.product (Space.ofMeasurable borel (Kernel.maskedSpace κ target)) domain)

/-- A measurable parameterization turns the body into an ordinary kernel. -/
noncomputable def recursiveBodyKernel {γ : Type} {parameter : Probability.Measure.Space γ}
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Kernel (Kernel.RecSource keySpace parameter target) target :=
  Giry.toKernel (fun pair => StandardBorel.toGiry values (body (pair.1, pair.2.1, input pair.2.2)))
    (StandardBorel.kernel_measurable
      (keys.product ((Probability.Measure.StandardBorel.piOfNatInjection code injective
        fun _ => Probability.Measure.StandardBorel.sum Probability.Measure.StandardBorel.unit
          values).product parameters)) values
      { toFun := fun pair => body (pair.1, pair.2.1, input pair.2.2)
        map_random := fun accepted => body.map_random
          ⟨MeasurableMap.comp (Probability.Measure.Space.first_measurable _ _) accepted,
            MeasurableMap.comp (Probability.Measure.Space.first_measurable _ _)
              (MeasurableMap.comp (Probability.Measure.Space.second_measurable _ _) accepted),
            input.map_random (MeasurableMap.comp (Probability.Measure.Space.second_measurable _ _)
              (MeasurableMap.comp (Probability.Measure.Space.second_measurable _ _) accepted))⟩ })

/-- The ordinary recursive kernel along a measurable parameterization. -/
noncomputable def recursiveKernel {γ : Type} {parameter : Probability.Measure.Space γ}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Kernel parameter (Probability.Measure.Space.pi fun _ : κ => target) :=
  Kernel.piRec order rank code
    (Kernel.Randomizer.ofStandardBorel (recursiveBodyKernel code injective keys values parameters
      input body) values fun point =>
        (StandardBorel.toGiry values (body (point.1, point.2.1, input point.2.2))).property)

/-- Each parameterized recursive kernel is a probability kernel. -/
theorem recursiveKernel_probability {γ : Type} {parameter : Probability.Measure.Space γ}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : γ) :
    (recursiveKernel order rank code injective keys values parameters input body point).IsProbability :=
  Kernel.piRec_probability order rank code _ point

/-- A parameterized recursive table has the body's layered law. -/
theorem recursiveKernel_isLayered {γ : Type} {parameter : Probability.Measure.Space γ}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : γ) :
    Kernel.IsLayered order rank (recursiveBodyKernel code injective keys values parameters input body)
      point (recursiveKernel order rank code injective keys values parameters input body point) :=
  Kernel.piRec_isLayered order rank code injective _ point

/-- Parameterizations with equal body laws at their selected points agree. -/
theorem recursiveKernel_congr_at {γ δ : Type}
    {first : Probability.Measure.Space γ} {second : Probability.Measure.Space δ}
    {other : Space (Source.ofMeasurable borel)}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (firstPresentation : Probability.Measure.StandardBorel first)
    (secondPresentation : Probability.Measure.StandardBorel second)
    (firstInput : Hom (Space.ofMeasurable borel first) domain)
    (secondInput : Hom (Space.ofMeasurable borel second) other)
    (left : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target)))
    (right : Hom (RecursiveDomain keySpace target other)
      (object (Space.ofMeasurable borel target)))
    {firstPoint : γ} {secondPoint : δ}
    (equal : ∀ key lower, left (key, lower, firstInput firstPoint) =
      right (key, lower, secondInput secondPoint)) :
    recursiveKernel order rank code injective keys values firstPresentation firstInput left
      firstPoint =
    recursiveKernel order rank code injective keys values secondPresentation secondInput right
      secondPoint :=
  Kernel.piRec_apply_congr order rank code injective _ _
    fun key lower => congrArg (fun law => (StandardBorel.toGiry values law).val) (equal key lower)

/-- A recursive table is a quasi-Borel probability morphism, with no
measurability assumption on the outer parameter's induced product space. -/
noncomputable def recursiveTable
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Hom domain (object (Space.ofMeasurable borel (Probability.Measure.Space.pi fun _ : κ => target))) where
  toFun := fun point => StandardBorel.ofGiry
    (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
    ⟨recursiveKernel order rank code injective keys values Probability.Measure.StandardBorel.unit
      (Hom.constant _ domain point) body (),
      recursiveKernel_probability order rank code injective keys values
        Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ()⟩
  map_random := by
    intro random accepted
    let curve : Hom (Space.ofMeasurable borel borel) domain :=
      ⟨random, fun reparam => domain.reparam reparam accepted⟩
    let along := recursiveKernel order rank code injective keys values
      Probability.Measure.StandardBorel.real curve body
    have probability := recursiveKernel_probability order rank code injective keys values
      Probability.Measure.StandardBorel.real curve body
    have imported := (StandardBorel.ofGiryHom
      (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)).map_random
      (Giry.ofKernel_measurable along probability)
    have equal : (fun seed => StandardBorel.ofGiry
        (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
        ⟨recursiveKernel order rank code injective keys values Probability.Measure.StandardBorel.unit
          (Hom.constant _ domain (random seed)) body (),
          recursiveKernel_probability order rank code injective keys values
            Probability.Measure.StandardBorel.unit (Hom.constant _ domain (random seed)) body ()⟩) =
        fun seed => StandardBorel.ofGiry
          (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
          (Giry.ofKernel along probability seed) := by
      funext seed
      apply congrArg
      apply Subtype.ext
      exact recursiveKernel_congr_at order rank code injective keys values _ _ _ _ _ _
        fun _ _ => rfl
    rw [equal]
    exact imported


/-- Reading the recursive morphism back as a Giry law gives its point kernel. -/
theorem toGiry_recursiveTable
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier) :
    (StandardBorel.toGiry
      (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
      (recursiveTable order rank code injective keys values body point)).val =
    recursiveKernel order rank code injective keys values Probability.Measure.StandardBorel.unit
      (Hom.constant _ domain point) body () := by
  change (StandardBorel.toGiry _ (StandardBorel.ofGiry _ _)).val = _
  rw [StandardBorel.toGiry_ofGiry]

/-- The recursive morphism satisfies the layered law at each outer value. -/
theorem recursiveTable_isLayered
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier) :
    Kernel.IsLayered order rank
      (recursiveBodyKernel code injective keys values Probability.Measure.StandardBorel.unit
        (Hom.constant _ domain point) body) ()
      (StandardBorel.toGiry
        (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
        (recursiveTable order rank code injective keys values body point)).val := by
  rw [toGiry_recursiveTable]
  exact recursiveKernel_isLayered order rank code injective keys values _ _ body ()

/-- Layeredness uniquely determines the recursive probability morphism's value. -/
theorem recursiveTable_unique
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier)
    (law : Law (Space.ofMeasurable borel (Probability.Measure.Space.pi fun _ : κ => target)))
    (layered : Kernel.IsLayered order rank
      (recursiveBodyKernel code injective keys values Probability.Measure.StandardBorel.unit
        (Hom.constant _ domain point) body) ()
      (StandardBorel.toGiry
        (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values) law).val) :
    law = recursiveTable order rank code injective keys values body point := by
  let presentation := Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values
  have equal : StandardBorel.toGiry presentation law =
      StandardBorel.toGiry presentation
        (recursiveTable order rank code injective keys values body point) := by
    apply Subtype.ext
    exact Kernel.IsLayered.ext layered
      (recursiveTable_isLayered order rank code injective keys values body point)
      (StandardBorel.toGiry presentation law).property
      (StandardBorel.toGiry presentation
        (recursiveTable order rank code injective keys values body point)).property
  have imported := congrArg (StandardBorel.ofGiry presentation) equal
  simpa only [StandardBorel.ofGiry_toGiry] using imported

/-- Equal body laws at selected outer values give equal recursive table laws. -/
theorem recursiveTable_congr_at {other : Space (Source.ofMeasurable borel)}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (left : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target)))
    (right : Hom (RecursiveDomain keySpace target other)
      (object (Space.ofMeasurable borel target)))
    {leftPoint : domain.Carrier} {rightPoint : other.Carrier}
    (equal : ∀ key lower, left (key, lower, leftPoint) = right (key, lower, rightPoint)) :
    recursiveTable order rank code injective keys values left leftPoint =
      recursiveTable order rank code injective keys values right rightPoint := by
  change StandardBorel.ofGiry _ _ = StandardBorel.ofGiry _ _
  apply congrArg
  apply Subtype.ext
  exact recursiveKernel_congr_at order rank code injective keys values _ _ _ _ left right equal

/-- A recursive body that ignores its handle gives the ordinary countable
product for every rank assignment. -/
theorem recursiveTable_eq_countableProduct
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target)))
    (plain : Hom (Space.product (Space.ofMeasurable borel keySpace) domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier)
    (ignores : ∀ key lower, body (key, lower, point) = plain (key, point)) :
    recursiveTable order rank code injective keys values body point =
      countableProduct code injective singleton values plain point := by
  change StandardBorel.ofGiry _ _ = StandardBorel.ofGiry _ _
  apply congrArg
  apply Subtype.ext
  apply Pi.IsProduct.ext _
    (countableProductKernel_isProduct code injective singleton values plain point)
  exact (recursiveKernel_isLayered order rank code injective keys values
    Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ()).isProduct_of_ignoresLower
    (recursiveKernel_probability order rank code injective keys values
      Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ())
    code injective
    (Kernel.Randomizer.ofStandardBorel (keyedKernel code injective singleton values plain)
      values fun pair => (StandardBorel.toGiry values (plain pair)).property)
    (plainInput := point)
    (fun key lower => congrArg (fun law => (StandardBorel.toGiry values law).val) (ignores key lower))

end Probability.QuasiBorel.Probability
