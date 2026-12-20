module

public import Probability.Measure.Space
public import Probability.QuasiBorel.Space

set_option autoImplicit false

namespace Probability.QuasiBorel

open Probability.Measure

universe u v

variable {α : Type u} {β : Type v}

/-- Builds a quasi-Borel random seed source from a standard measurable space
(typically the real line with Borel events), so measurable transformations and
measurable case splits define the admissible operations on random seeds.

Morphisms are `MeasurableMap space space`, and partitions are measurable maps
into `Nat`. -/
@[expose, implicit_reducible] public def Source.ofMeasurable (space : Probability.Measure.Space α) :
    Source α where
  Measurable := MeasurableMap space space
  Partition := fun partition => ∀ index,
    space.Measurable (fun value => partition value = index)
  identity := MeasurableMap.identity space
  constant := MeasurableMap.constant space space
  comp := fun firstMeasurable secondMeasurable =>
    MeasurableMap.comp secondMeasurable firstMeasurable
  partition_reparam := by
    intro partition reparam partitionMeasurable reparamMeasurable index
    exact reparamMeasurable (partitionMeasurable index)
  piecewise := MeasurableMap.countable_piecewise

/-- Embeds a standard measurable outcome space (such as the real line, positive
reals, or a discrete set of labels) as a quasi-Borel space whose admissible
random variables are ordinary measurable functions.

Constructs a `Space (Source.ofMeasurable source)` with carrier `β` and
`Random := MeasurableMap source target`. -/
@[expose, implicit_reducible] public def Space.ofMeasurable (source : Probability.Measure.Space α)
    (target : Probability.Measure.Space β) : Space (Source.ofMeasurable source) where
  Carrier := β
  Random := MeasurableMap source target
  constant := MeasurableMap.constant source target
  reparam := fun reparamMeasurable randomMeasurable =>
    MeasurableMap.comp randomMeasurable reparamMeasurable
  piecewise := MeasurableMap.countable_piecewise

/-- Two random elements glued along a measurable region of seeds form a random
element: the two-cell partition by the region is measurable. -/
public theorem Space.ite_random {source : Probability.Measure.Space α}
    {space : Space.{u, v} (Source.ofMeasurable source)} {region : α → Prop} [DecidablePred region]
    (measurable : source.Measurable region) {inside outside : α → space.Carrier}
    (insideRandom : space.Random inside) (outsideRandom : space.Random outside) :
    space.Random (fun seed => if region seed then inside seed else outside seed) := by
  have partition : (Source.ofMeasurable source).Partition
      (fun seed => if region seed then 0 else 1) := by
    intro index
    match index with
    | 0 =>
        have equal : (fun seed => (if region seed then 0 else 1) = 0) = region :=
          Set.ext (fun seed => by by_cases member : region seed <;> simp [member])
        rw [equal]
        exact measurable
    | 1 =>
        have equal : (fun seed => (if region seed then 0 else 1) = 1) = Set.complement region :=
          Set.ext (fun seed => by
            by_cases member : region seed <;> simp [member, Set.complement])
        rw [equal]
        exact source.complement measurable
    | index + 2 =>
        have equal : (fun seed => (if region seed then 0 else 1) = index + 2) = Set.empty :=
          Set.ext (fun seed => by
            by_cases member : region seed <;> simp [member, Set.empty] <;> omega)
        rw [equal]
        exact source.empty
  have glued := space.piecewise partition
    (branches := fun index => if index = 0 then inside else outside)
    (fun index => by
      by_cases first : index = 0
      · simpa [first] using insideRandom
      · simpa [first] using outsideRandom)
  have same : (fun seed => (fun index => if index = 0 then inside else outside)
      (if region seed then 0 else 1) seed) =
      fun seed => if region seed then inside seed else outside seed :=
    funext (fun seed => by by_cases member : region seed <;> simp [member])
  exact same ▸ glued

end Probability.QuasiBorel
