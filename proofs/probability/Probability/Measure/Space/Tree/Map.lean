module

public import Probability.Measure.Space.Tree
public import Probability.Tree.Map

set_option autoImplicit false

/-!
# Measurable maps of a tree's fields

A measurable map at every field space gives a measurable field map of trees: an
observation of the image is the observation of the tree with its field moved.
-/

namespace Probability.Measure

public section

universe s c v w

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}
  {Image : (sort : Sorts) → signature.Ctor sort → Type w}

namespace TreeSpace

/-- Moving observations by a measurable map at every field is measurable. -/
theorem moveObservation_measurable {fields : ∀ sort ctor, Space (Field sort ctor)}
    {images : ∀ sort ctor, Space (Image sort ctor)}
    {function : ∀ sort ctor, Field sort ctor → Image sort ctor}
    (measurable : ∀ sort ctor, MeasurableMap (fields sort ctor) (images sort ctor) (function sort ctor)) :
    MeasurableMap (Space.treeObservation fields) (Space.treeObservation images)
      (Tree.moveObservation function) := by
  refine MeasurableMap.sum_map (MeasurableMap.identity _) ?_
  refine MeasurableMap.from_sigma_iff.mpr fun sort => ?_
  refine MeasurableMap.comp (MeasurableMap.sigma_mk _ sort) ?_
  refine MeasurableMap.from_sigma_iff.mpr fun ctor => ?_
  exact MeasurableMap.comp (MeasurableMap.sigma_mk _ ctor) (measurable sort ctor)

/-- A measurable map at every field is a measurable map of trees. -/
theorem mapFields_measurable {fields : ∀ sort ctor, Space (Field sort ctor)}
    {images : ∀ sort ctor, Space (Image sort ctor)}
    {function : ∀ sort ctor, Field sort ctor → Image sort ctor}
    (measurable : ∀ sort ctor, MeasurableMap (fields sort ctor) (images sort ctor) (function sort ctor))
    (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.tree images sort) (Tree.mapFields function) := by
  refine TreeSpace.measurable fun path => ?_
  have moved : (fun tree : Tree signature Field sort => Tree.observe path (Tree.mapFields function tree)) =
      fun tree => Tree.moveObservation function (Tree.observe path tree) :=
    funext (Tree.observe_mapFields function path)
  rw [moved]
  intro region measurableRegion
  exact observe_measurable fields sort path (moveObservation_measurable measurable measurableRegion)

end TreeSpace

end

end Probability.Measure
