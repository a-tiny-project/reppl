module

public import Probability.Measure.Configuration.Fold
public import Probability.Measure.Configuration.Canonical
public import Probability.Measure.StandardBorel.Basic

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}
    {element : Space α} {result : Space β} {parameter : Space γ}

theorem ListSpace.append_measurable (element : Space α) :
    MeasurableMap (Space.product (Space.list element) (Space.list element)) (Space.list element)
      (fun input => input.1 ++ input.2) := by
  intro set measured
  simpa only [List.foldr_cons_eq_append'] using
    ListSpace.foldr_joint_measurable (step := List.cons) (ListSpace.cons_measurable element)
      (set := set) measured

namespace Unordered

theorem fold_joint_measurable (presentation : StandardBorel element)
    {step : γ → α → β → β} (commute : ∀ q, Commute (step q)) {initial : γ → β}
    (initialMeasurable : MeasurableMap parameter result initial)
    (stepMeasurable : MeasurableMap (Space.product element (Space.product result parameter)) result
      (fun input => step input.2.2 input.1 input.2.1)) :
    MeasurableMap (Space.product (Space.unordered element) parameter) result
      (fun input => fold (step input.2) (commute input.2) (initial input.2) input.1) := by
  let key := presentation.embeddingReal
  have listFold : MeasurableMap (Space.product (Space.list element) parameter) result
      (fun p => p.1.foldr (step p.2) (initial p.2)) :=
    ListSpace.fold_measurable (step := fun p => step p.2.2 p.1 p.2.1)
      initialMeasurable stepMeasurable
  have equal : ∀ (items : Unordered α) (q : γ),
      fold (step q) (commute q) (initial q) items =
        (canonical key.function key.injective items).foldr (step q) (initial q) :=
    fun items q => congrArg (fold (step q) (commute q) (initial q))
      (unorder_canonical key.function key.injective items).symm
  simp only [equal]
  intro set measured
  exact MeasurableMap.comp listFold
    (Space.pair_measurable (MeasurableMap.comp
      (canonical_measurable key.function key.injective key.measurable)
      (Space.first_measurable _ _)) (Space.second_measurable _ _))
    (set := set) measured

theorem add_measurable (presentation : StandardBorel element) :
    MeasurableMap (Space.product (Space.unordered element) (Space.unordered element))
      (Space.unordered element) (fun input => add input.1 input.2) := by
  let key := presentation.embeddingReal
  have sorted : MeasurableMap (Space.unordered element) (Space.list element)
      (canonical key.function key.injective) :=
    canonical_measurable key.function key.injective key.measurable
  have equal : ∀ x y : Unordered α, add x y =
      unorder (canonical key.function key.injective x ++ canonical key.function key.injective y) := by
    intro x y
    rw [← add_unorder, unorder_canonical, unorder_canonical]
  simp only [equal]
  intro set measured
  exact MeasurableMap.comp (unorder_quotient_map element).measurable
    (MeasurableMap.comp (ListSpace.append_measurable element)
      (Space.pair_measurable (MeasurableMap.comp sorted (Space.first_measurable _ _))
        (MeasurableMap.comp sorted (Space.second_measurable _ _))))
    (set := set) measured

end Unordered

end Probability.Measure
