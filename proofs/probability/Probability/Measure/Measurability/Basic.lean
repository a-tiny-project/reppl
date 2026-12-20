module

public import Probability.Measure.Space.SumProduct
public import Probability.Measure.Pi

set_option autoImplicit false

namespace Probability.Measure

public section

universe u v w x y
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} {ε : Type y}

/-- A binary map composed with two measurable arguments is measurable when the
map is measurable on the product. -/
theorem MeasurableMap.comp_pair {source : Space α} {left : Space β} {right : Space γ}
    {target : Space δ} {map : β → γ → δ} {first : α → β} {second : α → γ}
    (mapMeasurable : MeasurableMap (Space.product left right) target
      (fun input => map input.1 input.2))
    (firstMeasurable : MeasurableMap source left first)
    (secondMeasurable : MeasurableMap source right second) :
    MeasurableMap source target (fun value => map (first value) (second value)) :=
  MeasurableMap.comp mapMeasurable (Space.pair_measurable firstMeasurable secondMeasurable)

/-- A ternary map composed with three measurable arguments is measurable when
the map is measurable on the left-nested product. -/
theorem MeasurableMap.comp_triple {source : Space α} {first : Space β}
    {second : Space γ} {third : Space δ} {target : Space ε} {map : β → γ → δ → ε}
    {firstMap : α → β} {secondMap : α → γ} {thirdMap : α → δ}
    (mapMeasurable : MeasurableMap (Space.product (Space.product first second) third)
      target (fun input => map input.1.1 input.1.2 input.2))
    (firstMeasurable : MeasurableMap source first firstMap)
    (secondMeasurable : MeasurableMap source second secondMap)
    (thirdMeasurable : MeasurableMap source third thirdMap) :
    MeasurableMap source target
      (fun value => map (firstMap value) (secondMap value) (thirdMap value)) :=
  MeasurableMap.comp mapMeasurable (Space.pair_measurable
    (Space.pair_measurable firstMeasurable secondMeasurable) thirdMeasurable)

/-- A binary map with a fixed right argument, composed with a measurable left
argument. `MeasurableMap.comp` cannot split `map (first value) second`, because
first-order unification peels the fixed argument off first. -/
theorem MeasurableMap.comp_fixed_right {source : Space α} {middle : Space β}
    {target : Space δ} {map : β → γ → δ} {first : α → β} {second : γ}
    (mapMeasurable : MeasurableMap middle target (fun input => map input second))
    (firstMeasurable : MeasurableMap source middle first) :
    MeasurableMap source target (fun value => map (first value) second) :=
  MeasurableMap.comp mapMeasurable firstMeasurable

/-- A ternary map with a fixed middle argument, measurable on the pair of its
outer arguments, composed with two measurable arguments. The type of the last
argument may depend on the middle one, as in `replace point site value`.
`MeasurableMap.comp_triple` would need the map measurable in all three. -/
theorem MeasurableMap.comp_fixed_middle {κ : Type w} {μ : κ → Type x} {source : Space α}
    {left : Space β} {middle : κ} {right : Space (μ middle)} {target : Space ε}
    {map : β → (index : κ) → μ index → ε} {first : α → β} {second : α → μ middle}
    (mapMeasurable : MeasurableMap (Space.product left right) target
      (fun input => map input.1 middle input.2))
    (firstMeasurable : MeasurableMap source left first)
    (secondMeasurable : MeasurableMap source right second) :
    MeasurableMap source target (fun value => map (first value) middle (second value)) :=
  MeasurableMap.comp mapMeasurable (Space.pair_measurable firstMeasurable secondMeasurable)

/-- A fixed coordinate of a measurable map into a power of one space. With
`MeasurableMap.comp_fixed_right` it reads `decode seed index` as a coordinate of
`decode seed`. -/
theorem MeasurableMap.apply_coordinate {κ : Type w} {source : Space α} {target : Space β}
    {map : α → κ → β} (mapMeasurable : MeasurableMap source (Space.pi fun _ : κ => target) map)
    (index : κ) : MeasurableMap source target (fun value => map value index) :=
  MeasurableMap.comp (Space.coordinate_measurable (fun _ : κ => target) index) mapMeasurable

/-- A measurable choice between two measurable maps. The decision procedure is
an implicit argument, so any `Decidable` instance in the goal unifies. -/
theorem MeasurableMap.ite {source : Space α} {target : Space β} {region : Set α}
    {decision : ∀ value, Decidable (region value)} {first second : α → β}
    (regionMeasurable : source.Measurable region)
    (firstMeasurable : MeasurableMap source target first)
    (secondMeasurable : MeasurableMap source target second) :
    MeasurableMap source target (fun value =>
      @_root_.ite β (region value) (decision value) (first value) (second value)) := by
  intro set setMeasurable
  have equal : Set.preimage
      (fun value => @_root_.ite β (region value) (decision value) (first value) (second value))
        set =
      Set.union (Set.inter region (Set.preimage first set))
        (Set.inter (Set.complement region) (Set.preimage second set)) := by
    apply Set.ext
    intro value
    by_cases member : region value <;>
      simp [Set.preimage, Set.union, Set.inter, Set.complement, member]
  rw [equal]
  exact source.union (source.inter regionMeasurable (firstMeasurable setMeasurable))
    (source.inter (source.complement regionMeasurable) (secondMeasurable setMeasurable))

/-- Pairing each side of a measurable sum with a measurable value is
measurable. Its function is a pattern in `selector` and `captured`, so `apply`
finds both, where `MeasurableMap.comp` would split the `Sum.elim` wrongly. -/
theorem MeasurableMap.distribute {source : Space α} {left : Space β} {right : Space γ}
    {parameter : Space δ} {selector : α → Sum β γ} {captured : α → δ}
    (selectorMeasurable : MeasurableMap source (Space.sum left right) selector)
    (capturedMeasurable : MeasurableMap source parameter captured) :
    MeasurableMap source
      (Space.sum (Space.product left parameter) (Space.product right parameter))
      (fun value => Sum.elim (fun inner => Sum.inl (inner, captured value))
        (fun inner => Sum.inr (inner, captured value)) (selector value)) :=
  MeasurableMap.comp (Space.distribute_sum_measurable left right parameter)
    (Space.pair_measurable selectorMeasurable capturedMeasurable)

end

end Probability.Measure

