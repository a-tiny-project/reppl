module

public import Probability.Measure.Uniform.Band
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Lebesgue.Measure
public import Probability.Measure.Additive.Restrict

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.UniformPartition

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

noncomputable def smaller (upper threshold : Carrier) : Carrier :=
  open Classical in if Dedekind.lt upper threshold then upper else threshold

noncomputable def larger (lower threshold : Carrier) : Carrier :=
  open Classical in if Dedekind.lt lower threshold then threshold else lower

theorem smaller_left {first second : Carrier} (order : Dedekind.le first second) :
    smaller first second = first := by
  unfold smaller
  split
  · rfl
  · rename_i reverse
    exact Dedekind.le_antisymm (not_lt_iff_le.mp reverse) order

theorem smaller_right {first second : Carrier} (order : Dedekind.le second first) :
    smaller first second = second := by
  unfold smaller
  split
  · rename_i less
    exact absurd order (Dedekind.not_le_of_lt less)
  · rfl

theorem larger_left {first second : Carrier} (order : Dedekind.le second first) :
    larger first second = first := by
  unfold larger
  split
  · rename_i less
    exact absurd order (Dedekind.not_le_of_lt less)
  · rfl

theorem larger_right {first second : Carrier} (order : Dedekind.le first second) :
    larger first second = second := by
  unfold larger
  split
  · rfl
  · rename_i reverse
    exact Dedekind.le_antisymm order (not_lt_iff_le.mp reverse)

theorem le_smaller_iff {value first second : Carrier} :
    Dedekind.le value (smaller first second) ↔
      Dedekind.le value first ∧ Dedekind.le value second := by
  rcases Dedekind.le_total first second with order | order
  · rw [smaller_left order]
    exact ⟨fun below => ⟨below, Dedekind.le_trans below order⟩, fun both => both.1⟩
  · rw [smaller_right order]
    exact ⟨fun below => ⟨Dedekind.le_trans below order, below⟩, fun both => both.2⟩

theorem lt_smaller_iff {value first second : Carrier} :
    Dedekind.lt value (smaller first second) ↔
      Dedekind.lt value first ∧ Dedekind.lt value second := by
  rcases Dedekind.le_total first second with order | order
  · rw [smaller_left order]
    exact ⟨fun below => ⟨below, Dedekind.lt_of_lt_of_le below order⟩, fun both => both.1⟩
  · rw [smaller_right order]
    exact ⟨fun below => ⟨Dedekind.lt_of_lt_of_le below order, below⟩, fun both => both.2⟩

theorem larger_le_iff {value first second : Carrier} :
    Dedekind.le (larger first second) value ↔
      Dedekind.le first value ∧ Dedekind.le second value := by
  rcases Dedekind.le_total first second with order | order
  · rw [larger_right order]
    exact ⟨fun above => ⟨Dedekind.le_trans order above, above⟩, fun both => both.2⟩
  · rw [larger_left order]
    exact ⟨fun above => ⟨above, Dedekind.le_trans order above⟩, fun both => both.1⟩

theorem smaller_le_left (first second : Carrier) : Dedekind.le (smaller first second) first :=
  (le_smaller_iff.mp (Dedekind.le_refl _)).1

theorem left_le_larger (first second : Carrier) : Dedekind.le first (larger first second) :=
  (larger_le_iff.mp (Dedekind.le_refl _)).1

theorem smaller_smaller_swap (first second third : Carrier) :
    smaller (smaller first second) third = smaller (smaller first third) second := by
  have swap : ∀ first second third : Carrier,
      Dedekind.le (smaller (smaller first second) third)
        (smaller (smaller first third) second) := by
    intro first second third
    obtain ⟨inner, last⟩ := le_smaller_iff.mp (Dedekind.le_refl (smaller (smaller first second) third))
    obtain ⟨head, middle⟩ := le_smaller_iff.mp inner
    exact le_smaller_iff.mpr ⟨le_smaller_iff.mpr ⟨head, last⟩, middle⟩
  exact Dedekind.le_antisymm (swap first second third) (swap first third second)

theorem larger_larger_swap (first second third : Carrier) :
    larger (larger first second) third = larger (larger first third) second := by
  have swap : ∀ first second third : Carrier,
      Dedekind.le (larger (larger first third) second) (larger (larger first second) third) := by
    intro first second third
    obtain ⟨inner, last⟩ := larger_le_iff.mp (Dedekind.le_refl (larger (larger first second) third))
    obtain ⟨head, middle⟩ := larger_le_iff.mp inner
    exact larger_le_iff.mpr ⟨larger_le_iff.mpr ⟨head, last⟩, middle⟩
  exact Dedekind.le_antisymm (swap first third second) (swap first second third)

theorem uniform01_band (lower upper : Carrier) (lowerNonnegative : Dedekind.le Dedekind.zero lower)
    (ordered : Dedekind.le lower upper) (atMostOne : Dedekind.le upper Dedekind.one) :
    uniform01 (unitBand lower upper) = ENNReal.ofReal (Dedekind.sub upper lower) := by
  have below : Set.inter (fun value : UnitInterval => Dedekind.lt value.val upper)
        (fun value => Dedekind.lt value.val lower) = fun value => Dedekind.lt value.val lower := by
    apply Set.ext
    intro value
    exact ⟨fun member => member.2, fun member => ⟨Dedekind.lt_of_lt_of_le member ordered, member⟩⟩
  have band : Set.difference (fun value : UnitInterval => Dedekind.lt value.val upper)
        (fun value => Dedekind.lt value.val lower) = unitBand lower upper := by
    apply Set.ext
    intro value
    exact ⟨fun member => ⟨not_lt_iff_le.mp member.2, member.1⟩,
      fun member => ⟨member.2, not_lt_iff_le.mpr member.1⟩⟩
  have partition := uniform01.inter_add_difference
    (fun value : UnitInterval => Dedekind.lt value.val upper)
    (right := fun value => Dedekind.lt value.val lower)
    (unitInclusion_measurable (measurable_iio lower))
  rw [below, band, uniform01_real_initial _ atMostOne,
    uniform01_real_initial _ (Dedekind.le_trans ordered atMostOne)] at partition
  apply ENNReal.add_left_cancel_of_finite (ENNReal.ofReal_finite lower)
  rw [partition, ← ENNReal.ofReal_add lowerNonnegative (Dedekind.sub_nonnegative ordered),
    Dedekind.add_sub_cancel]

theorem lintegral_restrict_congr {space : Probability.Measure.Space UnitInterval}
    (measure : Measure space) {region : Set UnitInterval} (measurable : space.Measurable region)
    {left right : UnitInterval → ENNReal}
    (agree : ∀ point, region point → left point = right point) :
    lintegral (measure.restrict region) left = lintegral (measure.restrict region) right := by
  rw [← lintegral_indicator measure region measurable,
    ← lintegral_indicator measure region measurable]
  apply lintegral_congr
  intro point
  by_cases member : region point
  · rw [ennrealIndicator_of_mem member, ennrealIndicator_of_mem member, agree point member]
  · rw [ennrealIndicator_of_not_mem member, ennrealIndicator_of_not_mem member]

theorem restrict_unitBand_split (lower upper threshold : Carrier) :
    uniform01.restrict (unitBand lower upper) =
      Measure.add (uniform01.restrict (unitBand lower (smaller upper threshold)))
        (uniform01.restrict (unitBand (larger lower threshold) upper)) := by
  have cut := unitInclusion_measurable (measurable_iio threshold)
  rw [← (uniform01.restrict (unitBand lower upper)).restrict_add_complement cut,
    uniform01.restrict_restrict _ cut, uniform01.restrict_restrict _ (unitBorel.complement cut)]
  congr 2
  · apply Set.ext
    intro value
    exact ⟨fun member => ⟨member.2.1, lt_smaller_iff.mpr ⟨member.2.2, member.1⟩⟩,
      fun member => ⟨(lt_smaller_iff.mp member.2).2, member.1, (lt_smaller_iff.mp member.2).1⟩⟩
  · apply Set.ext
    intro value
    exact ⟨fun member => ⟨larger_le_iff.mpr ⟨member.2.1, not_lt_iff_le.mp member.1⟩, member.2.2⟩,
      fun member =>
        ⟨not_lt_iff_le.mpr (larger_le_iff.mp member.1).2, (larger_le_iff.mp member.1).1, member.2⟩⟩

theorem uniform01_restrict_unit :
    Probability.Measure.Real.uniform01.restrict
        (Probability.Measure.Real.unitBand Dedekind.zero Dedekind.one) =
      Probability.Measure.Real.uniform01 := by
  apply Probability.Measure.Real.uniform01.restrict_eq_self_of_complement_null
  have positive : Dedekind.le Dedekind.zero Dedekind.one := by
    rw [← Dedekind.ofRat_zero, ← Dedekind.ofRat_one]
    exact (Dedekind.ofRat_le_iff 0 1).mpr (by decide)
  let top : Probability.Measure.Real.UnitInterval := ⟨Dedekind.one, positive, Dedekind.le_refl _⟩
  apply Probability.Measure.Measure.NullSet.mono (Probability.Measure.Real.uniform01_singleton top)
  intro value outside
  apply Subtype.ext
  exact Dedekind.le_antisymm value.property.2
    (Probability.Measure.Real.not_lt_iff_le.mp fun below => outside ⟨value.property.1, below⟩)

end RePPL.Ch.Carrier.UniformPartition

namespace RePPL.Ch.Carrier.UniformPartition

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

inductive Tree (α : Type) where
  | leaf (value : α)
  | branch (threshold : Carrier) (below above : Tree α)

noncomputable def Tree.at {α : Type} : Tree α → UnitInterval → α
  | .leaf value, _ => value
  | .branch threshold below above, point =>
      open Classical in if Dedekind.lt point.val threshold then below.at point else above.at point

noncomputable def Tree.integral {α : Type} (test : α → ENNReal) :
    Tree α → Carrier → Carrier → ENNReal
  | .leaf value, lower, upper =>
      ENNReal.mul (ENNReal.ofReal (Dedekind.sub upper lower)) (test value)
  | .branch threshold below above, lower, upper =>
      ENNReal.add (below.integral test lower (smaller upper threshold))
        (above.integral test (larger lower threshold) upper)

theorem uniform01_band_width (lower upper : Carrier)
    (lowerNonnegative : Dedekind.le Dedekind.zero lower)
    (atMostOne : Dedekind.le upper Dedekind.one) :
    uniform01 (unitBand lower upper) = ENNReal.ofReal (Dedekind.sub upper lower) := by
  by_cases ordered : Dedekind.le lower upper
  · exact uniform01_band lower upper lowerNonnegative ordered atMostOne
  · have reverse := Dedekind.le_of_not_le ordered
    rw [unitBand_empty reverse, uniform01.toOuterMeasure.empty]
    apply Eq.symm
    apply ENNReal.ofReal_eq_zero_iff.mpr
    have shifted := Dedekind.add_le_add_right_iff (shift := Dedekind.neg lower) |>.mpr reverse
    simpa only [Dedekind.add_neg, ← Dedekind.sub_eq_add_neg] using shifted

theorem Tree.measurable {α : Type} (space : Space α) (tree : Tree α) :
    MeasurableMap unitBorel space tree.at := by
  induction tree with
  | leaf value => exact MeasurableMap.constant _ _ _
  | branch threshold below above belowIH aboveIH =>
      intro set measurable
      have first := belowIH measurable
      have second := aboveIH measurable
      have cut := unitInclusion_measurable (measurable_iio threshold)
      have same : Set.preimage (Tree.branch threshold below above).at set =
          Set.union
            (Set.inter (fun point : UnitInterval => Dedekind.lt point.val threshold)
              (Set.preimage below.at set))
            (Set.inter
              (Set.complement (fun point : UnitInterval => Dedekind.lt point.val threshold))
              (Set.preimage above.at set)) := by
        apply Set.ext
        intro point
        classical
        by_cases tested : Dedekind.lt point.val threshold <;>
          simp [Tree.at, Set.preimage, Set.union, Set.inter, Set.complement, tested]
      rw [same]
      exact unitBorel.union (unitBorel.inter cut first)
        (unitBorel.inter (unitBorel.complement cut) second)

theorem Tree.integrate_law {α : Type} (test : α → ENNReal) :
    (tree : Tree α) →
      ∀ (lower upper : Carrier),
        Dedekind.le Dedekind.zero lower →
          Dedekind.le upper Dedekind.one →
          lintegral (uniform01.restrict (unitBand lower upper))
              (fun point => test (tree.at point)) = tree.integral test lower upper
  | .leaf value, lower, upper, nonnegative, atMostOne => by
      change lintegral _ (fun _ => test value) = _
      rw [lintegral_const, Measure.restrict_apply_univ,
        uniform01_band_width _ _ nonnegative atMostOne]
      exact ENNReal.mul_comm _ _
  | .branch threshold below above, lower, upper, nonnegative, atMostOne => by
      have lowHalf : lintegral (uniform01.restrict (unitBand lower (smaller upper threshold)))
            (fun point => test ((Tree.branch threshold below above).at point)) =
          lintegral (uniform01.restrict (unitBand lower (smaller upper threshold)))
            (fun point => test (below.at point)) :=
        lintegral_restrict_congr uniform01 (unitBand_measurable _ _)
          fun point member => by rw [Tree.at, ite_eq_left (lt_smaller_iff.mp member.2).2]
      have highHalf : lintegral (uniform01.restrict (unitBand (larger lower threshold) upper))
            (fun point => test ((Tree.branch threshold below above).at point)) =
          lintegral (uniform01.restrict (unitBand (larger lower threshold) upper))
            (fun point => test (above.at point)) :=
        lintegral_restrict_congr uniform01 (unitBand_measurable _ _)
          fun point member => by
            rw [Tree.at, ite_eq_right (not_lt_iff_le.mpr (larger_le_iff.mp member.1).2)]
      rw [restrict_unitBand_split, lintegral_add_measure, lowHalf, highHalf,
        below.integrate_law test lower (smaller upper threshold) nonnegative
          (Dedekind.le_trans (smaller_le_left _ _) atMostOne),
        above.integrate_law test (larger lower threshold) upper
          (Dedekind.le_trans nonnegative (left_le_larger _ _)) atMostOne]
      rfl

theorem Tree.lintegral_unit {α : Type} (test : α → ENNReal) (tree : Tree α) :
    lintegral uniform01 (fun point => test (tree.at point)) =
      tree.integral test Dedekind.zero Dedekind.one := by
  rw [← uniform01_restrict_unit]
  exact tree.integrate_law test _ _ (Dedekind.le_refl _) (Dedekind.le_refl _)

end RePPL.Ch.Carrier.UniformPartition
