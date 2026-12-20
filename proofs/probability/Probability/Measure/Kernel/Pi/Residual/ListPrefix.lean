module

public import Probability.Measure.Kernel.Pi.Residual.Prefix
public import Probability.Measure.Space.List
import Probability.Measure.Equivalence.Preserving
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.Transport
import Probability.Measure.Integral.Density.Change

set_option autoImplicit false

namespace Probability.Measure.Kernel.Residual

public section

open Probability.Real

universe u v

variable {α : Type u} {β : Type v} {source : Space α} {target : Space β}

@[expose] def listClamp (values : List β) : Masked Nat β :=
  fun key => ListSpace.coordinate key values

theorem listClamp_measurable :
    MeasurableMap (Space.list target) (maskedSpace Nat target) listClamp :=
  Space.pi_measurable fun key => ListSpace.coordinate_measurable target key

theorem listClamp_below {values : List β} {key : Nat} (below : key < values.length) :
    listClamp values key = Sum.inr values[key] := by
  induction values generalizing key with
  | nil => exact (Nat.not_lt_zero key below).elim
  | cons head tail induction =>
      cases key with
      | zero => rfl
      | succ key => exact induction (Nat.lt_of_succ_lt_succ below)

theorem listClamp_above {values : List β} {key : Nat} (above : values.length ≤ key) :
    listClamp values key = Sum.inl () := by
  induction values generalizing key with
  | nil => cases key <;> rfl
  | cons head tail induction =>
      cases key with
      | zero => exact (Nat.not_succ_le_zero _ above).elim
      | succ key => exact induction (Nat.le_of_succ_le_succ above)

theorem listClamp_naturalPrefix (values : List β) : NaturalPrefix values.length (listClamp values) :=
  ⟨fun key below => ⟨values[key], listClamp_below below⟩, fun _ above => listClamp_above above⟩

theorem listClamp_lower (values : List β) :
    lowerClamp WellOrder.nat (fun key => key) values.length (listClamp values) = listClamp values :=
  (listClamp_naturalPrefix values).lowerClamp

theorem listClamp_snoc (values : List β) (value : β) :
    listClamp (values ++ [value]) = pin values.length value (listClamp values) := by
  induction values with
  | nil =>
      funext key
      cases key <;> simp [listClamp, ListSpace.coordinate, pin]
  | cons head tail induction =>
      funext key
      cases key with
      | zero => simp [listClamp, ListSpace.coordinate, pin]
      | succ key =>
          by_cases same : key = tail.length
          · simpa [listClamp, ListSpace.coordinate, pin, same] using congrFun induction key
          · simpa [listClamp, ListSpace.coordinate, pin, same] using congrFun induction key

theorem snocAt_measurable (values : List β) :
    MeasurableMap target (Space.list target) (fun value => values ++ [value]) := by
  induction values with
  | nil =>
      exact MeasurableMap.comp (ListSpace.cons_measurable target)
        (Space.pair_measurable (MeasurableMap.identity target)
          (MeasurableMap.constant target (Space.list target) []))
  | cons head tail induction =>
      exact MeasurableMap.comp (ListSpace.cons_measurable target)
        (Space.pair_measurable (MeasurableMap.constant target target head) induction)

@[expose] def readKeys (keys : List Nat) (table : Nat → β) : List β := keys.map table

theorem readKeys_measurable (keys : List Nat) :
    MeasurableMap (Space.pi fun _ : Nat => target) (Space.list target) (readKeys keys) := by
  induction keys with
  | nil => exact MeasurableMap.constant _ _ []
  | cons key keys induction =>
      exact MeasurableMap.comp (ListSpace.cons_measurable target)
        (Space.pair_measurable (Space.coordinate_measurable (fun _ : Nat => target) key) induction)

@[expose] def readList (count : Nat) : (Nat → β) → List β := readKeys (List.range count)

theorem readList_measurable (count : Nat) :
    MeasurableMap (Space.pi fun _ : Nat => target) (Space.list target) (readList count) :=
  readKeys_measurable (List.range count)

theorem readList_getD (count : Nat) (table : Nat → β) (fallback : β) {key : Nat}
    (below : key < count) : (readList count table).getD key fallback = table key := by
  have within : key < (readList count table).length := by
    simpa only [readList, readKeys, List.length_map, List.length_range] using below
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within]
  simp only [Option.getD_some, readList, readKeys, List.getElem_map, List.getElem_range]

theorem readKeys_from_readList (keys : List Nat) (count : Nat) (table : Nat → β)
    (fallback : β) (bounded : ∀ key ∈ keys, key < count) :
    readKeys keys table = keys.map (fun key => (readList count table).getD key fallback) := by
  apply List.map_congr_left
  intro key member
  exact (readList_getD count table fallback (bounded key member)).symm

theorem readList_agrees {values : List β} {table : Nat → β} (agrees : Agrees (listClamp values) table) :
    readList values.length table = values := by
  apply List.ext_getElem
  · exact (List.length_map _).trans List.length_range
  · intro key left right
    simp only [readList, readKeys, List.getElem_map, List.getElem_range]
    exact agrees key values[key] (listClamp_below right)

variable {keySpace : Space Nat} {body : Kernel (RecSource keySpace source target) target}

theorem residual_readList_held (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (values : List β) :
    (residual WellOrder.nat (fun key => key) keyed selection (input, listClamp values)).map
        (readList values.length) (readList_measurable values.length) =
      Measure.dirac (Space.list target) values := by
  apply Measure.ext_of_lintegral
  intro test measurable
  rw [lintegral_map _ _ _ measurable, lintegral_dirac _ _ measurable]
  have same := lintegral_residual_congr WellOrder.nat (fun key => key) keyed selection input
    (listClamp values) (measurable.comp (readList_measurable values.length))
    (ENNRealMeasurable.constant _ (test values))
    (fun table agrees => congrArg test (readList_agrees agrees))
  rw [same, lintegral_const,
    (residual_probability WellOrder.nat (fun key => key) keyed selection _).univ_eq_one,
    ENNReal.mul_one]

theorem residual_readList_of_steps (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (step : Nat → Kernel (Space.list target) (Space.list target))
    (stepLaw : ∀ values : List β,
      step values.length values = (body (values.length, listClamp values, input)).map
        (fun value => values ++ [value]) (snocAt_measurable values))
    (start : List β) (count : Nat) :
    (residual WellOrder.nat (fun key => key) keyed selection (input, listClamp start)).map
        (readList (start.length + count)) (readList_measurable (start.length + count)) =
      foldList step (List.range' start.length count) start := by
  induction count generalizing start with
  | zero =>
      rw [Nat.add_zero, residual_readList_held,
        show List.range' start.length 0 = [] from rfl, foldList_nil, deterministic_apply]
  | succ count induction =>
      have countEqual : start.length + (count + 1) = (start.length + 1) + count := by
        rw [Nat.add_comm count 1, Nat.add_assoc]
      rw [countEqual, residual_unfold WellOrder.nat (fun key => key) keyed selection input
        (listClamp start) start.length (listClamp_above (Nat.le_refl _))
        (listClamp_naturalPrefix start).1, listClamp_lower, Measure.map_bind]
      rw [show List.range' start.length (count + 1) =
        start.length :: List.range' (start.length + 1) count from rfl,
        foldList_cons, comp_apply, stepLaw start, Measure.bind_map]
      congr 1
      apply Kernel.ext
      intro value
      rw [map_apply, precomp_apply]
      change (residual WellOrder.nat (fun key => key) keyed selection
        (input, pin start.length value (listClamp start))).map
        (readList (start.length + 1 + count)) (readList_measurable _) = _
      have next := induction (start ++ [value])
      simpa only [List.length_append, List.length_singleton, listClamp_snoc] using next

theorem residual_readList_observe_of_steps (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (step : Nat → Kernel (Space.list target) (Space.list target))
    (stepLaw : ∀ values : List β,
      step values.length values = (body (values.length, listClamp values, input)).map
        (fun value => values ++ [value]) (snocAt_measurable values))
    (start : List β) (count : Nat) (weight : List β → ENNReal)
    (measurable : ENNRealMeasurable (Space.list target) weight) :
    ((residual WellOrder.nat (fun key => key) keyed selection (input, listClamp start)).withDensity
        (fun table => weight (readList (start.length + count) table))).map
        (readList (start.length + count)) (readList_measurable (start.length + count)) =
      (foldList step (List.range' start.length count) start).withDensity weight := by
  rw [Measure.map_withDensity _ _ _ measurable,
    residual_readList_of_steps keyed selection input step stepLaw start count]

end

end Probability.Measure.Kernel.Residual
