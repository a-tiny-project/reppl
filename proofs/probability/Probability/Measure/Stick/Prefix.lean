module

public import Probability.Measure.Stick.Allocation
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Product.Countable

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.PitmanYor

private theorem snoc_induction {P : List Nat → Prop} (nil : P [])
    (snoc : ∀ rest last, P rest → P (rest ++ [last])) (items : List Nat) : P items := by
  have reversed : ∀ rest : List Nat, P rest.reverse := by
    intro rest
    induction rest with
    | nil => exact nil
    | cons last rest induction =>
      simpa only [List.reverse_cons] using snoc rest.reverse last induction
  simpa only [List.reverse_reverse] using reversed items.reverse

theorem firstUse_append_extends (left right : List Nat) :
    ∃ suffix, firstUse (left ++ right) = firstUse left ++ suffix := by
  induction right using snoc_induction with
  | nil => exact ⟨[], by simp⟩
  | snoc right last induction =>
    obtain ⟨suffix, same⟩ := induction
    rw [← List.append_assoc, firstUse_append]
    split
    · exact ⟨suffix, same⟩
    · exact ⟨suffix ++ [last], by rw [same, List.append_assoc]⟩

theorem firstUse_append_take (left right : List Nat) :
    (firstUse (left ++ right)).take (firstUse left).length = firstUse left := by
  obtain ⟨suffix, same⟩ := firstUse_append_extends left right
  rw [same, List.take_left]

theorem canon_append_extends (left right : List Nat) :
    ∃ suffix, canon (left ++ right) = canon left ++ suffix := by
  induction right using snoc_induction with
  | nil => exact ⟨[], by simp⟩
  | snoc right last induction =>
    obtain ⟨suffix, same⟩ := induction
    exact ⟨suffix ++ [(firstUse (left ++ right)).idxOf last], by
      rw [← List.append_assoc, canon_snoc, same, List.append_assoc]⟩

theorem canon_append_take (left right : List Nat) :
    (canon (left ++ right)).take left.length = canon left := by
  obtain ⟨suffix, same⟩ := canon_append_extends left right
  rw [← canon_length left, same, List.take_left]

theorem canon_take (count : Nat) (history : List Nat) :
    canon (history.take count) = (canon history).take count := by
  have projected := canon_append_take (history.take count) (history.drop count)
  rw [List.take_append_drop, List.length_take] at projected
  by_cases enough : count ≤ history.length
  · simpa only [Nat.min_eq_left enough] using projected.symm
  · have longer : history.length ≤ count := Nat.le_of_lt (Nat.lt_of_not_ge enough)
    rw [List.take_of_length_le longer, List.take_of_length_le (by rw [canon_length]; exact longer)]

theorem firstUse_take (count : Nat) (history : List Nat) :
    firstUse (history.take count) =
      (firstUse history).take (tables ((canon history).take count)) := by
  have projected := firstUse_append_take (history.take count) (history.drop count)
  rw [List.take_append_drop] at projected
  rw [← canon_take, (canon_valid (history.take count)).2]
  exact projected.symm

end Probability.Measure.Exchangeable.PitmanYor

namespace Probability.Measure.Stick

open Exchangeable.PitmanYor

universe u

variable {α : Type u}

def markedPrefix (count : Nat) (view : List Nat × List α) : List Nat × List α :=
  (view.1.take count, view.2.take (tables (view.1.take count)))

theorem markedPrefix_raw (count : Nat) (history : List Nat) (table : Nat → α) :
    markedPrefix count (canon history, readAtoms (firstUse history) table) =
      (canon (history.take count), readAtoms (firstUse (history.take count)) table) := by
  unfold markedPrefix readAtoms
  rw [← List.map_take, ← firstUse_take, canon_take]

end Probability.Measure.Stick

namespace Probability.Measure.ListSpace

universe u

variable {α : Type u}

theorem coordinate_take (count index : Nat) (values : List α) :
    coordinate index (values.take count) =
      if index < count then coordinate index values else Sum.inl () := by
  induction values generalizing index count with
  | nil => simp [coordinate]
  | cons head tail induction =>
    cases count with
    | zero => simp [coordinate]
    | succ count =>
      cases index with
      | zero => simp [coordinate]
      | succ index => simpa [coordinate] using induction count index

theorem take_measurable (element : Space α) (count : Nat) :
    MeasurableMap (Space.list element) (Space.list element) (List.take count) := by
  apply measurable
  · simp only [List.length_take]
    exact MeasurableMap.comp (MeasurableMap.from_discrete _ (fun length => min count length))
      (length_measurable element)
  · intro index
    simp only [coordinate_take]
    split
    · exact coordinate_measurable element index
    · exact MeasurableMap.constant _ _ _

theorem take_count_measurable (element : Space α) :
    MeasurableMap (Space.product (Space.discrete Nat) (Space.list element))
      (Space.list element) (fun input => input.2.take input.1) := by
  exact MeasurableMap.uncurry_of_countable_first id (fun _ _ same => same)
    (take_measurable element)

end Probability.Measure.ListSpace

namespace Probability.Measure.Stick

universe u v w x

theorem markedPrefix_measurable {α : Type u} (space : Space α) (count : Nat) :
    MeasurableMap (Space.product (Space.discrete (List Nat)) (Space.list space))
      (Space.product (Space.discrete (List Nat)) (Space.list space)) (markedPrefix count) := by
  apply Space.pair_measurable
  · exact MeasurableMap.comp (MeasurableMap.from_discrete _ (List.take count))
      (Space.first_measurable _ _)
  · exact MeasurableMap.comp (ListSpace.take_count_measurable space)
      (Space.pair_measurable
        (MeasurableMap.comp (MeasurableMap.from_discrete _ (fun labels : List Nat =>
          Exchangeable.PitmanYor.tables (labels.take count))) (Space.first_measurable _ _))
        (Space.second_measurable _ _))

end Probability.Measure.Stick


namespace Probability.Measure.Stick

open Probability.Real

theorem allocationKernel_take_succ {α : Type} {space : Space α}
    (breaks : Break space) (count : Nat) (point : Nat → α)
    (exhausted : ENNReal.tsum (weight breaks point) = ENNReal.one) :
    (allocationKernel breaks (count + 1) point).map (List.take count)
        (MeasurableMap.from_discrete _ _) = allocationKernel breaks count point := by
  classical
  apply Measure.ext
  intro region measured
  rw [Measure.map_apply _ _ _ measured, allocationKernel_apply, allocationKernel_apply]
  change overHistories count (fun history => ENNReal.tsum fun atom =>
    if region ((history ++ [atom]).take count) then drawMass (weight breaks point) (history ++ [atom])
      else ENNReal.zero) = _
  apply overHistories_congr
  intro history length
  have truncated (atom : Nat) : (history ++ [atom]).take count = history := by
    rw [← length, List.take_left]
  simp only [truncated, drawMass_snoc]
  by_cases member : region history
  · simp only [member, ite_true]
    rw [ENNReal.tsum_mul_left, exhausted, ENNReal.mul_one]
  · simp only [member, ite_false, ENNReal.tsum_zero]

theorem allocationKernel_take {α : Type} {space : Space α}
    (breaks : Break space) (count : Nat) (point : Nat → α)
    (exhausted : ENNReal.tsum (weight breaks point) = ENNReal.one) :
    ∀ prefixLength, prefixLength ≤ count →
      (allocationKernel breaks count point).map (List.take prefixLength)
        (MeasurableMap.from_discrete _ _) = allocationKernel breaks prefixLength point := by
  classical
  induction count with
  | zero =>
    intro prefixLength bounded
    have same : prefixLength = 0 := by omega
    subst same
    apply Measure.ext
    intro region measured
    rw [Measure.map_apply _ _ _ measured, allocationKernel_apply, allocationKernel_apply]
    rfl
  | succ count induction =>
    intro prefixLength bounded
    by_cases equal : prefixLength = count + 1
    · subst equal
      apply Measure.ext
      intro region measured
      rw [Measure.map_apply _ _ _ measured, allocationKernel_apply, allocationKernel_apply]
      apply overHistories_congr
      intro history length
      change (if region (history.take (count + 1)) then _ else _) = _
      rw [List.take_of_length_le (by omega)]
    · have bounded' : prefixLength ≤ count := by omega
      rw [← induction prefixLength bounded', ← allocationKernel_take_succ breaks count point exhausted,
        Measure.map_comp]
      apply Measure.map_congr_function
      funext history
      simp only [List.take_take, Nat.min_eq_left bounded']

theorem allocation_take {α : Type} {space : Space α}
    (breaks : Break space) (table : Measure (Space.pi fun _ : Nat => space))
    (exhausted : table.AE (fun point => ENNReal.tsum (weight breaks point) = ENNReal.one))
    (count prefixLength : Nat) (bounded : prefixLength ≤ count) :
    (allocation breaks table count).map (List.take prefixLength)
        (MeasurableMap.from_discrete _ _) = allocation breaks table prefixLength := by
  unfold allocation
  rw [Measure.map_bind]
  exact Measure.bind_congr_ae table (exhausted.mono fun point good =>
    allocationKernel_take breaks count point good prefixLength bounded)

end Probability.Measure.Stick
namespace Probability.Measure.Stick

open Probability.Real

universe u

theorem rawHistoryAtoms_prefix {α : Type u} {space : Space α}
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) (history : List Nat) :
    (rawHistoryAtoms table (fun _ _ => ENNReal.one) history).map (markedPrefix count)
        (markedPrefix_measurable space count) =
      rawHistoryAtoms table (fun _ _ => ENNReal.one) (history.take count) := by
  change (((table.withDensity (fun _ => ENNReal.one)).map
    (readAtoms (Exchangeable.PitmanYor.firstUse history)) _).map
    (fun atoms => (Exchangeable.PitmanYor.canon history, atoms)) _).map _ _ = _
  rw [Measure.withDensity_one, Measure.map_comp, Measure.map_comp]
  change _ = ((table.withDensity (fun _ => ENNReal.one)).map _ _).map _ _
  rw [Measure.withDensity_one, Measure.map_comp]
  apply Measure.map_congr_function
  funext point
  exact markedPrefix_raw count history point
  all_goals exact Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _)

 noncomputable def markedLaw {α : Type} {space : Space α} {β : Type u} {atomSpace : Space β}
    (breaks : Break space) (sticks : Measure (Space.pi fun _ : Nat => space))
    (atoms : Measure (Space.pi fun _ : Nat => atomSpace)) (count : Nat) :
    Measure (Space.product (Space.discrete (List Nat)) (Space.list atomSpace)) :=
  (allocation breaks sticks count).bind (rawHistoryAtoms atoms (fun _ _ => ENNReal.one))

theorem marked_prefix_consistent {α : Type} {space : Space α} {β : Type u} {atomSpace : Space β}
    (breaks : Break space) (sticks : Measure (Space.pi fun _ : Nat => space))
    (atoms : Measure (Space.pi fun _ : Nat => atomSpace))
    (exhausted : sticks.AE (fun point => ENNReal.tsum (weight breaks point) = ENNReal.one))
    (count prefixLength : Nat) (bounded : prefixLength ≤ count) :
    (markedLaw breaks sticks atoms count).map (markedPrefix prefixLength)
        (markedPrefix_measurable atomSpace prefixLength) =
      markedLaw breaks sticks atoms prefixLength := by
  unfold markedLaw
  rw [Measure.map_bind, ← allocation_take breaks sticks exhausted count prefixLength bounded,
    Measure.bind_map]
  congr 1
  apply Kernel.ext
  intro history
  exact rawHistoryAtoms_prefix atoms prefixLength history

end Probability.Measure.Stick
