module

public import Probability.Measure.Stick.Sticks
public import Probability.Measure.AlmostEverywhere.Transport

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Pi.Stopping

open Probability.Real Probability.Measure Probability.Measure.Pi Probability.Measure.Stick

variable {α : Type} {space : Space α}

noncomputable def stops (hit : Set α) (hitMeasurable : space.Measurable hit) : Break space where
  take := ennrealIndicator hit fun _ => ENNReal.one
  pass := ennrealIndicator (Set.complement hit) fun _ => ENNReal.one
  take_measurable := (ENNRealMeasurable.constant _ _).indicator hitMeasurable
  pass_measurable := (ENNRealMeasurable.constant _ _).indicator (space.complement hitMeasurable)
  total := by
    intro value
    classical
    by_cases inside : hit value
    · rw [ennrealIndicator_of_mem inside,
        ennrealIndicator_of_not_mem (region := Set.complement hit) (fun outside => outside inside),
        ENNReal.add_zero]
    · rw [ennrealIndicator_of_not_mem inside,
        ennrealIndicator_of_mem (region := Set.complement hit) inside, ENNReal.zero_add]

theorem weight_zero {hit : Set α} (hitMeasurable : space.Measurable hit) (point : Nat → α)
    (never : ∀ key, ¬hit (point key)) (atom : Nat) :
    weight (stops hit hitMeasurable) point atom = ENNReal.zero := by
  induction atom generalizing point with
  | zero =>
      change ennrealIndicator hit (fun _ => ENNReal.one) (point 0) = ENNReal.zero
      exact ennrealIndicator_of_not_mem (never 0)
  | succ atom induction =>
      rw [weight, induction (tail point) fun key => never (key + 1), ENNReal.mul_zero]

theorem pass_moment {hit : Set α} (hitMeasurable : space.Measurable hit)
    (laws : Nat → Measure space) (start : Nat) :
    stickMoment (stops hit hitMeasurable) laws start 0 1 = laws start (Set.complement hit) := by
  have whole : Set.inter Set.univ (Set.complement hit) = Set.complement hit :=
    Set.ext fun _ => ⟨fun both => both.2, fun outside => ⟨trivial, outside⟩⟩
  unfold stickMoment
  simp only [ENNReal.pow_zero, ENNReal.pow_succ, ENNReal.one_mul, ENNReal.mul_one]
  change lintegral (laws start) (ennrealIndicator (Set.complement hit) fun _ => ENNReal.one) = _
  rw [lintegral_indicator _ _ (space.complement hitMeasurable), lintegral_const, ENNReal.one_mul,
    Measure.restrict_apply _ _ space.univ, whole]

variable {table : Measure (Space.pi fun _ : Nat => space)} {laws : Nat → Measure space}

theorem ae_hits (product : IsProduct table laws) {hit : Set α}
    (hitMeasurable : space.Measurable hit) {ratio : ENNReal}
    (belowOne : ENNReal.lt ratio ENNReal.one)
    (seldom : ∀ key, ENNReal.le (laws key (Set.complement hit)) ratio) :
    table.AE fun point => ∀ start, ∃ index, start ≤ index ∧ hit (point index) := by
  rw [Measure.ae_all_iff]
  intro start
  have sums := weights_sum_one_of_uniform (startAt_product product start)
    (stops hit hitMeasurable) belowOne fun key => by
      rw [pass_moment]
      exact seldom (start + key)
  have pulled := Measure.AE.of_map (fun (point : Nat → α) key => point (start + key))
    (Space.pi_reindex (fun _ : Nat => space) (fun key => start + key)) sums
  refine pulled.mono fun point total => ?_
  apply Classical.byContradiction
  intro none
  have zero := weight_zero hitMeasurable (fun key => point (start + key))
    fun key inside => none ⟨start + key, Nat.le_add_right start key, inside⟩
  have whole : ENNReal.tsum (weight (stops hit hitMeasurable) fun key => point (start + key)) =
      ENNReal.one := total
  rw [funext zero, ENNReal.tsum_zero] at whole
  exact ENNReal.one_ne_zero whole.symm

theorem ae_stops {ρ γ β : Type} {cell : Space β}
    {rows : Measure (Space.pi fun _ : ρ => Space.pi fun _ : γ => cell)}
    {rowLaws : ρ → Measure (Space.pi fun _ : γ => cell)}
    (product : IsProduct rows rowLaws) {stop : Set β} (stopMeasurable : cell.Measurable stop)
    {ratio : ENNReal} (belowOne : ENNReal.lt ratio ENNReal.one)
    (seldom : ∀ row column,
      ENNReal.le (rowLaws row (Set.complement fun values => stop (values column))) ratio)
    (enumerate : Nat → ρ) (enumerateInjective : Function.Injective enumerate)
    (encode : γ → Nat) (encodeInjective : Function.Injective encode) :
    rows.AE fun table => ∀ column start, ∃ index,
      start ≤ index ∧ stop (table (enumerate index) column) := by
  have each (column : γ) : rows.AE fun table => ∀ start, ∃ index,
      start ≤ index ∧ stop (table (enumerate index) column) :=
    Measure.AE.of_map (fun (table : ρ → γ → β) key => table (enumerate key))
      (Space.pi_reindex (fun _ : ρ => Space.pi fun _ : γ => cell) enumerate)
      (ae_hits (product.reindex enumerate enumerateInjective)
        (hit := fun values => stop (values column))
        (Space.coordinate_measurable (fun _ : γ => cell) column stopMeasurable) belowOne
        fun key => seldom (enumerate key) column)
  have coded : rows.AE fun table => ∀ code column, encode column = code → ∀ start, ∃ index,
      start ≤ index ∧ stop (table (enumerate index) column) := by
    rw [Measure.ae_all_iff]
    intro code
    classical
    by_cases found : ∃ column, encode column = code
    · obtain ⟨column, same⟩ := found
      exact (each column).mono fun _ holds other equal =>
        encodeInjective (same.trans equal.symm) ▸ holds
    · exact Measure.ae_of_forall fun _ other equal => absurd ⟨other, equal⟩ found
  exact coded.mono fun _ all column => all (encode column) column rfl

end Probability.Measure.Pi.Stopping
