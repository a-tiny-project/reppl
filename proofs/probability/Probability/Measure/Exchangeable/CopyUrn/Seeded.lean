module

public import Probability.Measure.Exchangeable.CopyUrn.Nested

@[expose] public section

/-! The seeded urn and its tables read through a store. Above `N` seeds, the entry at index `n`
copies each earlier entry and each seed with mass one and draws fresh from the base with mass `α`
(`seededBody`). Its table is invariant under any injective re-indexing (`seededTable_comp`), and
its first entry is a draw from the seeded base, after which the rest is the seeded urn with one
more seed (`seededTable_split`).

A store shows some keys and hides the others. `heldTable` shows the shown keys at their values
and reads the hidden keys, in order, from the seeded urn whose seeds are the store's values.
Reading a hidden key draws its value from the seeded base — the count predictive — and leaves the
table shown through the store with that key shown (`lintegral_heldTable_read`). With nothing
stored, it is the urn's table (`heldTable_empty`, `seededTable_empty`). -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

open Probability.Real Probability.Measure Probability.Measure.Kernel
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

section Seeded

variable {β : Type} {target : Space β}

/-- Seeds: how many, and their values in order. -/
abbrev SeedSpace (target : Space β) : Space (Nat × (Nat → β)) :=
  Space.product (Space.discrete Nat) (Space.pi fun _ : Nat => target)

/-- The entry at `n` above `N` seeds from a pointer `c` and a fresh draw `v`: a pointer below `n`
copies that entry, one of the next `N` copies a seed, and the last draws fresh. -/
noncomputable def seatValue (c n N : Nat) (rest : Masked Nat β × (Nat → β) × β) : β :=
  if c < n then Sum.elim (fun _ => rest.2.2) id (rest.1 c)
  else if c < n + N then rest.2.1 (c - n) else rest.2.2

abbrev SeatRest (target : Space β) : Space (Masked Nat β × (Nat → β) × β) :=
  Space.product (maskedSpace Nat target) (Space.product (Space.pi fun _ : Nat => target) target)

theorem seatValue_section_measurable (c n N : Nat) :
    MeasurableMap (SeatRest target) target (seatValue c n N) := by
  unfold seatValue
  by_cases copy : c < n
  · simp only [ite_eq_left copy]
    exact MeasurableMap.comp (before := fun rest : Masked Nat β × (Nat → β) × β => (rest.1 c, rest.2.2))
      fallback_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable
          (fun _ : Nat => Space.sum (Space.discrete Unit) target) c) (Space.first_measurable _ _))
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
  · simp only [ite_eq_right copy]
    by_cases seeded : c < n + N
    · simp only [ite_eq_left seeded]
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Nat => target) (c - n))
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
    · simp only [ite_eq_right seeded]
      exact MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)

theorem seatValue_measurable :
    MeasurableMap
      (Space.product (Space.discrete Nat) (Space.product (Space.discrete Nat)
        (Space.product (Space.discrete Nat) (SeatRest target)))) target
      (fun point => seatValue point.1 point.2.1 point.2.2.1 point.2.2.2) := by
  refine MeasurableMap.uncurry_of_countable_first
    (source := Space.product (Space.discrete Nat) (Space.product (Space.discrete Nat) (SeatRest target)))
    (function := fun c (rest : Nat × Nat × (Masked Nat β × (Nat → β) × β)) =>
      seatValue c rest.1 rest.2.1 rest.2.2) id (fun _ _ equal => equal) fun c => ?_
  refine MeasurableMap.uncurry_of_countable_first
    (source := Space.product (Space.discrete Nat) (SeatRest target))
    (function := fun n (rest : Nat × (Masked Nat β × (Nat → β) × β)) =>
      seatValue c n rest.1 rest.2) id (fun _ _ equal => equal) fun n => ?_
  exact MeasurableMap.uncurry_of_countable_first (source := SeatRest target)
    (function := fun N (rest : Masked Nat β × (Nat → β) × β) => seatValue c n N rest) id
    (fun _ _ equal => equal) fun N => seatValue_section_measurable c n N

/-- The seeded urn's body input: the key, the lower table, and the seeds. -/
abbrev SeededSource (target : Space β) :=
  RecSource (Space.discrete Nat) (SeedSpace target) target

/-- The seat a pointer and a fresh draw give the entry at a key above the seeds. -/
noncomputable def seededSeat (pair : (Nat × Masked Nat β × (Nat × (Nat → β))) × (Nat × β)) : β :=
  seatValue pair.2.1 pair.1.1 pair.1.2.2.1 (pair.1.2.1, pair.1.2.2.2, pair.2.2)

theorem seededSeat_measurable :
    MeasurableMap (Space.product (SeededSource target) (Space.product (Space.discrete Nat) target))
      target seededSeat :=
  MeasurableMap.comp seatValue_measurable
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))))
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
            (Space.pair_measurable
              (MeasurableMap.comp (Space.second_measurable _ _)
                (MeasurableMap.comp (Space.second_measurable _ _)
                  (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))))
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))))))

/-- The seeded urn's choice at a key above `N` seeds: a pointer uniform over the earlier
entries and the seeds, with mass `α` on drawing fresh, beside a fresh draw from the base. -/
noncomputable def seededChoice (α : selection.Carrier) (law : Measure target)
    (lawFinite : Measure.SFinite law) :
    Kernel (SeededSource target) (Space.product (Space.discrete Nat) target) where
  toFun := fun point => Measure.prod (urnPointer α (point.1 + point.2.2.1)) law lawFinite
  measurable := fun {set} _ => by
    have adds : MeasurableMap (Space.product (Space.discrete Nat) (Space.discrete Nat))
        (Space.discrete Nat) (fun pair : Nat × Nat => pair.1 + pair.2) :=
      MeasurableMap.uncurry_of_countable_first (source := Space.discrete Nat)
        (function := fun first second : Nat => first + second) id (fun _ _ equal => equal)
        fun _ => MeasurableMap.from_discrete _ _
    have count : MeasurableMap (SeededSource target) (Space.discrete Nat)
        (fun point => point.1 + point.2.2.1) :=
      MeasurableMap.comp (before := fun point : Nat × Masked Nat β × (Nat × (Nat → β)) =>
          (point.1, point.2.2.1)) adds
        (Space.pair_measurable (Space.first_measurable _ _)
          (MeasurableMap.comp (Space.first_measurable _ _)
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
    exact (ENNRealMeasurable.from_discrete
      (fun count => Measure.prod (urnPointer α count) law lawFinite set)).comp count

theorem seededChoice_probability {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability) (point) :
    (seededChoice α law lawFinite point).IsProbability :=
  prod_probability' lawFinite (urnPointer_probability positive _) lawProbability

/-- The seeded urn's body: the entry at a key copies an earlier entry or a seed, each with mass
`1 / (n + N + α)`, or draws from the base with mass `α / (n + N + α)`. -/
noncomputable def seededBody {α : selection.Carrier} (positive : 0 < α) (law : Measure target)
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability) :
    Kernel (SeededSource target) target :=
  ((seededChoice α law lawFinite).attach
    (Kernel.IsSFinite.ofMarkov (seededChoice_probability positive lawFinite lawProbability))).map
    seededSeat seededSeat_measurable


theorem lintegral_seededBody {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (point : Nat × Masked Nat β × (Nat × (Nat → β))) {function : β → ENNReal}
    (measurable : ENNRealMeasurable target function) :
    lintegral (seededBody positive law lawFinite lawProbability point) function =
      lintegral (urnPointer α (point.1 + point.2.2.1)) fun c =>
        lintegral law fun v => function (seededSeat (point, (c, v))) := by
  unfold seededBody
  rw [Kernel.map_apply, Kernel.attach_apply, lintegral_map _ _ _ measurable,
    lintegral_map _ _ _ (measurable.comp seededSeat_measurable)]
  exact lintegral_prod _ _ _ (measurable.comp (MeasurableMap.comp seededSeat_measurable
    (Kernel.pair_left_measurable (source := SeededSource target)
      (target := Space.product (Space.discrete Nat) target) point)))

/-- At a lower table, the seeded body copies each earlier entry and each seed with mass
`1 / (n + N + α)`, and draws from the base with mass `α / (n + N + α)`. -/
theorem lintegral_seededBody_lower {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (n N : Nat) (seeds : Nat → β) (table : Nat → β) {function : β → ENNReal}
    (measurable : ENNRealMeasurable target function) :
    lintegral (seededBody positive law lawFinite lawProbability
        (n, lowerTable WellOrder.nat id n table, (N, seeds))) function =
      ENNReal.add
        (ENNReal.add
          (ENNReal.partialSum (fun j => ENNReal.mul
            (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α))) (function (table j))) n)
          (ENNReal.partialSum (fun i => ENNReal.mul
            (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α))) (function (seeds i))) N))
        (ENNReal.mul (ENNReal.ofReal (α / (((n + N : Nat) : selection.Carrier) + α)))
          (lintegral law function)) := by
  rw [lintegral_seededBody positive lawFinite lawProbability _ measurable, lintegral_urnPointer,
    ENNReal.partialSum_append]
  have constant : ∀ value : β, lintegral law (fun _ => function value) = function value := fun value => by
    rw [lintegral_const, lawProbability.univ_eq_one, ENNReal.mul_one]
  have copies : ∀ j, j < n →
      ENNReal.mul (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α)))
          (lintegral law fun v => function (seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (j, v)))) =
        ENNReal.mul (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α))) (function (table j)) := by
    intro j below
    have read : ∀ v, seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (j, v)) = table j := by
      intro v
      show (if j < n then Sum.elim (fun _ => v) id (lowerTable WellOrder.nat id n table j) else _) = _
      rw [ite_eq_left below, lowerTable_below (show WellOrder.nat.lt (id j) n from below)]
      rfl
    simp only [read]
    rw [constant]
  have seeded : ∀ i, i < N →
      ENNReal.mul (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α)))
          (lintegral law fun v => function (seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (n + i, v)))) =
        ENNReal.mul (ENNReal.ofReal (1 / (((n + N : Nat) : selection.Carrier) + α))) (function (seeds i)) := by
    intro i below
    have read : ∀ v, seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (n + i, v)) = seeds i := by
      intro v
      show (if n + i < n then _ else if n + i < n + N then seeds (n + i - n) else v) = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp only [read]
    rw [constant]
  have fresh : lintegral law (fun v => function (seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (n + N, v)))) =
      lintegral law function := by
    have read : ∀ v, seededSeat ((n, lowerTable WellOrder.nat id n table, (N, seeds)), (n + N, v)) = v := by
      intro v
      show (if n + N < n then _ else if n + N < n + N then _ else v) = v
      rw [ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _)]
    simp only [read]
  rw [fresh, partialSum_congr_below n copies, partialSum_congr_below N seeded]

/-- Point masses at the first `N` seeds. -/
noncomputable def diracSum (seeds : Nat → β) : Nat → Measure target
  | 0 => Measure.zero target
  | N + 1 => Measure.add (diracSum seeds N) (Measure.dirac target (seeds N))

theorem lintegral_diracSum (seeds : Nat → β) {function : β → ENNReal}
    (measurable : ENNRealMeasurable target function) :
    ∀ N, lintegral (diracSum (target := target) seeds N) function =
      ENNReal.partialSum (fun i => function (seeds i)) N
  | 0 => lintegral_zero_measure _
  | N + 1 => by
      rw [diracSum, lintegral_add_measure, lintegral_diracSum seeds measurable N,
        lintegral_dirac _ _ measurable]
      rfl

/-- The base above `N` seeds: the base with mass `α` beside each seed with mass one, scaled by
`1 / (N + α)`. -/
noncomputable def seededBase (α : selection.Carrier) (law : Measure target) (N : Nat)
    (seeds : Nat → β) : Measure target :=
  Measure.smul (ENNReal.ofReal (1 / ((N : selection.Carrier) + α)))
    (Measure.add (Measure.smul (ENNReal.ofReal α) law) (diracSum seeds N))

theorem lintegral_seededBase (α : selection.Carrier) (law : Measure target) (N : Nat)
    (seeds : Nat → β) {function : β → ENNReal} (measurable : ENNRealMeasurable target function) :
    lintegral (seededBase α law N seeds) function =
      ENNReal.mul (ENNReal.ofReal (1 / ((N : selection.Carrier) + α)))
        (ENNReal.add (ENNReal.mul (ENNReal.ofReal α) (lintegral law function))
          (ENNReal.partialSum (fun i => function (seeds i)) N)) := by
  rw [seededBase, lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_diracSum seeds measurable]

/-- A pointer into `N` seeds, read as a seed below `N` and as a fresh draw from `law` at `N`,
integrates as the seeded base. -/
theorem lintegral_urnPointer_seeded {α : selection.Carrier} (positive : 0 < α) (law : Measure target)
    (N : Nat) (seeds : Nat → β) {function : β → ENNReal} (measurable : ENNRealMeasurable target function) :
    lintegral (urnPointer α N) (fun j => if j < N then function (seeds j) else lintegral law function) =
      lintegral (seededBase α law N seeds) function := by
  rw [lintegral_urnPointer, lintegral_seededBase α law N seeds measurable,
    partialSum_congr_below N fun j below => by rw [ite_eq_left below],
    ite_eq_right (Nat.lt_irrefl N)]
  have count := natCast_nonnegative N
  have inverse : (0 : selection.Carrier) ≤ 1 / ((N : selection.Carrier) + α) := by
    have := share_nonnegative positive N (numerator := 1) (by grind)
    exact this
  have nonzero : (N : selection.Carrier) + α ≠ 0 := by grind
  rw [show α / ((N : selection.Carrier) + α) = 1 / ((N : selection.Carrier) + α) * α by grind,
    ← ofReal_mul' inverse (le_of_lt positive), ENNReal.mul_assoc, ENNReal.partialSum_mul_left,
    ← ENNReal.mul_add, ENNReal.add_comm]

theorem seededBase_probability {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawProbability : law.IsProbability) (N : Nat) (seeds : Nat → β) :
    (seededBase α law N seeds).IsProbability := by
  constructor
  have whole := lintegral_seededBase α law N seeds (ENNRealMeasurable.constant target ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, lintegral_const, ENNReal.one_mul,
    lawProbability.univ_eq_one, ENNReal.mul_one] at whole
  rw [whole]
  have ones : ENNReal.partialSum (fun _ => ENNReal.one) N =
      ENNReal.ofReal ((N : selection.Carrier) * 1) := by
    have each : (fun _ : Nat => ENNReal.one) = fun _ => ENNReal.ofReal (1 : selection.Carrier) := by
      funext _
      rw [← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]
    rw [each, partialSum_ofReal (fun _ => by grind) N, sumBelow_const]
  have count := natCast_nonnegative N
  have denominator := share_nonnegative positive N (numerator := 1) (by grind)
  rw [ones, ofReal_add' (by grind) (by grind), ofReal_mul' denominator (by grind)]
  have nonzero : ((N : Nat) : selection.Carrier) + α ≠ 0 := by grind
  rw [show 1 / ((N : selection.Carrier) + α) * (α + (N : selection.Carrier) * 1) = 1 by grind,
    ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]

noncomputable def seededBaseFinite {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawProbability : law.IsProbability) (N : Nat) (seeds : Nat → β) :
    Measure.SFinite (seededBase α law N seeds) :=
  Measure.SFinite.ofFinite (seededBase_probability positive lawProbability N seeds).to_finite

/-- At a lower table, the seeded body is the urn's body at concentration `N + α` over the seeded
base. -/
theorem seededBody_copies {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (N : Nat) (seeds : Nat → β) (key : Nat) (table : Nat → β) :
    seededBody positive law lawFinite lawProbability (key, lowerTable WellOrder.nat id key table, (N, seeds)) =
      (Measure.prod (urnPointer ((N : selection.Carrier) + α) key) (seededBase α law N seeds)
          (seededBaseFinite positive lawProbability N seeds)).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, (N, seeds)), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := SeedSpace target))
          (key, lowerTable WellOrder.nat id key table, (N, seeds))) := by
  apply Measure.ext
  intro set measurable
  have indicator : ENNRealMeasurable target (ennrealIndicator set fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator measurable (ENNRealMeasurable.constant _ ENNReal.one)
  rw [measure_eq_indicator _ measurable, measure_eq_indicator _ measurable,
    lintegral_seededBody_lower positive lawFinite lawProbability key N seeds table indicator,
    lintegral_urnBody (source := SeedSpace target) (seededBaseFinite positive lawProbability N seeds)
      (seededBase_probability positive lawProbability N seeds) key table (N, seeds) indicator,
    lintegral_seededBase α law N seeds indicator]
  have count := natCast_nonnegative N
  have keyCount := natCast_nonnegative key
  have shifted : (0 : selection.Carrier) < (N : selection.Carrier) + α := by grind
  have same : (((key + N : Nat) : Nat) : selection.Carrier) + α =
      ((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α) := by
    push_cast
    grind
  rw [same]
  have weight := share_nonnegative shifted key (numerator := 1) (by grind)
  have mass := share_nonnegative shifted key (numerator := (N : selection.Carrier) + α) (by grind)
  have inverse : (0 : selection.Carrier) ≤ 1 / ((N : selection.Carrier) + α) := by
    have := share_nonnegative positive N (numerator := 1) (by grind)
    exact this
  have nonzero : ((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α) ≠ 0 := by grind
  have shiftedNonzero : (N : selection.Carrier) + α ≠ 0 := by grind
  rw [← ENNReal.mul_assoc, ofReal_mul' mass inverse,
    show ((N : selection.Carrier) + α) / (((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α)) *
        (1 / ((N : selection.Carrier) + α)) =
      1 / (((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α)) by grind,
    ENNReal.mul_add, ← ENNReal.mul_assoc, ofReal_mul' weight (le_of_lt positive),
    show 1 / (((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α)) * α =
      α / (((key : Nat) : selection.Carrier) + ((N : selection.Carrier) + α)) by grind,
    ← ENNReal.partialSum_mul_left, ENNReal.add_assoc, ENNReal.add_comm (ENNReal.mul _ (lintegral law _))]

theorem seededBody_probability {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability) (point) :
    (seededBody positive law lawFinite lawProbability point).IsProbability := by
  unfold seededBody
  rw [Kernel.map_apply, Kernel.attach_apply]
  exact Measure.IsProbability.map (Measure.IsProbability.map
    (seededChoice_probability positive lawFinite lawProbability point) _
    (Kernel.pair_left_measurable (source := SeededSource target)
      (target := Space.product (Space.discrete Nat) target) point)) _ seededSeat_measurable

/-- The seeded urn's table, from its seeds. -/
noncomputable def seededTable {α : selection.Carrier} (positive : 0 < α) (law : Measure target)
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target) :
    Kernel (SeedSpace target) (Space.pi fun _ : Nat => target) :=
  piRec WellOrder.nat id id (Randomizer.ofStandardBorel (seededBody positive law lawFinite lawProbability)
    presentation (seededBody_probability positive lawFinite lawProbability))

variable {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
  (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
  (presentation : StandardBorel target)

theorem seededTable_layered (seeds : Nat × (Nat → β)) :
    IsLayered WellOrder.nat id (seededBody positive law lawFinite lawProbability) seeds
      (seededTable positive law lawFinite lawProbability presentation seeds) :=
  piRec_isLayered WellOrder.nat id id (fun _ _ equal => equal) _ seeds

theorem seededTable_probability (seeds : Nat × (Nat → β)) :
    (seededTable positive law lawFinite lawProbability presentation seeds).IsProbability :=
  piRec_probability WellOrder.nat id id _ seeds

end Seeded

section Invariance

variable {β : Type} {target : Space β}

/-- An invariant probability table keeps its law when read along any injection. -/
theorem Invariant.comp_eq {table : Measure (Space.pi fun _ : Nat => target)} (invariant : Invariant table)
    (probability : table.IsProbability) (slot : Nat → Nat) (injective : Function.Injective slot) :
    table.map (fun values index => values (slot index)) (Space.pi_reindex (fun _ : Nat => target) slot) =
      table := by
  have mapProbability := Measure.IsProbability.map probability _
    (Space.pi_reindex (fun _ : Nat => target) slot)
  apply Measure.ext_of_generate (Pi.cylinders Nat target) Pi.cylinders_generate Pi.cylinders_pi
    Pi.cylinders_univ mapProbability.to_finite probability.to_finite
  intro set member
  obtain ⟨keys, sets, setsMeasurable, rfl⟩ := member
  rw [← Pi.cylinder_distinct keys sets]
  have nodup := Pi.nodup_distinct keys
  let listed := Pi.distinct keys
  let reads : Fin listed.length → Nat := fun position => listed[position]
  have readsInjective : Function.Injective reads := fun first second equal =>
    Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp nodup _ _ first.isLt second.isLt equal)
  let box : Set (Fin listed.length → β) :=
    Pi.cylinder (List.finRange listed.length) fun position => sets (reads position)
  have boxMeasurable : (Space.pi fun _ : Fin listed.length => target).Measurable box :=
    Pi.cylinder_measurable fun position _ =>
      setsMeasurable (reads position) (Pi.mem_distinct.mp (List.getElem_mem position.isLt))
  have event : Pi.cylinder listed sets =
      Set.preimage (fun values position => values (reads position)) box := by
    apply Set.ext
    intro values
    constructor
    · intro inside position _
      exact inside (reads position) (List.getElem_mem position.isLt)
    · intro inside key member
      obtain ⟨index, bound, found⟩ := List.mem_iff_getElem.mp member
      have read := inside ⟨index, bound⟩ (List.mem_finRange _)
      rw [← found]
      exact read
  have slotted : Set.preimage (fun (values : Nat → β) index => values (slot index)) (Pi.cylinder listed sets) =
      Set.preimage (fun (values : Nat → β) position => values (slot (reads position))) box := by
    rw [event]
    rfl
  have cylinderMeasurable : (Space.pi fun _ : Nat => target).Measurable (Pi.cylinder listed sets) :=
    Pi.cylinder_measurable fun key member => setsMeasurable key (Pi.mem_distinct.mp member)
  rw [Measure.map_apply _ _ _ cylinderMeasurable, slotted, event]
  have equal := invariant listed.length (fun position => slot (reads position)) reads
    (fun first second same => readsInjective (injective same)) readsInjective
  have applied := congrArg (fun measure : Measure (Space.pi fun _ : Fin listed.length => target) =>
    measure box) equal
  rw [Measure.map_apply _ _ _ boxMeasurable, Measure.map_apply _ _ _ boxMeasurable] at applied
  exact applied
  all_goals exact Space.pi_reindex (fun _ : Nat => target) _

end Invariance

section Seeded

variable {β : Type} {target : Space β}
variable {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
  (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
  (presentation : StandardBorel target)

/-- The seeded urn's table reads alike at any distinct indices. -/
theorem seededTable_invariant (N : Nat) (seeds : Nat → β) :
    Invariant (seededTable positive law lawFinite lawProbability presentation (N, seeds)) := by
  have count := natCast_nonnegative N
  have shifted : (0 : selection.Carrier) < (N : selection.Carrier) + α := by grind
  intro n keys other keysInjective otherInjective
  exact table_reads_reindex shifted
    (seededTable_layered positive lawFinite lawProbability presentation (N, seeds))
    (seededTable_probability positive lawFinite lawProbability presentation (N, seeds))
    (seededBaseFinite positive lawProbability N seeds) (seededBase_probability positive lawProbability N seeds)
    presentation (fun key table => seededBody_copies positive lawFinite lawProbability N seeds key table)
    keys other keysInjective otherInjective

/-- The seeded urn's table keeps its law when read along any injection. -/
theorem seededTable_comp (N : Nat) (seeds : Nat → β) (slot : Nat → Nat)
    (injective : Function.Injective slot) :
    (seededTable positive law lawFinite lawProbability presentation (N, seeds)).map
        (fun values index => values (slot index)) (Space.pi_reindex (fun _ : Nat => target) slot) =
      seededTable positive law lawFinite lawProbability presentation (N, seeds) :=
  (seededTable_invariant positive lawFinite lawProbability presentation N seeds).comp_eq
    (seededTable_probability positive lawFinite lawProbability presentation (N, seeds)) slot injective

end Seeded

section Split

variable {β : Type} {target : Space β}

/-- A value before a table. -/
def consTable (value : β) (table : Nat → β) : Nat → β
  | 0 => value
  | index + 1 => table index

theorem consTable_measurable :
    MeasurableMap (Space.product target (Space.pi fun _ : Nat => target)) (Space.pi fun _ : Nat => target)
      (fun pair => consTable pair.1 pair.2) :=
  Space.pi_measurable fun index => by
    cases index with
    | zero => exact Space.first_measurable _ _
    | succ index =>
        exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Nat => target) index)
          (Space.second_measurable _ _)

/-- A shown value before a masked table. -/
def consMasked (value : β) (masked : Masked Nat β) : Masked Nat β
  | 0 => Sum.inr value
  | index + 1 => masked index

theorem consMasked_measurable (value : β) :
    MeasurableMap (maskedSpace Nat target) (maskedSpace Nat target) (consMasked value) :=
  Space.pi_measurable fun index => by
    cases index with
    | zero => exact MeasurableMap.constant _ _ _
    | succ index =>
        exact Space.coordinate_measurable (fun _ : Nat => Space.sum (Space.discrete Unit) target) index

theorem lowerTable_consTable (value : β) (table : Nat → β) (n : Nat) :
    lowerTable WellOrder.nat id (n + 1) (consTable value table) =
      consMasked value (lowerTable WellOrder.nat id n table) := by
  funext key
  cases key with
  | zero => exact lowerTable_below (show WellOrder.nat.lt (id 0) (n + 1) from Nat.succ_pos n) _
  | succ key =>
      by_cases below : key < n
      · rw [lowerTable_below (show WellOrder.nat.lt (id (key + 1)) (n + 1) by
          show key + 1 < n + 1; omega)]
        exact (lowerTable_below (show WellOrder.nat.lt (id key) n from below) table).symm
      · rw [lowerTable_above (show ¬WellOrder.nat.lt (id (key + 1)) (n + 1) by
          show ¬key + 1 < n + 1; omega)]
        exact (lowerTable_above (show ¬WellOrder.nat.lt (id key) n from below) table).symm

theorem lowerTable_zero (table : Nat → β) :
    lowerTable WellOrder.nat id 0 table = fun _ => Sum.inl () :=
  funext fun key => lowerTable_above (show ¬WellOrder.nat.lt (id key) 0 from Nat.not_lt_zero key) table

/-- The seeds with one more value at position `N`. -/
noncomputable def extendSeeds (N : Nat) (seeds : Nat → β) (value : β) : Nat → β :=
  fun index => if index = N then value else seeds index

theorem extendSeeds_measurable (N : Nat) (seeds : Nat → β) :
    MeasurableMap target (Space.pi fun _ : Nat => target) (extendSeeds N seeds) :=
  Space.pi_measurable fun index => by
    unfold extendSeeds
    by_cases same : index = N
    · simp only [same, ite_true]
      exact MeasurableMap.identity target
    · simp only [same, ite_false]
      exact MeasurableMap.constant _ _ _

theorem partialSum_succ_left (values : Nat → ENNReal) :
    ∀ count, ENNReal.partialSum values (count + 1) =
      ENNReal.add (values 0) (ENNReal.partialSum (fun index => values (index + 1)) count)
  | 0 => by
      show ENNReal.add ENNReal.zero (values 0) = ENNReal.add (values 0) ENNReal.zero
      rw [ENNReal.add_comm]
  | count + 1 => by
      show ENNReal.add (ENNReal.partialSum values (count + 1)) (values (count + 1)) =
        ENNReal.add (values 0) (ENNReal.add (ENNReal.partialSum (fun index => values (index + 1)) count)
          (values (count + 1)))
      rw [partialSum_succ_left values count, ENNReal.add_assoc]

/-- A law on natural-keyed tables is layered when each entry has the body's law given the
entries below it. -/
theorem isLayered_nat {γ : Type} {source : Space γ}
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {measure : Measure (Space.pi fun _ : Nat => target)}
    (coordinate : ∀ (n : Nat) {function : β → ENNReal}, ENNRealMeasurable target function →
      ∀ {test : Masked Nat β → ENNReal}, ENNRealMeasurable (maskedSpace Nat target) test →
        lintegral measure (fun table =>
            ENNReal.mul (test (lowerTable WellOrder.nat id n table)) (function (table n))) =
          lintegral measure (fun table => ENNReal.mul (test (lowerTable WellOrder.nat id n table))
            (lintegral (body (n, lowerTable WellOrder.nat id n table, input)) function))) :
    IsLayered WellOrder.nat id body input measure := by
  intro bound keys distinct level functions measurable test testMeasurable
  cases keys with
  | nil => rfl
  | cons key rest =>
      have keyBound : key = bound := level key List.mem_cons_self
      cases rest with
      | nil =>
          simp only [Pi.massProduct_cons, Pi.massProduct_nil, ENNReal.mul_one]
          subst keyBound
          exact coordinate key (measurable key List.mem_cons_self) testMeasurable
      | cons other more =>
          have otherBound : other = bound := level other (List.mem_cons_of_mem _ List.mem_cons_self)
          have apart := (List.nodup_cons.mp distinct).1
          rw [keyBound, ← otherBound] at apart
          exact absurd List.mem_cons_self apart

end Split

section Split

variable {β : Type} {target : Space β}
variable {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
  (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
  (presentation : StandardBorel target)

theorem extendSeeds_pair_measurable (N : Nat) (seeds : Nat → β) :
    MeasurableMap target (SeedSpace target) (fun value => (N + 1, extendSeeds N seeds value)) :=
  Space.pair_measurable (MeasurableMap.constant _ _ _) (extendSeeds_measurable N seeds)

/-- After a first entry `v`, the rest of the table is the seeded urn with `v` as one more seed. -/
noncomputable def shiftTable (N : Nat) (seeds : Nat → β) : Kernel target (Space.pi fun _ : Nat => target) :=
  (((seededTable positive law lawFinite lawProbability presentation).precomp
      (fun value => (N + 1, extendSeeds N seeds value)) (extendSeeds_pair_measurable N seeds)).attach
    (Kernel.IsSFinite.ofMarkov fun _ =>
      seededTable_probability positive lawFinite lawProbability presentation _)).map
    (fun pair => consTable pair.1 pair.2) consTable_measurable

theorem lintegral_shiftTable (N : Nat) (seeds : Nat → β) (value : β)
    {function : (Nat → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : Nat => target) function) :
    lintegral (shiftTable positive lawFinite lawProbability presentation N seeds value) function =
      lintegral (seededTable positive law lawFinite lawProbability presentation
        (N + 1, extendSeeds N seeds value)) fun rest => function (consTable value rest) := by
  unfold shiftTable
  rw [Kernel.map_apply, Kernel.attach_apply, lintegral_map _ _ _ measurable,
    lintegral_map _ _ _ (measurable.comp consTable_measurable)]
  rfl

theorem shiftTable_probability (N : Nat) (seeds : Nat → β) (value : β) :
    (shiftTable positive lawFinite lawProbability presentation N seeds value).IsProbability := by
  unfold shiftTable
  rw [Kernel.map_apply, Kernel.attach_apply]
  exact Measure.IsProbability.map (Measure.IsProbability.map
    (seededTable_probability positive lawFinite lawProbability presentation _) _ _) _ _

theorem seededBody_first (N : Nat) (seeds : Nat → β) (table : Nat → β)
    {function : β → ENNReal} (measurable : ENNRealMeasurable target function) :
    lintegral (seededBody positive law lawFinite lawProbability
        (0, lowerTable WellOrder.nat id 0 table, (N, seeds))) function =
      lintegral (seededBase α law N seeds) function := by
  rw [lintegral_seededBody_lower positive lawFinite lawProbability 0 N seeds table measurable,
    lintegral_seededBase α law N seeds measurable, Nat.zero_add]
  have count := natCast_nonnegative N
  have inverse := share_nonnegative positive N (numerator := 1) (by grind)
  have nonzero : (N : selection.Carrier) + α ≠ 0 := by grind
  show ENNReal.add (ENNReal.add ENNReal.zero _) _ = _
  rw [ENNReal.zero_add, ENNReal.mul_add, ← ENNReal.mul_assoc, ofReal_mul' inverse (le_of_lt positive),
    show 1 / ((N : selection.Carrier) + α) * α = α / ((N : selection.Carrier) + α) by grind,
    ← ENNReal.partialSum_mul_left, ENNReal.add_comm]

theorem add_rotate (first second last rest : ENNReal) :
    ENNReal.add (ENNReal.add first (ENNReal.add second last)) rest =
      ENNReal.add (ENNReal.add (ENNReal.add last first) second) rest := by
  rw [ENNReal.add_comm second last, ← ENNReal.add_assoc, ENNReal.add_comm first last]

theorem seededBody_shift (N : Nat) (seeds : Nat → β) (value : β) (m : Nat) (table : Nat → β)
    {function : β → ENNReal} (measurable : ENNRealMeasurable target function) :
    lintegral (seededBody positive law lawFinite lawProbability
        (m, lowerTable WellOrder.nat id m table, (N + 1, extendSeeds N seeds value))) function =
      lintegral (seededBody positive law lawFinite lawProbability
        (m + 1, lowerTable WellOrder.nat id (m + 1) (consTable value table), (N, seeds))) function := by
  rw [lintegral_seededBody_lower positive lawFinite lawProbability m (N + 1) _ table measurable,
    lintegral_seededBody_lower positive lawFinite lawProbability (m + 1) N seeds _ measurable,
    show m + (N + 1) = m + 1 + N by omega]
  have seeded : ENNReal.partialSum (fun i => ENNReal.mul
        (ENNReal.ofReal (1 / (((m + 1 + N : Nat) : selection.Carrier) + α)))
        (function (extendSeeds N seeds value i))) (N + 1) =
      ENNReal.add (ENNReal.partialSum (fun i => ENNReal.mul
        (ENNReal.ofReal (1 / (((m + 1 + N : Nat) : selection.Carrier) + α))) (function (seeds i))) N)
        (ENNReal.mul (ENNReal.ofReal (1 / (((m + 1 + N : Nat) : selection.Carrier) + α))) (function value)) := by
    show ENNReal.add _ (ENNReal.mul _ (function (extendSeeds N seeds value N))) = _
    rw [partialSum_congr_below N fun i below => by
      rw [show extendSeeds N seeds value i = seeds i from ite_eq_right (Nat.ne_of_lt below)]]
    rw [show extendSeeds N seeds value N = value from ite_eq_left rfl]
  rw [seeded, partialSum_succ_left (fun j => ENNReal.mul
    (ENNReal.ofReal (1 / (((m + 1 + N : Nat) : selection.Carrier) + α))) (function (consTable value table j))) m]
  exact add_rotate _ _ _ _

/-- The seeded urn's table is its first entry, drawn from the seeded base, before the seeded
urn with that entry as one more seed. -/
theorem seededTable_split (N : Nat) (seeds : Nat → β) :
    seededTable positive law lawFinite lawProbability presentation (N, seeds) =
      (seededBase α law N seeds).bind (shiftTable positive lawFinite lawProbability presentation N seeds) := by
  have bindProbability : ((seededBase α law N seeds).bind
      (shiftTable positive lawFinite lawProbability presentation N seeds)).IsProbability := by
    constructor
    rw [Measure.bind_apply _ _ (Space.pi fun _ : Nat => target).univ]
    simp only [(shiftTable_probability positive lawFinite lawProbability presentation N seeds _).univ_eq_one]
    rw [lintegral_const, ENNReal.one_mul, (seededBase_probability positive lawProbability N seeds).univ_eq_one]
  refine (seededTable_layered positive lawFinite lawProbability presentation (N, seeds)).ext ?_
    (seededTable_probability positive lawFinite lawProbability presentation (N, seeds)) bindProbability
  refine isLayered_nat fun n {function} measurable {test} testMeasurable => ?_
  have left : ENNRealMeasurable (Space.pi fun _ : Nat => target) (fun table =>
      ENNReal.mul (test (lowerTable WellOrder.nat id n table)) (function (table n))) :=
    ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable WellOrder.nat id n))
      (measurable.comp (Space.coordinate_measurable (fun _ : Nat => target) n))
  have right : ENNRealMeasurable (Space.pi fun _ : Nat => target) (fun table =>
      ENNReal.mul (test (lowerTable WellOrder.nat id n table))
        (lintegral (seededBody positive law lawFinite lawProbability
          (n, lowerTable WellOrder.nat id n table, (N, seeds))) function)) :=
    ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable WellOrder.nat id n))
      ((Kernel.lintegral_measurable _ measurable).comp
        (Space.pair_measurable (MeasurableMap.constant _ _ n)
          (Space.pair_measurable (lowerTable_measurable WellOrder.nat id n)
            (MeasurableMap.constant _ _ (N, seeds)))))
  rw [Measure.lintegral_bind _ _ left, Measure.lintegral_bind _ _ right]
  cases n with
  | zero =>
      have inner : ∀ value, lintegral (shiftTable positive lawFinite lawProbability presentation N seeds value)
          (fun table => ENNReal.mul (test (lowerTable WellOrder.nat id 0 table)) (function (table 0))) =
            ENNReal.mul (test fun _ => Sum.inl ()) (function value) := by
        intro value
        rw [lintegral_shiftTable positive lawFinite lawProbability presentation N seeds value left]
        simp only [lowerTable_zero]
        show lintegral _ (fun _ => ENNReal.mul _ (function value)) = _
        rw [lintegral_const, (seededTable_probability positive lawFinite lawProbability presentation _).univ_eq_one,
          ENNReal.mul_one]
      have innerRight : ∀ value, lintegral (shiftTable positive lawFinite lawProbability presentation N seeds value)
          (fun table => ENNReal.mul (test (lowerTable WellOrder.nat id 0 table))
            (lintegral (seededBody positive law lawFinite lawProbability
              (0, lowerTable WellOrder.nat id 0 table, (N, seeds))) function)) =
            ENNReal.mul (test fun _ => Sum.inl ()) (lintegral (seededBase α law N seeds) function) := by
        intro value
        rw [lintegral_shiftTable positive lawFinite lawProbability presentation N seeds value right]
        simp only [seededBody_first positive lawFinite lawProbability N seeds _ measurable]
        simp only [lowerTable_zero]
        rw [lintegral_const, (seededTable_probability positive lawFinite lawProbability presentation _).univ_eq_one,
          ENNReal.mul_one]
      simp only [inner, innerRight]
      rw [lintegral_smul _ _ measurable, lintegral_const,
        (seededBase_probability positive lawProbability N seeds).univ_eq_one, ENNReal.mul_one]
  | succ m =>
      apply lintegral_congr
      intro value
      rw [lintegral_shiftTable positive lawFinite lawProbability presentation N seeds value left,
        lintegral_shiftTable positive lawFinite lawProbability presentation N seeds value right]
      simp only [lowerTable_consTable]
      have shifted := (seededTable_layered positive lawFinite lawProbability presentation
        (N + 1, extendSeeds N seeds value)).lintegral_coordinate m measurable
        (testMeasurable.comp (consMasked_measurable value))
      refine shifted.trans (lintegral_congr _ fun rest => ?_)
      show ENNReal.mul _ (lintegral (seededBody positive law lawFinite lawProbability
        (m, lowerTable WellOrder.nat id m rest, (N + 1, extendSeeds N seeds value))) function) = _
      rw [seededBody_shift positive lawFinite lawProbability N seeds value m rest measurable,
        lowerTable_consTable]
      rfl

end Split

section Held

variable {β : Type} {target : Space β}

/-- How many keys below `key` a masked table hides. -/
def hiddenRank (held : Masked Nat β) : Nat → Nat
  | 0 => 0
  | key + 1 => hiddenRank held key + Sum.elim (fun _ => 1) (fun _ => 0) (held key)

/-- A table that shows `held`'s values and reads its hidden keys, in order, from `values`. -/
def relabel (held : Masked Nat β) (values : Nat → β) : Nat → β :=
  fun key => Sum.elim (fun _ => values (hiddenRank held key)) id (held key)

/-- A masked table with one more key shown. -/
noncomputable def showAt (held : Masked Nat β) (key : Nat) (value : β) : Masked Nat β :=
  fun other => if other = key then Sum.inr value else held other

theorem hiddenRank_measurable (key : Nat) :
    MeasurableMap (maskedSpace Nat target) (Space.discrete Nat) (fun held => hiddenRank held key) := by
  induction key with
  | zero => exact MeasurableMap.constant _ _ 0
  | succ key induction =>
      have adds : MeasurableMap (Space.product (Space.discrete Nat) (Space.discrete Nat))
          (Space.discrete Nat) (fun pair : Nat × Nat => pair.1 + pair.2) :=
        MeasurableMap.uncurry_of_countable_first (source := Space.discrete Nat)
          (function := fun first second : Nat => first + second) id (fun _ _ equal => equal)
          fun _ => MeasurableMap.from_discrete _ _
      show MeasurableMap (maskedSpace Nat target) (Space.discrete Nat)
        (fun held : Masked Nat β => hiddenRank held key + Sum.elim (fun _ => 1) (fun _ => 0) (held key))
      exact MeasurableMap.comp (before := fun held : Masked Nat β =>
          (hiddenRank held key, Sum.elim (fun _ => 1) (fun _ => 0) (held key))) adds
        (Space.pair_measurable induction
          (MeasurableMap.comp (MeasurableMap.sum_elim (MeasurableMap.constant _ _ 1)
              (MeasurableMap.constant _ _ 0))
            (Space.coordinate_measurable (fun _ : Nat => Space.sum (Space.discrete Unit) target) key)))

theorem relabel_measurable :
    MeasurableMap (Space.product (maskedSpace Nat target) (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Nat => target) (fun pair => relabel pair.1 pair.2) := by
  refine Space.pi_measurable fun key => ?_
  have reads : MeasurableMap (Space.product (Space.discrete Nat) (Space.pi fun _ : Nat => target)) target
      (fun pair : Nat × (Nat → β) => pair.2 pair.1) :=
    MeasurableMap.uncurry_of_countable_first (source := Space.pi fun _ : Nat => target)
      (function := fun index (values : Nat → β) => values index) id (fun _ _ equal => equal)
      fun index => Space.coordinate_measurable (fun _ : Nat => target) index
  have read : MeasurableMap (Space.product (maskedSpace Nat target) (Space.pi fun _ : Nat => target)) target
      (fun pair : Masked Nat β × (Nat → β) => pair.2 (hiddenRank pair.1 key)) :=
    MeasurableMap.comp (before := fun pair : Masked Nat β × (Nat → β) => (hiddenRank pair.1 key, pair.2))
      reads (Space.pair_measurable (MeasurableMap.comp (hiddenRank_measurable key) (Space.first_measurable _ _))
        (Space.second_measurable _ _))
  show MeasurableMap _ target (fun pair : Masked Nat β × (Nat → β) =>
    Sum.elim (fun _ => pair.2 (hiddenRank pair.1 key)) id (pair.1 key))
  exact MeasurableMap.comp (before := fun pair : Masked Nat β × (Nat → β) =>
      (pair.1 key, pair.2 (hiddenRank pair.1 key))) fallback_measurable
    (Space.pair_measurable
      (MeasurableMap.comp (Space.coordinate_measurable
        (fun _ : Nat => Space.sum (Space.discrete Unit) target) key) (Space.first_measurable _ _))
      read)

theorem showAt_measurable (held : Masked Nat β) (key : Nat) :
    MeasurableMap target (maskedSpace Nat target) (showAt held key) :=
  Space.pi_measurable fun other => by
    unfold showAt
    by_cases same : other = key
    · simp only [same, ite_true]
      exact MeasurableMap.inr _ _
    · simp only [same, ite_false]
      exact MeasurableMap.constant _ _ _

theorem hiddenRank_mono (held : Masked Nat β) {first second : Nat} (below : first ≤ second) :
    hiddenRank held first ≤ hiddenRank held second := by
  induction second with
  | zero => rw [Nat.le_zero.mp below]; exact Nat.le_refl _
  | succ second induction =>
      rcases Nat.eq_or_lt_of_le below with same | lower
      · rw [same]; exact Nat.le_refl _
      · exact Nat.le_trans (induction (Nat.lt_succ_iff.mp lower)) (Nat.le_add_right _ _)

theorem hiddenRank_hidden (held : Masked Nat β) {key : Nat} (hidden : held key = Sum.inl ()) :
    hiddenRank held (key + 1) = hiddenRank held key + 1 := by
  show hiddenRank held key + Sum.elim (fun _ => 1) (fun _ => 0) (held key) = _
  rw [hidden]
  rfl

theorem hiddenRank_showAt_below (held : Masked Nat β) (key : Nat) (value : β) :
    ∀ other, other ≤ key → hiddenRank (showAt held key value) other = hiddenRank held other
  | 0, _ => rfl
  | other + 1, below => by
      show hiddenRank _ other + Sum.elim _ _ (showAt held key value other) =
        hiddenRank held other + Sum.elim _ _ (held other)
      rw [hiddenRank_showAt_below held key value other (by omega),
        show showAt held key value other = held other from ite_eq_right (by omega)]

theorem hiddenRank_showAt_above (held : Masked Nat β) {key : Nat} (hidden : held key = Sum.inl ())
    (value : β) : ∀ other, key < other →
      hiddenRank held other = hiddenRank (showAt held key value) other + 1
  | 0, above => absurd above (Nat.not_lt_zero _)
  | other + 1, above => by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp above) with same | lower
      · subst same
        rw [hiddenRank_hidden held hidden]
        show _ = hiddenRank _ key + Sum.elim _ _ (showAt held key value key) + 1
        rw [hiddenRank_showAt_below held key value key (Nat.le_refl _),
          show showAt held key value key = Sum.inr value from ite_eq_left rfl]
        rfl
      · show hiddenRank held other + Sum.elim _ _ (held other) =
          hiddenRank _ other + Sum.elim _ _ (showAt held key value other) + 1
        rw [hiddenRank_showAt_above held hidden value other lower,
          show showAt held key value other = held other from ite_eq_right (by omega)]
        omega

/-- The slot that moves index `j` to the front and the indices below it up by one. -/
def frontSlot (j : Nat) (index : Nat) : Nat :=
  if index < j then index + 1 else if index = j then 0 else index

theorem frontSlot_injective (j : Nat) : Function.Injective (frontSlot j) := by
  intro first second equal
  unfold frontSlot at equal
  by_cases a : first < j <;> by_cases b : first = j <;> by_cases c : second < j <;>
    by_cases d : second = j <;> simp only [a, b, c, d, ite_true, ite_false, Nat.lt_irrefl] at equal <;> omega

/-- Reading the hidden key `key` first: the table shown through `held`, with `value` moved to the
front of the values, is the table shown through `held` with `key` showing `value`. -/
theorem relabel_front (held : Masked Nat β) {key : Nat} (hidden : held key = Sum.inl ())
    (value : β) (rest : Nat → β) :
    relabel held (fun index => consTable value rest (frontSlot (hiddenRank held key) index)) =
      relabel (showAt held key value) rest := by
  funext other
  unfold relabel
  by_cases same : other = key
  · subst same
    rw [hidden, show showAt held other value other = Sum.inr value from ite_eq_left rfl]
    show consTable value rest (frontSlot (hiddenRank held other) (hiddenRank held other)) = value
    unfold frontSlot
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    rfl
  · rw [show showAt held key value other = held other from ite_eq_right same]
    cases shown : held other with
    | inr found => rfl
    | inl _ =>
        show consTable value rest (frontSlot (hiddenRank held key) (hiddenRank held other)) =
          rest (hiddenRank (showAt held key value) other)
        rcases Nat.lt_or_gt_of_ne same with lower | upper
        · have rank : hiddenRank held other < hiddenRank held key := by
            have step := hiddenRank_hidden held shown
            have mono := hiddenRank_mono held (show other + 1 ≤ key by omega)
            omega
          unfold frontSlot
          rw [ite_eq_left rank, hiddenRank_showAt_below held key value other (Nat.le_of_lt lower)]
          rfl
        · have rank : hiddenRank held key < hiddenRank held other := by
            have step := hiddenRank_hidden held hidden
            have mono := hiddenRank_mono held (show key + 1 ≤ other by omega)
            omega
          have shifted := hiddenRank_showAt_above held hidden value other upper
          unfold frontSlot
          rw [ite_eq_right (Nat.not_lt_of_gt rank), ite_eq_right (Nat.ne_of_gt rank), shifted]
          rfl

theorem relabel_shown (held : Masked Nat β) {key : Nat} {value : β} (shown : held key = Sum.inr value)
    (values : Nat → β) : relabel held values key = value := by
  unfold relabel
  rw [shown]
  rfl

theorem hiddenRank_empty : ∀ key, hiddenRank (fun _ => (Sum.inl () : Sum Unit β)) key = key
  | 0 => rfl
  | key + 1 => by
      show hiddenRank _ key + 1 = key + 1
      rw [hiddenRank_empty key]

theorem relabel_empty (values : Nat → β) : relabel (fun _ => Sum.inl ()) values = values := by
  funext key
  show values (hiddenRank _ key) = values key
  rw [hiddenRank_empty]

end Held

section HeldTable

variable {β : Type} {target : Space β}
variable {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
  (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
  (presentation : StandardBorel target)

/-- What the seeded urn's table is read through: its seeds, and the keys a masked table shows. -/
abbrev HeldSource (target : Space β) := Space.product (SeedSpace target) (maskedSpace Nat target)

theorem heldRelabel_measurable :
    MeasurableMap (Space.product (HeldSource target) (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Nat => target) (fun pair => relabel pair.1.2 pair.2) :=
  MeasurableMap.comp relabel_measurable (Space.pair_measurable
    (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))
    (Space.second_measurable _ _))

theorem heldStep_measurable (N : Nat) (seeds : Nat → β) (held : Masked Nat β) (key : Nat) :
    MeasurableMap target (HeldSource target)
      (fun value => ((N + 1, extendSeeds N seeds value), showAt held key value)) :=
  Space.pair_measurable (extendSeeds_pair_measurable N seeds) (showAt_measurable held key)

/-- The seeded urn's table shown through a masked table: the shown keys hold their values, and the
hidden keys, in order, read the seeded urn. -/
noncomputable def heldTable : Kernel (HeldSource target) (Space.pi fun _ : Nat => target) :=
  (((seededTable positive law lawFinite lawProbability presentation).precomp (fun input => input.1)
      (Space.first_measurable _ _)).attach
    (Kernel.IsSFinite.ofMarkov fun _ => seededTable_probability positive lawFinite lawProbability presentation _)).map
    (fun pair => relabel pair.1.2 pair.2) heldRelabel_measurable

theorem relabel_at_measurable (held : Masked Nat β) :
    MeasurableMap (Space.pi fun _ : Nat => target) (Space.pi fun _ : Nat => target) (relabel held) :=
  MeasurableMap.comp relabel_measurable
    (Space.pair_measurable (MeasurableMap.constant _ _ held) (MeasurableMap.identity _))

theorem lintegral_heldTable (input : (Nat × (Nat → β)) × Masked Nat β)
    {function : (Nat → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : Nat => target) function) :
    lintegral (heldTable positive lawFinite lawProbability presentation input) function =
      lintegral (seededTable positive law lawFinite lawProbability presentation input.1)
        (fun values => function (relabel input.2 values)) := by
  unfold heldTable
  rw [Kernel.map_apply, Kernel.attach_apply, lintegral_map _ _ heldRelabel_measurable measurable,
    lintegral_map _ _ _ (measurable.comp heldRelabel_measurable)]
  rfl

theorem heldTable_probability (input : (Nat × (Nat → β)) × Masked Nat β) :
    (heldTable positive lawFinite lawProbability presentation input).IsProbability := by
  unfold heldTable
  rw [Kernel.map_apply, Kernel.attach_apply]
  exact Measure.IsProbability.map (Measure.IsProbability.map
    (seededTable_probability positive lawFinite lawProbability presentation _) _ _) _ heldRelabel_measurable

/-- Integrands that agree on the tables a masked table shows integrate alike. -/
theorem lintegral_heldTable_congr (input : (Nat × (Nat → β)) × Masked Nat β)
    {first second : (Nat → β) → ENNReal}
    (firstMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => target) first)
    (secondMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => target) second)
    (agree : ∀ values, first (relabel input.2 values) = second (relabel input.2 values)) :
    lintegral (heldTable positive lawFinite lawProbability presentation input) first =
      lintegral (heldTable positive lawFinite lawProbability presentation input) second := by
  rw [lintegral_heldTable positive lawFinite lawProbability presentation input firstMeasurable,
    lintegral_heldTable positive lawFinite lawProbability presentation input secondMeasurable]
  exact lintegral_congr _ agree

/-- After reading hidden key `key` at `value`: the value is one more seed, and the key shows it. -/
noncomputable def heldAfter (N : Nat) (seeds : Nat → β) (held : Masked Nat β) (key : Nat) :
    Kernel target (Space.pi fun _ : Nat => target) :=
  (heldTable positive lawFinite lawProbability presentation).precomp
    (fun value => ((N + 1, extendSeeds N seeds value), showAt held key value))
    (heldStep_measurable N seeds held key)

/-- Reading a hidden key draws its value from the seeded base, after which the table is shown with
the key holding that value and the value as one more seed. -/
theorem lintegral_heldTable_read (N : Nat) (seeds : Nat → β) (held : Masked Nat β) {key : Nat}
    (hidden : held key = Sum.inl ()) {function : (Nat → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : Nat => target) function) :
    lintegral (heldTable positive lawFinite lawProbability presentation ((N, seeds), held)) function =
      lintegral (seededBase α law N seeds) (fun value =>
        lintegral (heldAfter positive lawFinite lawProbability presentation N seeds held key value) function) := by
  have relabelled : ENNRealMeasurable (Space.pi fun _ : Nat => target)
      (fun values => function (relabel held values)) := measurable.comp (relabel_at_measurable held)
  have moved : ENNRealMeasurable (Space.pi fun _ : Nat => target)
      (fun values => function (relabel held (fun index => values (frontSlot (hiddenRank held key) index)))) :=
    relabelled.comp (Space.pi_reindex (fun _ : Nat => target) (frontSlot (hiddenRank held key)))
  rw [lintegral_heldTable positive lawFinite lawProbability presentation _ measurable,
    ← seededTable_comp positive lawFinite lawProbability presentation N seeds (frontSlot (hiddenRank held key))
      (frontSlot_injective _),
    lintegral_map _ _ _ relabelled,
    seededTable_split positive lawFinite lawProbability presentation N seeds,
    Measure.lintegral_bind _ _ moved]
  apply lintegral_congr
  intro value
  rw [lintegral_shiftTable positive lawFinite lawProbability presentation N seeds value moved]
  unfold heldAfter
  show _ = lintegral (heldTable positive lawFinite lawProbability presentation
    ((N + 1, extendSeeds N seeds value), showAt held key value)) function
  rw [lintegral_heldTable positive lawFinite lawProbability presentation _ measurable]
  exact lintegral_congr _ fun rest => congrArg function (relabel_front held hidden value rest)

/-- With nothing shown, the table is the seeded urn's. -/
theorem heldTable_empty (seeds : Nat × (Nat → β)) :
    heldTable positive lawFinite lawProbability presentation (seeds, fun _ => Sum.inl ()) =
      seededTable positive law lawFinite lawProbability presentation seeds := by
  apply Measure.ext
  intro set measurable
  have indicator : ENNRealMeasurable (Space.pi fun _ : Nat => target)
      (ennrealIndicator set fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator measurable (ENNRealMeasurable.constant _ ENNReal.one)
  rw [measure_eq_indicator _ measurable, measure_eq_indicator _ measurable,
    lintegral_heldTable positive lawFinite lawProbability presentation _ indicator]
  exact lintegral_congr _ fun values => by
    show ennrealIndicator set _ (relabel (fun _ => Sum.inl ()) values) = _
    rw [relabel_empty]

end HeldTable

section Empty

variable {β : Type} {target : Space β}

/-- Layeredness at natural keys reads the body only at the tables below each key, at any input. -/
theorem isLayered_transfer {γ δ : Type} {source : Space γ} {other : Space δ}
    {body : Kernel (RecSource (Space.discrete Nat) source target) target}
    {body' : Kernel (RecSource (Space.discrete Nat) other target) target} {input : γ} {input' : δ}
    {measure : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input measure)
    (same : ∀ key table, body' (key, lowerTable WellOrder.nat id key table, input') =
      body (key, lowerTable WellOrder.nat id key table, input)) :
    IsLayered WellOrder.nat id body' input' measure := by
  intro bound keys distinct level functions measurable test testMeasurable
  rw [layered bound keys distinct level functions measurable test testMeasurable]
  apply lintegral_congr
  intro table
  congr 1
  apply Pi.massProduct_congr
  intro key member
  rw [← level key member]
  exact congrArg (fun law => lintegral law (functions key)) (same key table).symm

variable {α : selection.Carrier} (positive : 0 < α) {law : Measure target}
  (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
  (presentation : StandardBorel target)

/-- With no seeds, the seeded urn's table is any layered law with the urn's body. -/
theorem seededTable_empty {γ : Type} {source : Space γ}
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table) (probability : table.IsProbability)
    (copies : ∀ key table, body (key, lowerTable WellOrder.nat id key table, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key table, input)))
    (seeds : Nat → β) :
    seededTable positive law lawFinite lawProbability presentation (0, seeds) = table := by
  refine (seededTable_layered positive lawFinite lawProbability presentation (0, seeds)).ext
    (isLayered_transfer layered fun key lower => ?_)
    (seededTable_probability positive lawFinite lawProbability presentation (0, seeds)) probability
  rw [copies]
  apply Measure.ext
  intro set measurable
  have indicator : ENNRealMeasurable target (ennrealIndicator set fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator measurable (ENNRealMeasurable.constant _ ENNReal.one)
  rw [measure_eq_indicator _ measurable, measure_eq_indicator _ measurable,
    lintegral_seededBody_lower positive lawFinite lawProbability key 0 seeds lower indicator,
    lintegral_urnBody (source := source) lawFinite lawProbability key lower input indicator,
    Nat.add_zero]
  show ENNReal.add (ENNReal.add _ ENNReal.zero) _ = _
  rw [ENNReal.add_zero]

end Empty

end Probability.Measure.Exchangeable.CopyUrn
