module

public import Probability.Measure.Exchangeable.CopyUrn
public import Probability.Measure.Uniform
public import Probability.Analysis.Count.Geometric

@[expose] public section

/-! The urn's pointer from one uniform seed. Index `i` scales a seed by `i + α` and floors it; a
floor below `i` points there, and any other clamps to `i`, which draws fresh. The pointer has the
urn's law `urnPointer α i` (`uniform_pointer`), the pointer a program reads when it floors a
uniform draw. -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

open Probability.Real Probability.Measure Probability.Measure.Kernel
open Probability.Measure.Real (Carrier UnitInterval unitBorel uniform01 uniform01_real_initial
  unitInclusion_measurable measurable_iio)
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Count.Geometric (IsFloor natReal)
open scoped Probability.Real.Grind

section Floor

variable {floor : selection.Carrier → Nat}

theorem natCast_le_natCast {m n : Nat} (le : m ≤ n) :
    ((m : Nat) : selection.Carrier) ≤ ((n : Nat) : selection.Carrier) :=
  (ofRat_le_iff _ _).mpr (by exact_mod_cast le)

theorem floor_eq_iff (isFloor : IsFloor floor) {value : selection.Carrier} (nonnegative : 0 ≤ value)
    (count : Nat) :
    floor value = count ↔ value < ((count + 1 : Nat) : selection.Carrier) ∧
      ¬value < ((count : Nat) : selection.Carrier) := by
  rw [← Probability.Real.Grind.zero_eq] at nonnegative
  exact Probability.Analysis.Count.IsFloor.eq_iff isFloor nonnegative count

theorem floor_lt_iff (isFloor : IsFloor floor) {value : selection.Carrier} (nonnegative : 0 ≤ value)
    (bound : Nat) :
    floor value < bound ↔ value < ((bound : Nat) : selection.Carrier) := by
  rw [← Probability.Real.Grind.zero_eq] at nonnegative
  exact Probability.Analysis.Count.IsFloor.lt_iff isFloor nonnegative bound

/-- The urn's pointer drawn from a uniform seed: the floor of the seed scaled by `i + α`, an
earlier index when it falls below `i`, and `i` itself otherwise. -/
noncomputable def floorPointer (floor : selection.Carrier → Nat) (α : selection.Carrier) (i : Nat)
    (seed : UnitInterval) : Nat :=
  if floor (seed.val * (((i : Nat) : selection.Carrier) + α)) < i then
    floor (seed.val * (((i : Nat) : selection.Carrier) + α))
  else i

theorem scaled_lt_iff {α : selection.Carrier} (positive : 0 < α) (i : Nat) (seed : UnitInterval)
    (threshold : selection.Carrier) :
    seed.val * (((i : Nat) : selection.Carrier) + α) < threshold ↔
      seed.val < threshold / (((i : Nat) : selection.Carrier) + α) := by
  have scalePositive : 0 < ((i : Nat) : selection.Carrier) + α := by
    have := natCast_nonnegative i
    grind
  have nonzero : ((i : Nat) : selection.Carrier) + α ≠ 0 := by grind
  have cancel : (((i : Nat) : selection.Carrier) + α) *
      (threshold / (((i : Nat) : selection.Carrier) + α)) = threshold := by grind
  have commute : seed.val * (((i : Nat) : selection.Carrier) + α) =
      (((i : Nat) : selection.Carrier) + α) * seed.val := by grind
  rw [commute]
  have iff := mul_lt_mul_left_iff (factor := ((i : Nat) : selection.Carrier) + α)
    (left := seed.val) (right := threshold / (((i : Nat) : selection.Carrier) + α))
    (by rw [← Probability.Real.Grind.zero_eq] at scalePositive; exact scalePositive)
  have iff' : (((i : Nat) : selection.Carrier) + α) * seed.val <
      (((i : Nat) : selection.Carrier) + α) * (threshold / (((i : Nat) : selection.Carrier) + α)) ↔
      seed.val < threshold / (((i : Nat) : selection.Carrier) + α) := iff
  rw [cancel] at iff'
  exact iff'

theorem below_measurable (threshold : selection.Carrier) :
    unitBorel.Measurable (fun seed : UnitInterval => seed.val < threshold) :=
  unitInclusion_measurable (measurable_iio threshold)

theorem scaled_mass {α : selection.Carrier} (positive : 0 < α) (i : Nat) {threshold : selection.Carrier}
    (atMost : threshold ≤ ((i : Nat) : selection.Carrier) + α) :
    uniform01 (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) < threshold) =
      ENNReal.ofReal (threshold / (((i : Nat) : selection.Carrier) + α)) := by
  have same : (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) < threshold) =
      fun seed => seed.val < threshold / (((i : Nat) : selection.Carrier) + α) :=
    funext fun seed => propext (scaled_lt_iff positive i seed threshold)
  rw [same]
  have scalePositive : 0 < ((i : Nat) : selection.Carrier) + α := by
    have := natCast_nonnegative i
    grind
  have one : threshold / (((i : Nat) : selection.Carrier) + α) ≤ 1 := by
    have nonzero : ((i : Nat) : selection.Carrier) + α ≠ 0 := by grind
    apply Classical.byContradiction
    intro above
    have bigger : 1 < threshold / (((i : Nat) : selection.Carrier) + α) := by grind
    have scaled := (mul_lt_mul_left_iff (factor := ((i : Nat) : selection.Carrier) + α)
      (left := 1) (right := threshold / (((i : Nat) : selection.Carrier) + α))
      (by rw [← Probability.Real.Grind.zero_eq] at scalePositive; exact scalePositive)).mpr bigger
    have cancel : (((i : Nat) : selection.Carrier) + α) *
        (threshold / (((i : Nat) : selection.Carrier) + α)) = threshold := by grind
    have scaled' : (((i : Nat) : selection.Carrier) + α) * 1 <
        (((i : Nat) : selection.Carrier) + α) * (threshold / (((i : Nat) : selection.Carrier) + α)) :=
      scaled
    rw [cancel] at scaled'
    grind
  rw [← Probability.Real.Grind.one_eq] at one
  exact uniform01_real_initial _ one


theorem scaled_nonnegative {α : selection.Carrier} (positive : 0 < α) (i : Nat) (seed : UnitInterval) :
    0 ≤ seed.val * (((i : Nat) : selection.Carrier) + α) := by
  have lower : 0 ≤ seed.val := by
    have := seed.property.1
    rw [← Probability.Real.Grind.zero_eq]
    exact this
  have := natCast_nonnegative i
  exact product_nonnegative lower (by grind)

theorem pointer_below_iff (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    {i j : Nat} (below : j < i) (seed : UnitInterval) :
    floorPointer floor α i seed = j ↔
      seed.val * (((i : Nat) : selection.Carrier) + α) < ((j + 1 : Nat) : selection.Carrier) ∧
        ¬seed.val * (((i : Nat) : selection.Carrier) + α) < ((j : Nat) : selection.Carrier) := by
  rw [← floor_eq_iff isFloor (scaled_nonnegative positive i seed)]
  unfold floorPointer
  by_cases inside : floor (seed.val * (((i : Nat) : selection.Carrier) + α)) < i
  · rw [ite_eq_left inside]
  · rw [ite_eq_right inside]
    constructor
    · intro same; omega
    · intro same; omega

theorem pointer_at_iff (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    (i : Nat) (seed : UnitInterval) :
    floorPointer floor α i seed = i ↔
      ¬seed.val * (((i : Nat) : selection.Carrier) + α) < ((i : Nat) : selection.Carrier) := by
  rw [← floor_lt_iff isFloor (scaled_nonnegative positive i seed)]
  unfold floorPointer
  by_cases inside : floor (seed.val * (((i : Nat) : selection.Carrier) + α)) < i
  · rw [ite_eq_left inside]
    constructor
    · intro same; omega
    · intro outside; exact absurd inside outside
  · rw [ite_eq_right inside]
    exact ⟨fun _ => inside, fun _ => rfl⟩

theorem pointer_le (α : selection.Carrier) (i : Nat) (seed : UnitInterval) :
    floorPointer floor α i seed ≤ i := by
  unfold floorPointer
  split
  · omega
  · exact Nat.le_refl i

theorem scaled_below_measurable (α : selection.Carrier) (i : Nat) (threshold : selection.Carrier) :
    unitBorel.Measurable
      (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) < threshold) :=
  Probability.Measure.Real.measurable_mul Probability.Measure.Real.unitInclusion_measurable
    (MeasurableMap.constant _ Probability.Measure.Real.borel _)
    (Probability.Measure.Real.measurable_iio threshold)

theorem pointer_fiber_measurable (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    (i j : Nat) : unitBorel.Measurable (fun seed => floorPointer floor α i seed = j) := by
  by_cases below : j < i
  · have equal : (fun seed => floorPointer floor α i seed = j) = Set.inter
        (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) <
          ((j + 1 : Nat) : selection.Carrier))
        (Set.complement (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) <
          ((j : Nat) : selection.Carrier))) :=
      funext fun seed => propext (pointer_below_iff isFloor positive below seed)
    rw [equal]
    exact unitBorel.inter (scaled_below_measurable α i _)
      (unitBorel.complement (scaled_below_measurable α i _))
  · by_cases same : j = i
    · subst same
      have equal : (fun seed => floorPointer floor α j seed = j) = Set.complement
          (fun seed : UnitInterval => seed.val * (((j : Nat) : selection.Carrier) + α) <
            ((j : Nat) : selection.Carrier)) :=
        funext fun seed => propext (pointer_at_iff isFloor positive j seed)
      rw [equal]
      exact unitBorel.complement (scaled_below_measurable α j _)
    · have none : (fun seed => floorPointer floor α i seed = j) = Set.empty :=
        funext fun seed => propext ⟨fun equal => by
          have := pointer_le (floor := floor) α i seed
          omega, fun inside => inside.elim⟩
      rw [none]
      exact unitBorel.empty

theorem pointer_measurable (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    (i : Nat) : MeasurableMap unitBorel (Space.discrete Nat) (floorPointer floor α i) := by
  intro set _
  have equal : Set.preimage (floorPointer floor α i) set =
      Set.iUnion fun j => Set.inter (fun _ => set j) (fun seed => floorPointer floor α i seed = j) := by
    funext seed
    apply propext
    exact ⟨fun member => ⟨_, member, rfl⟩, fun ⟨j, member, same⟩ => by
      change floorPointer floor α i seed = j at same
      show set (floorPointer floor α i seed)
      rw [same]
      exact member⟩
  rw [equal]
  refine unitBorel.iUnion fun j => unitBorel.inter ?_ (pointer_fiber_measurable isFloor positive i j)
  by_cases member : set j
  · have whole : (fun _ : UnitInterval => set j) = Set.univ :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => member⟩
    rw [whole]
    exact unitBorel.univ
  · have none : (fun _ : UnitInterval => set j) = Set.empty :=
      funext fun _ => propext ⟨fun held => absurd held member, fun held => held.elim⟩
    rw [none]
    exact unitBorel.empty

theorem pointer_mass (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    (i j : Nat) :
    uniform01 (fun seed => floorPointer floor α i seed = j) =
      if j < i then ENNReal.ofReal (1 / (((i : Nat) : selection.Carrier) + α))
      else if j = i then ENNReal.ofReal (α / (((i : Nat) : selection.Carrier) + α))
      else ENNReal.zero := by
  have scalePositive : 0 < ((i : Nat) : selection.Carrier) + α := by
    have := natCast_nonnegative i
    grind
  have nonzero : ((i : Nat) : selection.Carrier) + α ≠ 0 := by grind
  by_cases below : j < i
  · rw [ite_eq_left below]
    have upper := natCast_le_natCast (show j + 1 ≤ i by omega)
    have lower := natCast_le_natCast (show j ≤ i by omega)
    have split : Set.union (fun seed => floorPointer floor α i seed = j)
        (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) <
          ((j : Nat) : selection.Carrier)) =
        (fun seed : UnitInterval => seed.val * (((i : Nat) : selection.Carrier) + α) <
          ((j + 1 : Nat) : selection.Carrier)) := by
      funext seed
      apply propext
      rw [show Set.union _ _ seed = (floorPointer floor α i seed = j ∨ _) from rfl,
        pointer_below_iff isFloor positive below seed]
      have step := natCast_le_natCast (show j ≤ j + 1 by omega)
      constructor
      · rintro (⟨inside, _⟩ | inside)
        · exact inside
        · grind
      · intro inside
        by_cases early : seed.val * (((i : Nat) : selection.Carrier) + α) < ((j : Nat) : selection.Carrier)
        · exact Or.inr early
        · exact Or.inl ⟨inside, early⟩
    have masses := Measure.union_disjoint uniform01 (pointer_fiber_measurable isFloor positive i j)
      (scaled_below_measurable α i _) (fun seed inside early =>
        ((pointer_below_iff isFloor positive below seed).mp inside).2 early)
    rw [split, scaled_mass positive i (by have := natCast_le_natCast (show j + 1 ≤ i by omega); grind),
      scaled_mass positive i (by grind)] at masses
    have shareNonnegative := share_nonnegative positive i (numerator := 1) (by grind)
    have restNonnegative := share_nonnegative positive i (numerator := ((j : Nat) : selection.Carrier))
      (natCast_nonnegative j)
    have sum : ((j + 1 : Nat) : selection.Carrier) / (((i : Nat) : selection.Carrier) + α) =
        1 / (((i : Nat) : selection.Carrier) + α) +
          ((j : Nat) : selection.Carrier) / (((i : Nat) : selection.Carrier) + α) := by grind
    rw [sum, ← ofReal_add' shareNonnegative restNonnegative] at masses
    exact (ENNReal.add_right_cancel_of_finite (ENNReal.ofReal_finite _) masses).symm
  · rw [ite_eq_right below]
    by_cases same : j = i
    · subst same
      rw [ite_eq_left rfl]
      have split : Set.union (fun seed => floorPointer floor α j seed = j)
          (fun seed : UnitInterval => seed.val * (((j : Nat) : selection.Carrier) + α) <
            ((j : Nat) : selection.Carrier)) = Set.univ := by
        funext seed
        apply propext
        rw [show Set.union _ _ seed = (floorPointer floor α j seed = j ∨ _) from rfl,
          pointer_at_iff isFloor positive j seed]
        exact ⟨fun _ => trivial, fun _ => (Classical.em _).symm⟩
      have masses := Measure.union_disjoint uniform01 (pointer_fiber_measurable isFloor positive j j)
        (scaled_below_measurable α j _) (fun seed inside early =>
          ((pointer_at_iff isFloor positive j seed).mp inside) early)
      rw [split, scaled_mass positive j (by have := natCast_nonnegative j; grind),
        Probability.Measure.Real.uniform01_univ] at masses
      have freshNonnegative := share_nonnegative positive j (numerator := α) (by grind)
      have restNonnegative := share_nonnegative positive j (numerator := ((j : Nat) : selection.Carrier))
        (natCast_nonnegative j)
      have sum : (1 : selection.Carrier) = α / (((j : Nat) : selection.Carrier) + α) +
          ((j : Nat) : selection.Carrier) / (((j : Nat) : selection.Carrier) + α) := by grind
      have one : ENNReal.one = ENNReal.ofReal (1 : selection.Carrier) := by
        rw [← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]
      rw [one, sum, ← ofReal_add' freshNonnegative restNonnegative] at masses
      exact (ENNReal.add_right_cancel_of_finite (ENNReal.ofReal_finite _) masses).symm
    · rw [ite_eq_right same]
      have none : (fun seed => floorPointer floor α i seed = j) = Set.empty :=
        funext fun seed => propext ⟨fun equal => by
          have := pointer_le (floor := floor) α i seed
          omega, fun inside => inside.elim⟩
      rw [none, Measure.empty_apply]

theorem partialSum_point (weight : ENNReal) (j : Nat) :
    ∀ count, ENNReal.partialSum (fun k => ENNReal.mul weight (if k = j then ENNReal.one else ENNReal.zero))
      count = if j < count then weight else ENNReal.zero
  | 0 => by
      rw [ite_eq_right (Nat.not_lt_zero j)]
      rfl
  | count + 1 => by
      show ENNReal.add _ (ENNReal.mul weight (if count = j then ENNReal.one else ENNReal.zero)) = _
      rw [partialSum_point weight j count]
      by_cases same : count = j
      · subst same
        rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl count), ite_eq_left (Nat.lt_succ_self count),
          ENNReal.mul_one, ENNReal.zero_add]
      · rw [ite_eq_right same, ENNReal.mul_zero, ENNReal.add_zero]
        by_cases early : j < count
        · rw [ite_eq_left early, ite_eq_left (by omega)]
        · rw [ite_eq_right early, ite_eq_right (by omega)]

theorem urnPointer_singleton (α : selection.Carrier) (i j : Nat) :
    urnPointer α i (Set.singleton j) =
      if j < i then ENNReal.ofReal (1 / (((i : Nat) : selection.Carrier) + α))
      else if j = i then ENNReal.ofReal (α / (((i : Nat) : selection.Carrier) + α))
      else ENNReal.zero := by
  rw [measure_eq_indicator _ (Space.discrete_measurable _), lintegral_urnPointer]
  have point : ∀ k, ennrealIndicator (Set.singleton j) (fun _ => ENNReal.one) k =
      if k = j then ENNReal.one else ENNReal.zero := by
    intro k
    by_cases same : k = j
    · rw [ite_eq_left same, ennrealIndicator_of_mem (region := Set.singleton j) same]
    · rw [ite_eq_right same, ennrealIndicator_of_not_mem (region := Set.singleton j) same]
  simp only [point]
  rw [partialSum_point]
  by_cases below : j < i
  · rw [ite_eq_left below, ite_eq_left below, ite_eq_right (show ¬i = j by omega), ENNReal.mul_zero,
      ENNReal.add_zero]
  · rw [ite_eq_right below, ite_eq_right below, ENNReal.zero_add]
    by_cases same : j = i
    · subst same
      rw [ite_eq_left rfl, ite_eq_left rfl, ENNReal.mul_one]
    · rw [ite_eq_right same, ite_eq_right (fun equal => same equal.symm), ENNReal.mul_zero]

/-- A uniform seed scaled by `i + α` and floored, clamped at `i`, is the urn's pointer. -/
theorem uniform_pointer (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    (i : Nat) :
    uniform01.map (floorPointer floor α i) (pointer_measurable isFloor positive i) = urnPointer α i := by
  apply Measure.ext_of_atoms id (fun _ _ equal => equal) (fun _ => Space.discrete_measurable _)
  intro j
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), urnPointer_singleton]
  exact pointer_mass isFloor positive i j

end Floor

section Seeded

universe u v
variable {floor : selection.Carrier → Nat} {γ : Type u} {β : Type v}
  {source : Space γ} {target : Space β}

/-- A law that, at each uniform seed, resolves the seed's floored, clamped pointer against a draw
from `law` is the urn's pointer beside that draw, resolved. -/
theorem seed_resolves (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    {law : Measure target} (lawFinite : Measure.SFinite law) (key : Nat) {resolve : Nat × β → β}
    (measurable : MeasurableMap (Space.product (Space.discrete Nat) target) target resolve)
    {measure : Measure target}
    (seeded : ∀ set, target.Measurable set → measure set =
      lintegral uniform01 (fun seed : UnitInterval =>
        law (Set.preimage (fun value => resolve (floorPointer floor α key seed, value)) set))) :
    measure = (Measure.prod (urnPointer α key) law lawFinite).map resolve measurable := by
  apply Measure.ext
  intro set setMeasurable
  rw [seeded set setMeasurable, Measure.map_apply _ _ _ setMeasurable,
    Measure.prod_apply _ _ _ (measurable setMeasurable), ← uniform_pointer isFloor positive key,
    lintegral_map _ _ _ (ENNRealMeasurable.from_discrete _)]
  rfl

open Classical in
/-- A body that floors a uniform seed scaled by `key + α`, reads the entry there when the floor
falls below `key` and otherwise draws from `law`, is the copy urn's body at `key`. -/
theorem seed_copies (isFloor : IsFloor floor) {α : selection.Carrier} (positive : 0 < α)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (key : Nat) (table : Nat → β) (input : γ) {measure : Measure target}
    (seeded : ∀ set, target.Measurable set → measure set =
      lintegral uniform01 (fun seed : UnitInterval =>
        if floor (seed.val * (((key : Nat) : selection.Carrier) + α)) < key then
          (if set (table (floor (seed.val * (((key : Nat) : selection.Carrier) + α))))
            then ENNReal.one else ENNReal.zero)
        else law set)) :
    measure = (Measure.prod (urnPointer α key) law lawFinite).map
      (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
      (resolve_section_measurable (copyResolve_nat_measurable (source := source))
        (key, lowerTable WellOrder.nat id key table, input)) := by
  apply Measure.ext
  intro set measurable
  have sectioned := resolve_section_measurable (copyResolve_nat_measurable (source := source))
    (key, lowerTable WellOrder.nat id key table, input) measurable
  rw [seeded set measurable, Measure.map_apply _ _ _ measurable,
    Measure.prod_apply _ _ _ sectioned, ← uniform_pointer isFloor positive key,
    lintegral_map _ _ _ (ENNRealMeasurable.from_discrete _)]
  apply lintegral_congr
  intro seed
  by_cases below : floor (seed.val * (((key : Nat) : selection.Carrier) + α)) < key
  · have pointer : floorPointer floor α key seed =
        floor (seed.val * (((key : Nat) : selection.Carrier) + α)) := by
      unfold floorPointer
      exact ite_eq_left below
    rw [ite_eq_left below]
    show _ = law (fun value => set (Sum.elim (fun _ => value) id
      (lowerTable WellOrder.nat id key table (floorPointer floor α key seed))))
    rw [pointer, lowerTable_below (show WellOrder.nat.lt (id (floor (seed.val *
      (((key : Nat) : selection.Carrier) + α)))) key from below)]
    by_cases inside : set (table (floor (seed.val * (((key : Nat) : selection.Carrier) + α))))
    · rw [ite_eq_left inside]
      have whole : (fun value : β => set (Sum.elim (fun _ => value) id
          (@Sum.inr Unit β (table (floor (seed.val * (((key : Nat) : selection.Carrier) + α))))))) =
          Set.univ := by
        funext value
        exact propext ⟨fun _ => trivial, fun _ => inside⟩
      rw [whole, lawProbability.univ_eq_one]
    · rw [ite_eq_right inside]
      have none : (fun value : β => set (Sum.elim (fun _ => value) id
          (@Sum.inr Unit β (table (floor (seed.val * (((key : Nat) : selection.Carrier) + α))))))) =
          Set.empty := by
        funext value
        exact propext ⟨fun held => inside held, fun held => held.elim⟩
      rw [none, Measure.empty_apply]
  · have pointer : floorPointer floor α key seed = key := by
      unfold floorPointer
      exact ite_eq_right below
    rw [ite_eq_right below]
    show _ = law (fun value => set (Sum.elim (fun _ => value) id
      (lowerTable WellOrder.nat id key table (floorPointer floor α key seed))))
    rw [pointer, lowerTable_above (show ¬WellOrder.nat.lt (id key) key from Nat.lt_irrefl key)]
    rfl

end Seeded

end Probability.Measure.Exchangeable.CopyUrn
