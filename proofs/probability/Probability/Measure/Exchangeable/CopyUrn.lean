module

public import Probability.Measure.Kernel.Pi.Recursive.Copy
public import Probability.Measure.Exchangeable.PitmanYor.Site
public import Probability.Measure.Exchangeable.PitmanYor.Urn
public import Probability.Measure.Exchangeable.History
public import Probability.Measure.Exchangeable.Density
public import Probability.Measure.Product.Countable
public import Probability.Measure.Additive.Atom
public import Probability.Measure.StandardBorel.Product
public import Probability.Measure.StandardBorel.Countable
public import Probability.Measure.Kernel.Randomization.StandardBorel

@[expose] public section

/-! The urn as a copy table. Index `i` points to each earlier index with mass `1 / (i + α)`, or
to itself, which draws fresh, with mass `α / (i + α)` (`urnPointer`), and its entry is the fresh
value at its root. The roots at any distinct indices seat as the Chinese restaurant process: the
canonical seating of their roots has the Ewens law `eppf α 0` (`pattern_law`). The proof inserts
the largest index into the others' seating (`canon_site_iff`) and reads its pointer lazily, where
the seat identity balances the counts, the new table and the fresh pointers.

So the seating of the roots has one law at any distinct indices (`rootPattern_reindex`), and
fresh values read at the roots, given the seating, are independent draws read at the seating's
labels (`Pi.IsProduct.reads_congr`). The table read at distinct indices therefore has one law at
any of them (`reads_reindex`). -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

open Probability.Real Probability.Measure Probability.Measure.Kernel
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Real.Construction.Dedekind
open Probability.Countable.Pair
open scoped Probability.Real.Grind

section Roots

attribute [local instance] Classical.propDecidable

/-- Pointer tables over the naturals. -/
abbrev Pointers : Space (Nat → Nat) := Space.pi fun _ : Nat => Space.discrete Nat

/-- The root of an index under pointers on the naturals. -/
noncomputable abbrev nroot (a : Nat → Nat) : Nat → Nat := root WellOrder.nat id a

theorem nroot_unfold (a : Nat → Nat) (k : Nat) :
    nroot a k = if a k < k then nroot a (a k) else k := by
  have unfolded := root_unfold WellOrder.nat id a k
  by_cases below : a k < k
  · rw [ite_eq_left below]
    exact unfolded.trans (ite_eq_left (show WellOrder.nat.lt (id (a k)) (id k) from below))
  · rw [ite_eq_right below]
    exact unfolded.trans (ite_eq_right (show ¬WellOrder.nat.lt (id (a k)) (id k) from below))

theorem nroot_le (a : Nat → Nat) (k : Nat) : nroot a k ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k previous =>
      rw [nroot_unfold]
      by_cases below : a k < k
      · rw [ite_eq_left below]
        exact Nat.le_trans (previous (a k) below) (Nat.le_of_lt below)
      · rw [ite_eq_right below]
        exact Nat.le_refl k

theorem nroot_replace_below (a : Nat → Nat) (x c : Nat) (k : Nat) (below : k < x) :
    nroot (Pi.replace a x c) k = nroot a k := by
  induction k using Nat.strongRecOn with
  | ind k previous =>
      rw [nroot_unfold, nroot_unfold a k, Pi.replace_other a c (Nat.ne_of_lt below)]
      by_cases lower : a k < k
      · rw [ite_eq_left lower, ite_eq_left lower]
        exact previous (a k) lower (Nat.lt_trans lower below)
      · rw [ite_eq_right lower, ite_eq_right lower]

theorem coordinate_eq_measurable (k j : Nat) :
    Pointers.Measurable (fun a => a k = j) :=
  Space.coordinate_measurable (fun _ : Nat => Space.discrete Nat) k
    (Space.discrete_measurable (fun value : Nat => value = j))

theorem nroot_fiber_measurable (k : Nat) : ∀ m, Pointers.Measurable (fun a => nroot a k = m) := by
  induction k using Nat.strongRecOn with
  | ind k previous =>
      intro m
      let piece : Nat → Set (Nat → Nat) := fun j =>
        Set.inter (fun a => a k = j) (if j < k then fun a => nroot a j = m else fun _ => k = m)
      have pieces : ∀ j, Pointers.Measurable (piece j) := by
        intro j
        refine Pointers.inter (coordinate_eq_measurable k j) ?_
        by_cases below : j < k
        · rw [ite_eq_left below]
          exact previous j below m
        · rw [ite_eq_right below]
          by_cases same : k = m
          · have whole : (fun _ : Nat → Nat => k = m) = Set.univ :=
              funext fun _ => propext ⟨fun _ => trivial, fun _ => same⟩
            rw [whole]
            exact Pointers.univ
          · have none : (fun _ : Nat → Nat => k = m) = Set.empty :=
              funext fun _ => propext ⟨fun held => absurd held same, fun held => held.elim⟩
            rw [none]
            exact Pointers.empty
      have equal : (fun a => nroot a k = m) = Set.iUnion piece := by
        funext a
        apply propext
        constructor
        · intro rooted
          refine ⟨a k, rfl, ?_⟩
          rw [nroot_unfold] at rooted
          by_cases below : a k < k
          · rw [ite_eq_left below] at rooted ⊢
            exact rooted
          · rw [ite_eq_right below] at rooted ⊢
            exact rooted
        · rintro ⟨j, pointed, rest⟩
          change a k = j at pointed
          rw [nroot_unfold, pointed]
          by_cases below : j < k
          · rw [ite_eq_left below]
            rw [ite_eq_left below] at rest
            exact rest
          · rw [ite_eq_right below]
            rw [ite_eq_right below] at rest
            exact rest
      rw [equal]
      exact Pointers.iUnion pieces

theorem nroot_measurable (k : Nat) :
    MeasurableMap Pointers (Space.discrete Nat) (fun a => nroot a k) := by
  intro set _
  have equal : Set.preimage (fun a => nroot a k) set =
      Set.iUnion fun m => Set.inter (fun _ => set m) (fun a => nroot a k = m) := by
    funext a
    apply propext
    exact ⟨fun member => ⟨nroot a k, member, rfl⟩, fun ⟨m, member, same⟩ => by
      change nroot a k = m at same
      show set (nroot a k)
      rw [same]
      exact member⟩
  rw [equal]
  refine Pointers.iUnion fun m => Pointers.inter ?_ (nroot_fiber_measurable k m)
  by_cases member : set m
  · have whole : (fun _ : Nat → Nat => set m) = Set.univ :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => member⟩
    rw [whole]
    exact Pointers.univ
  · have none : (fun _ : Nat → Nat => set m) = Set.empty :=
      funext fun _ => propext ⟨fun held => absurd held member, fun held => held.elim⟩
    rw [none]
    exact Pointers.empty

/-- Roots read at a list of indices, as a history. -/
noncomputable def rootHistory (R : List Nat) (a : Nat → Nat) : Fin R.length → Nat :=
  fun index => nroot a R[index]

theorem rootHistory_measurable (R : List Nat) :
    MeasurableMap Pointers (historySpace (Space.discrete Nat) R.length) (rootHistory R) :=
  Space.pi_measurable fun index => nroot_measurable R[index]

theorem toList_rootHistory (R : List Nat) (a : Nat → Nat) :
    toList (rootHistory R a) = R.map (nroot a) := by
  unfold toList rootHistory
  apply List.ext_getElem
  · simp
  · intro index left right
    simp

/-- Every event on the roots at finitely many indices is measurable. -/
theorem roots_event_measurable (R : List Nat) (event : List Nat → Prop) :
    Pointers.Measurable (fun a => event (R.map (nroot a))) := by
  have equal : (fun a => event (R.map (nroot a))) =
      Set.preimage (rootHistory R) (fun history => event (toList history)) := by
    funext a
    show event (R.map (nroot a)) = event (toList (rootHistory R a))
    rw [toList_rootHistory]
  rw [equal]
  exact rootHistory_measurable R (historySpace_nat_measurable R.length _)

/-! ### The urn's pointer law -/

/-- Mass `weight` on each index below `count`. -/
noncomputable def copiesBelow (weight : ENNReal) : Nat → Measure (Space.discrete Nat)
  | 0 => Measure.zero (Space.discrete Nat)
  | j + 1 => Measure.add (copiesBelow weight j)
      (Measure.smul weight (Measure.dirac (Space.discrete Nat) j))

/-- The urn's pointer at index `i`: each earlier index with mass `1 / (i + α)`, and the index
itself, which draws fresh, with mass `α / (i + α)`. -/
noncomputable def urnPointer (α : selection.Carrier) (i : Nat) : Measure (Space.discrete Nat) :=
  Measure.add (copiesBelow (ENNReal.ofReal (1 / ((i : selection.Carrier) + α))) i)
    (Measure.smul (ENNReal.ofReal (α / ((i : selection.Carrier) + α)))
      (Measure.dirac (Space.discrete Nat) i))

theorem lintegral_copiesBelow (weight : ENNReal) (function : Nat → ENNReal) (count : Nat) :
    lintegral (copiesBelow weight count) function =
      ENNReal.partialSum (fun j => ENNReal.mul weight (function j)) count := by
  induction count with
  | zero => exact lintegral_zero_measure _
  | succ count induction =>
      rw [copiesBelow, lintegral_add_measure, lintegral_smul_measure, induction,
        lintegral_dirac_of_measurable_singleton _ _ _ (Space.discrete_measurable _)]
      rfl

theorem lintegral_urnPointer (α : selection.Carrier) (i : Nat) (function : Nat → ENNReal) :
    lintegral (urnPointer α i) function =
      ENNReal.add
        (ENNReal.partialSum (fun j =>
          ENNReal.mul (ENNReal.ofReal (1 / ((i : selection.Carrier) + α))) (function j)) i)
        (ENNReal.mul (ENNReal.ofReal (α / ((i : selection.Carrier) + α))) (function i)) := by
  rw [urnPointer, lintegral_add_measure, lintegral_smul_measure, lintegral_copiesBelow,
    lintegral_dirac_of_measurable_singleton _ _ _ (Space.discrete_measurable _)]

end Roots

section Sites

attribute [local instance] Classical.propDecidable

/-! ### One item inserted into a seating -/

/-- Reading a list at an item's position inserts that item's first-use label into the others'
canonical seating. -/
theorem canon_site (R : List Nat) (i : Nat) (hi : i < R.length) (r : Nat → Nat) :
    canon (R.map r) = insertCanon i (canon ((R.eraseIdx i).map r))
      ((firstUse ((R.eraseIdx i).map r)).idxOf (r R[i])) := by
  have shape : R = moveBack i (R.eraseIdx i ++ [R[i]]) := by
    have moved := moveLast_erase i R
    rw [List.getElem?_eq_getElem hi, Option.toList_some] at moved
    rw [← moved, moveBack_left]
  have mapped : R.map r = moveBack i ((R.eraseIdx i).map r ++ [r R[i]]) := by
    rw [congrArg (List.map r) shape, ← List.map_singleton (f := r), ← List.map_append]
    exact ((lastShuffle i).backward_map _ r).symm
  rw [mapped, insertCanon, ← canon_snoc]
  exact (canon_through (lastShuffle i).backward (lastShuffle i).backward_perm
    (lastShuffle i).backward_map _).symm

theorem idxOf_le_tables (z : List Nat) (a : Nat) : (firstUse z).idxOf a ≤ tables (canon z) := by
  rw [(canon_valid z).2]
  exact List.idxOf_le_length

/-- A list reads a seating exactly when the others read its site view and the item reads its
slot. -/
theorem canon_site_iff (R : List Nat) (i : Nat) (hi : i < R.length) (r : Nat → Nat)
    {π : List Nat} (valid : Valid π) (length : π.length = R.length) :
    canon (R.map r) = π ↔
      canon ((R.eraseIdx i).map r) = deleteCanon (n := (R.eraseIdx i).length) ⟨i, by
          rw [List.length_eraseIdx_of_lt hi]; omega⟩ π ∧
        (firstUse ((R.eraseIdx i).map r)).idxOf (r R[i]) = slot i π := by
  have size : R.length = (R.eraseIdx i).length + 1 := by
    rw [List.length_eraseIdx_of_lt hi]; omega
  let index : Fin ((R.eraseIdx i).length + 1) := ⟨i, by omega⟩
  rw [canon_site R i hi r]
  constructor
  · intro equal
    have view := siteView_insert index (canon_valid ((R.eraseIdx i).map r)).1
      (by rw [canon_length, List.length_map]) (idxOf_le_tables _ (r R[i]))
    rw [equal] at view
    exact ⟨(congrArg Prod.fst view).symm, (congrArg Prod.snd view).symm⟩
  · rintro ⟨others, item⟩
    rw [others, item]
    exact insert_siteView index valid (by rw [length]; exact size)

end Sites

section Sums

/-! ### Finite sums and counts -/

/-- The sum of a sequence's first `count` terms. -/
def sumBelow (values : Nat → selection.Carrier) : Nat → selection.Carrier
  | 0 => 0
  | count + 1 => sumBelow values count + values count

theorem sumBelow_nonnegative {values : Nat → selection.Carrier} (nonnegative : ∀ j, 0 ≤ values j) :
    ∀ count, 0 ≤ sumBelow values count
  | 0 => by show (0 : selection.Carrier) ≤ 0; grind
  | count + 1 => by
      have before := sumBelow_nonnegative nonnegative count
      have term := nonnegative count
      show 0 ≤ sumBelow values count + values count
      grind

theorem partialSum_ofReal {values : Nat → selection.Carrier} (nonnegative : ∀ j, 0 ≤ values j) :
    ∀ count, ENNReal.partialSum (fun j => ENNReal.ofReal (values j)) count =
      ENNReal.ofReal (sumBelow values count)
  | 0 => by
      show ENNReal.zero = ENNReal.ofReal 0
      rw [← Probability.Real.Grind.zero_eq, ENNReal.ofReal_zero]
  | count + 1 => by
      have before := sumBelow_nonnegative nonnegative count
      have term := nonnegative count
      rw [← Probability.Real.Grind.zero_eq] at before term
      show ENNReal.add _ _ = ENNReal.ofReal (sumBelow values count + values count)
      rw [partialSum_ofReal nonnegative count]
      exact (ENNReal.ofReal_add before term).symm

theorem partialSum_congr_below {left right : Nat → ENNReal} :
    ∀ count, (∀ j, j < count → left j = right j) →
      ENNReal.partialSum left count = ENNReal.partialSum right count
  | 0, _ => rfl
  | count + 1, equal => by
      show ENNReal.add _ _ = ENNReal.add _ _
      rw [partialSum_congr_below count fun j below => equal j (Nat.lt_succ_of_lt below),
        equal count (Nat.lt_succ_self count)]

theorem sumBelow_mul_left (factor : selection.Carrier) (values : Nat → selection.Carrier) :
    ∀ count, sumBelow (fun j => factor * values j) count = factor * sumBelow values count
  | 0 => by show (0 : selection.Carrier) = factor * 0; grind
  | count + 1 => by
      show sumBelow (fun j => factor * values j) count + factor * values count =
        factor * (sumBelow values count + values count)
      rw [sumBelow_mul_left factor values count]
      grind

theorem sumBelow_indicator (holds : Nat → Bool) (inside outside : selection.Carrier) :
    ∀ count, sumBelow (fun j => if holds j then inside else outside) count =
      (((List.range count).countP holds : Nat) : selection.Carrier) * inside +
        (((count - (List.range count).countP holds : Nat) : Nat) : selection.Carrier) * outside
  | 0 => by
      show (0 : selection.Carrier) = ((0 : Nat) : selection.Carrier) * inside +
        ((0 : Nat) : selection.Carrier) * outside
      grind
  | count + 1 => by
      have bounded : (List.range count).countP holds ≤ count := by
        have := List.countP_le_length (p := holds) (l := List.range count)
        rwa [List.length_range] at this
      show sumBelow (fun j => if holds j then inside else outside) count +
          (if holds count then inside else outside) = _
      rw [sumBelow_indicator holds inside outside count, List.range_succ, List.countP_append]
      cases held : holds count
      · simp only [List.countP_singleton, held, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show count + 1 - (List.range count).countP holds =
          (count - (List.range count).countP holds) + 1 by omega]
        grind
      · simp only [List.countP_singleton, held, ↓reduceIte]
        rw [show count + 1 - ((List.range count).countP holds + 1) =
          count - (List.range count).countP holds by omega]
        grind

/-- Below a bound holding a list without repeats, the indices on the list that satisfy a test
are the list's items that do. -/
theorem countP_range_mem {G : List Nat} (distinct : G.Nodup) {N : Nat} (bound : ∀ g ∈ G, g < N)
    (test : Nat → Bool) :
    (List.range N).countP (fun j => decide (j ∈ G) && test j) = G.countP test := by
  have perm : ((List.range N).filter fun j => decide (j ∈ G)).Perm G := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) distinct).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun held => held.2, fun held => ⟨bound j held, held⟩⟩
  rw [← perm.countP_eq, List.countP_filter]
  apply List.countP_congr
  intro j _
  simp only [Bool.and_comm]

theorem countP_idxOf {G : List Nat} (distinct : G.Nodup) (w : List Nat)
    (length : w.length = G.length) (s : Nat) :
    G.countP (fun g => decide (w[G.idxOf g]! = s)) = w.count s := by
  have positions : G.map G.idxOf = List.range G.length := by
    apply List.ext_getElem
    · simp
    · intro k left right
      simp only [List.getElem_map, List.getElem_range]
      exact distinct.idxOf_getElem k (by simpa using left)
  have reading : w = (List.range G.length).map fun k => w[k]! := by
    apply List.ext_getElem
    · simp [length]
    · intro k left right
      simp only [List.getElem_map, List.getElem_range]
      exact (getElem!_pos w k left).symm
  calc G.countP (fun g => decide (w[G.idxOf g]! = s))
      = (G.map G.idxOf).countP (fun k => decide (w[k]! = s)) := by
        rw [List.countP_map]; rfl
    _ = (List.range G.length).countP (fun k => decide (w[k]! = s)) := by rw [positions]
    _ = ((List.range G.length).map fun k => w[k]!).countP (fun x => decide (x = s)) := by
        rw [List.countP_map]; rfl
    _ = w.countP (fun x => decide (x = s)) := by rw [← reading]
    _ = w.count s := by
        rw [List.count]
        apply List.countP_congr
        intro x _
        simp

end Sums

section Seats

attribute [local instance] Classical.propDecidable

theorem measure_eq_indicator {γ : Type} {space : Space γ} (measure : Measure space)
    {region : Set γ} (measurable : space.Measurable region) :
    measure region = lintegral measure (ennrealIndicator region fun _ => ENNReal.one) := by
  rw [lintegral_indicator _ region measurable, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.one_mul]

/-- The seat identity at concentration `α` and no discount: the count plus `α` at a new table is
the seat factor over its denominator. -/
theorem seat_identity {α : selection.Carrier} (positive : 0 < α) {w : List Nat} (valid : Valid w)
    {s : Nat} (bound : s ≤ tables w) :
    ((w.count s : Nat) : selection.Carrier) + α * (if s = tables w then 1 else 0) =
      ((w.length : Nat) + α) * seatFactor α 0 w s := by
  unfold seatFactor
  by_cases empty : w = []
  · subst empty
    have zero : s = 0 := by simpa [tables] using bound
    subst zero
    simp [tables]
    grind
  · rw [ite_eq_right empty]
    have nonzero : ((w.length : Nat) : selection.Carrier) + α ≠ 0 := by
      have : (0 : selection.Carrier) ≤ ((w.length : Nat) : selection.Carrier) := by
        have := Nat.zero_le w.length
        exact_mod_cast (ofRat_le_iff 0 w.length).mpr (by exact_mod_cast this)
      grind
    by_cases open_ : s < tables w
    · rw [ite_eq_left open_, ite_eq_right (Nat.ne_of_lt open_)]
      grind
    · have same : s = tables w := by omega
      rw [ite_eq_right open_, ite_eq_left same, ite_eq_left same, valid.count_eq_zero (Nat.le_of_eq same.symm)]
      grind

theorem natCast_nonnegative (n : Nat) : (0 : selection.Carrier) ≤ ((n : Nat) : selection.Carrier) :=
  (ofRat_le_iff 0 n).mpr (by exact_mod_cast Nat.zero_le n)

theorem share_nonnegative {α : selection.Carrier} (positive : 0 < α) (i : Nat)
    {numerator : selection.Carrier} (nonnegative : 0 ≤ numerator) :
    0 ≤ numerator / (((i : Nat) : selection.Carrier) + α) := by
  have denominator : 0 ≤ ((i : Nat) : selection.Carrier) + α := by
    have := natCast_nonnegative i
    grind
  rw [← Probability.Real.Grind.zero_eq] at nonnegative denominator ⊢
  exact div_nonnegative nonnegative denominator

theorem sumBelow_const (value : selection.Carrier) :
    ∀ count, sumBelow (fun _ => value) count = ((count : Nat) : selection.Carrier) * value
  | 0 => by show (0 : selection.Carrier) = ((0 : Nat) : selection.Carrier) * value; grind
  | count + 1 => by
      show sumBelow (fun _ => value) count + value = _
      rw [sumBelow_const value count]
      grind

/-- The urn's pointer is a probability law. -/
theorem urnPointer_probability {α : selection.Carrier} (positive : 0 < α) (i : Nat) :
    (urnPointer α i).IsProbability := by
  constructor
  have whole := lintegral_urnPointer α i (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul] at whole
  rw [whole]
  have nonzero : ((i : Nat) : selection.Carrier) + α ≠ 0 := by
    have := natCast_nonnegative i
    grind
  have copy := share_nonnegative positive i (numerator := 1) (by grind)
  have fresh := share_nonnegative positive i (numerator := α) (by grind)
  have ones : ∀ value : selection.Carrier, ENNReal.mul (ENNReal.ofReal value) ENNReal.one =
      ENNReal.ofReal value := fun value => ENNReal.mul_one _
  simp only [ones]
  rw [partialSum_ofReal (fun _ => copy) i, sumBelow_const]
  have total := sumBelow_nonnegative (values := fun _ => 1 / (((i : Nat) : selection.Carrier) + α))
    (fun _ => copy) i
  rw [sumBelow_const] at total
  rw [← Probability.Real.Grind.zero_eq] at total fresh
  rw [← ENNReal.ofReal_add total fresh]
  have sum : ((i : Nat) : selection.Carrier) * (1 / (((i : Nat) : selection.Carrier) + α)) +
      α / (((i : Nat) : selection.Carrier) + α) = 1 := by grind
  show ENNReal.ofReal (((i : Nat) : selection.Carrier) * (1 / (((i : Nat) : selection.Carrier) + α)) +
      α / (((i : Nat) : selection.Carrier) + α)) = ENNReal.one
  rw [sum, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]

end Seats

section Seating

/-! ### The law of the roots' seating -/

theorem nroot_step (a : Nat → Nat) (k : Nat) :
    nroot a k = if a k < k then nroot a (a k) else k :=
  nroot_unfold a k

theorem replace_replace {γ : Type} (a : Nat → γ) (N : Nat) (first second : γ) :
    Pi.replace (Pi.replace a N first) N second = Pi.replace a N second := by
  funext k
  by_cases same : k = N
  · rw [same, Pi.replace_same, Pi.replace_same]
  · rw [Pi.replace_other _ _ same, Pi.replace_other _ _ same, Pi.replace_other _ _ same]

theorem measure_and_const {γ : Type} {space : Space γ} (measure : Measure space) (event : Set γ)
    (condition : Prop) [Decidable condition] :
    measure (fun point => event point ∧ condition) =
      if condition then measure event else ENNReal.zero := by
  by_cases held : condition
  · rw [ite_eq_left held]
    have same : (fun point => event point ∧ condition) = event :=
      funext fun point => propext ⟨fun inside => inside.1, fun inside => ⟨inside, held⟩⟩
    rw [same]
  · rw [ite_eq_right held]
    have none : (fun point => event point ∧ condition) = Set.empty :=
      funext fun point => propext ⟨fun inside => absurd inside.2 held, fun inside => inside.elim⟩
    rw [none, Measure.empty_apply]

theorem idxOf_read (G : List Nat) (r : Nat → Nat) {j : Nat} (member : j ∈ G) :
    (firstUse (G.map r)).idxOf (r j) = (canon (G.map r))[G.idxOf j]! := by
  have position : G.idxOf j < G.length := List.idxOf_lt_length_of_mem member
  rw [getElem!_pos (canon (G.map r)) (G.idxOf j)
    (by rw [canon_length, List.length_map]; exact position)]
  simp only [canon, List.getElem_map, List.getElem_idxOf position]

theorem idxOf_absent (G : List Nat) (a : Nat → Nat) {N : Nat} (bound : ∀ g ∈ G, g < N) :
    (firstUse (G.map (nroot a))).idxOf N = tables (canon (G.map (nroot a))) := by
  rw [(canon_valid _).2]
  apply List.idxOf_eq_length
  intro member
  rw [mem_firstUse] at member
  obtain ⟨g, inside, same⟩ := List.mem_map.mp member
  have := nroot_le a g
  have := bound g inside
  omega

theorem sumBelow_add (left right : Nat → selection.Carrier) :
    ∀ count, sumBelow (fun j => left j + right j) count = sumBelow left count + sumBelow right count
  | 0 => by show (0 : selection.Carrier) = 0 + 0; grind
  | count + 1 => by
      show sumBelow (fun j => left j + right j) count + (left count + right count) =
        (sumBelow left count + left count) + (sumBelow right count + right count)
      rw [sumBelow_add left right count]
      grind

theorem product_nonnegative {x y : selection.Carrier} (left : 0 ≤ x) (right : 0 ≤ y) :
    0 ≤ x * y := by
  rw [← Probability.Real.Grind.zero_eq] at left right ⊢
  exact mul_nonnegative left right

theorem ofReal_mul' {x y : selection.Carrier} (left : 0 ≤ x) (right : 0 ≤ y) :
    ENNReal.mul (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal (x * y) := by
  rw [← Probability.Real.Grind.zero_eq] at left right
  exact (Probability.Measure.Real.ofReal_mul left right).symm

theorem ofReal_add' {x y : selection.Carrier} (left : 0 ≤ x) (right : 0 ≤ y) :
    ENNReal.add (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal (x + y) := by
  rw [← Probability.Real.Grind.zero_eq] at left right
  exact (ENNReal.ofReal_add left right).symm

theorem ofReal_zero' : ENNReal.ofReal (0 : selection.Carrier) = ENNReal.zero := by
  rw [← Probability.Real.Grind.zero_eq, ENNReal.ofReal_zero]

/-- One seat of the roots: the others read a seating and the root at index `N`, which follows its
pointer below `N` or draws fresh, reads a slot among them. -/
theorem seat_mass {α : selection.Carrier} (positive : 0 < α) {pointers : Measure Pointers}
    (product : Pi.IsProduct pointers (urnPointer α)) {N : Nat}
    (earlier : ∀ (R : List Nat), R.Nodup → (∀ r ∈ R, r < N) → ∀ π, Valid π →
      π.length = R.length →
        pointers (fun a => canon (R.map (nroot a)) = π) = ENNReal.ofReal (eppf α 0 π))
    {G : List Nat} (distinct : G.Nodup) (bound : ∀ g ∈ G, g < N)
    {w : List Nat} (valid : Valid w) (length : w.length = G.length) {s : Nat}
    (seat : s ≤ tables w) :
    pointers (fun a => canon (G.map (nroot a)) = w ∧
        (firstUse (G.map (nroot a))).idxOf (nroot a N) = s) =
      ENNReal.ofReal (eppf α 0 w * seatFactor α 0 w s) := by
  have params : AdmissiblePY α 0 := Or.inl ⟨by grind, by grind, by grind⟩
  have eNonnegative : 0 ≤ eppf α 0 w := eppf_nonnegative params valid
  have fNonnegative : 0 ≤ seatFactor α 0 w s :=
    seatFactor_nonnegative ⟨by grind, by grind, by grind⟩ valid s
  let Seat : Nat → Set (Nat → Nat) := fun c a => canon (G.map (nroot a)) = w ∧
    (firstUse (G.map (nroot a))).idxOf (if c < N then nroot a c else N) = s
  have seatMeasurable : ∀ c, Pointers.Measurable (Seat c) := fun c =>
    roots_event_measurable (c :: G) (fun L => canon L.tail = w ∧
      (firstUse L.tail).idxOf (if c < N then L.headD 0 else N) = s)
  have kept : ∀ c c' a, Seat c (Pi.replace a N c') ↔ Seat c a := by
    intro c c' a
    have roots : G.map (nroot (Pi.replace a N c')) = G.map (nroot a) :=
      List.map_congr_left fun g member => nroot_replace_below a N c' g (bound g member)
    show (canon (G.map (nroot (Pi.replace a N c'))) = w ∧
        (firstUse (G.map (nroot (Pi.replace a N c')))).idxOf
          (if c < N then nroot (Pi.replace a N c') c else N) = s) ↔
      (canon (G.map (nroot a)) = w ∧
        (firstUse (G.map (nroot a))).idxOf (if c < N then nroot a c else N) = s)
    rw [roots]
    by_cases below : c < N
    · rw [ite_eq_left below, ite_eq_left below, nroot_replace_below a N c' c below]
    · rw [ite_eq_right below, ite_eq_right below]
  have whole : (fun a => canon (G.map (nroot a)) = w ∧
      (firstUse (G.map (nroot a))).idxOf (nroot a N) = s) = fun a => Seat (a N) a := by
    funext a
    show _ = (canon (G.map (nroot a)) = w ∧
      (firstUse (G.map (nroot a))).idxOf (if a N < N then nroot a (a N) else N) = s)
    rw [← nroot_step a N]
  have readMeasurable : Pointers.Measurable (fun a => Seat (a N) a) := by
    rw [← whole]
    exact roots_event_measurable (N :: G) (fun L => canon L.tail = w ∧
      (firstUse L.tail).idxOf (L.headD 0) = s)
  rw [whole, measure_eq_indicator pointers readMeasurable]
  let F : (Nat → Nat) → ENNReal := ennrealIndicator (fun a => Seat (a N) a) fun _ => ENNReal.one
  have FMeasurable : ENNRealMeasurable Pointers F :=
    ENNRealMeasurable.indicator readMeasurable (ENNRealMeasurable.constant _ _)
  have selfRead : (ennrealIndicator (fun a => Seat (a N) a) fun _ => ENNReal.one) =
      fun a => (fun pair : Nat × (Nat → Nat) => F (Pi.replace pair.2 N pair.1)) (a N, a) := by
    funext a
    show F a = F (Pi.replace a N (a N))
    rw [Pi.replace_self]
  rw [selfRead]
  have read := Pi.IsProduct.lintegral_read product N
    (Measure.SFinite.ofFinite product.probability.to_finite)
    (Measure.SFinite.ofFinite (product.law_probability N).to_finite)
    (function := fun pair : Nat × (Nat → Nat) => F (Pi.replace pair.2 N pair.1))
    (FMeasurable.comp (MeasurableMap.comp (Pi.replace_measurable N) (Space.swap_measurable _ _)))
    (fun value point => by
      show F (Pi.replace (Pi.replace point N value) N value) = F (Pi.replace point N value)
      rw [replace_replace])
  rw [read]
  have inner : (fun c => lintegral pointers fun point => F (Pi.replace point N c)) =
      fun c => pointers (Seat c) := by
    funext c
    rw [measure_eq_indicator pointers (seatMeasurable c)]
    apply lintegral_congr
    intro a
    show ennrealIndicator (fun a => Seat (a N) a) (fun _ => ENNReal.one) (Pi.replace a N c) =
      ennrealIndicator (Seat c) (fun _ => ENNReal.one) a
    have same : Seat ((Pi.replace a N c) N) (Pi.replace a N c) ↔ Seat c a := by
      rw [Pi.replace_same]
      exact kept c c a
    by_cases held : Seat c a
    · rw [ennrealIndicator_of_mem (region := fun a => Seat (a N) a) (same.mpr held),
        ennrealIndicator_of_mem held]
    · rw [ennrealIndicator_of_not_mem (region := fun a => Seat (a N) a)
        (fun inside => held (same.mp inside)), ennrealIndicator_of_not_mem held]
  rw [inner, lintegral_urnPointer]
  have canonMass := earlier G distinct bound w valid length
  let inside : Nat → selection.Carrier := fun j =>
    if (decide (j ∈ G) && decide (w[G.idxOf j]! = s)) = true then eppf α 0 w else 0
  let outside : Nat → selection.Carrier := fun j =>
    if decide (j ∈ G) = true then 0 else eppf α 0 w * seatFactor α 0 w s
  have insideNonnegative : ∀ j, 0 ≤ inside j := by
    intro j
    show (0 : selection.Carrier) ≤ (if _ then _ else _)
    split
    · exact eNonnegative
    · grind
  have outsideNonnegative : ∀ j, 0 ≤ outside j := by
    intro j
    show (0 : selection.Carrier) ≤ (if _ then _ else _)
    split
    · grind
    · exact product_nonnegative eNonnegative fNonnegative
  have below : ∀ j, j < N → pointers (Seat j) = ENNReal.ofReal (inside j + outside j) := by
    intro j lower
    by_cases member : j ∈ G
    · have reads : Seat j = fun a => canon (G.map (nroot a)) = w ∧ w[G.idxOf j]! = s := by
        funext a
        apply propext
        show (canon (G.map (nroot a)) = w ∧
            (firstUse (G.map (nroot a))).idxOf (if j < N then nroot a j else N) = s) ↔ _
        rw [ite_eq_left lower, idxOf_read G (nroot a) member]
        constructor
        · rintro ⟨seated, slotted⟩
          rw [seated] at slotted
          exact ⟨seated, slotted⟩
        · rintro ⟨seated, slotted⟩
          exact ⟨seated, by rw [seated]; exact slotted⟩
      rw [reads, measure_and_const, canonMass]
      have memberTrue : decide (j ∈ G) = true := decide_eq_true member
      show _ = ENNReal.ofReal ((if (decide (j ∈ G) && decide (w[G.idxOf j]! = s)) = true
          then eppf α 0 w else 0) +
        (if decide (j ∈ G) = true then 0 else eppf α 0 w * seatFactor α 0 w s))
      rw [memberTrue]
      by_cases test : w[G.idxOf j]! = s
      · have testTrue : decide (w[G.idxOf j]! = s) = true := decide_eq_true test
        rw [ite_eq_left test]
        simp only [testTrue, Bool.and_self, ↓reduceIte]
        congr 1
        grind
      · have testFalse : decide (w[G.idxOf j]! = s) = false := decide_eq_false test
        rw [ite_eq_right test, ← ofReal_zero']
        simp only [testFalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        grind
    · have extended : Seat j = fun a => canon ((G ++ [j]).map (nroot a)) = w ++ [s] := by
        funext a
        apply propext
        show (canon (G.map (nroot a)) = w ∧
            (firstUse (G.map (nroot a))).idxOf (if j < N then nroot a j else N) = s) ↔ _
        rw [ite_eq_left lower, List.map_append, List.map_singleton, canon_snoc]
        constructor
        · rintro ⟨seated, slotted⟩
          rw [seated, slotted]
        · intro joined
          obtain ⟨seated, slotted⟩ := List.append_inj' joined rfl
          exact ⟨seated, List.singleton_inj.mp slotted⟩
      have grown : (G ++ [j]).Nodup :=
        List.nodup_append.mpr ⟨distinct, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun g inside k single same => by
            rw [List.mem_singleton] at single
            exact member (single ▸ same ▸ inside)⟩
      have grownBound : ∀ r ∈ G ++ [j], r < N := by
        intro r inside
        rcases List.mem_append.mp inside with old | new
        · exact bound r old
        · rw [List.mem_singleton] at new
          rw [new]
          exact lower
      rw [extended, earlier (G ++ [j]) grown grownBound (w ++ [s])
        (valid_snoc_iff.mpr ⟨valid, seat⟩) (by simp [length]),
        eppf_snoc params valid s seat]
      have memberFalse : decide (j ∈ G) = false := decide_eq_false member
      show _ = ENNReal.ofReal ((if (decide (j ∈ G) && decide (w[G.idxOf j]! = s)) = true
          then eppf α 0 w else 0) +
        (if decide (j ∈ G) = true then 0 else eppf α 0 w * seatFactor α 0 w s))
      simp only [memberFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      congr 1
      grind
  have fresh : pointers (Seat N) =
      ENNReal.ofReal (if s = tables w then eppf α 0 w else 0) := by
    have reads : Seat N = fun a => canon (G.map (nroot a)) = w ∧ tables w = s := by
      funext a
      apply propext
      show (canon (G.map (nroot a)) = w ∧
          (firstUse (G.map (nroot a))).idxOf (if N < N then nroot a N else N) = s) ↔ _
      rw [ite_eq_right (Nat.lt_irrefl N), idxOf_absent G a bound]
      constructor
      · rintro ⟨seated, slotted⟩
        rw [seated] at slotted
        exact ⟨seated, slotted⟩
      · rintro ⟨seated, slotted⟩
        exact ⟨seated, by rw [seated]; exact slotted⟩
    rw [reads, measure_and_const, canonMass]
    by_cases opened : s = tables w
    · rw [ite_eq_left opened.symm, ite_eq_left opened]
    · rw [ite_eq_right (fun same => opened same.symm), ite_eq_right opened, ofReal_zero']
  let share : selection.Carrier := 1 / (((N : Nat) : selection.Carrier) + α)
  have shareNonnegative : 0 ≤ share := share_nonnegative positive N (by grind)
  have copies : ENNReal.partialSum (fun j => ENNReal.mul
        (ENNReal.ofReal (1 / (((N : Nat) : selection.Carrier) + α))) (pointers (Seat j))) N =
      ENNReal.ofReal (share * (sumBelow inside N + sumBelow outside N)) := by
    rw [partialSum_congr_below (right := fun j => ENNReal.ofReal (share * (inside j + outside j))) N
      fun j lower => by
        rw [below j lower]
        exact ofReal_mul' shareNonnegative
          (by have := insideNonnegative j; have := outsideNonnegative j; grind),
      partialSum_ofReal (fun j => product_nonnegative shareNonnegative
        (by have := insideNonnegative j; have := outsideNonnegative j; grind)) N,
      sumBelow_mul_left share (fun j => inside j + outside j) N, sumBelow_add]
  rw [copies, fresh]
  have members : (List.range N).countP (fun j => decide (j ∈ G)) = G.length := by
    have := countP_range_mem distinct bound (fun _ => true)
    simp only [Bool.and_true, List.countP_true] at this
    exact this
  have size : G.length ≤ N := by
    have := List.countP_le_length (p := fun j => decide (j ∈ G)) (l := List.range N)
    rw [members, List.length_range] at this
    exact this
  have insideSum : sumBelow inside N = ((w.count s : Nat) : selection.Carrier) * eppf α 0 w := by
    have := sumBelow_indicator (fun j => decide (j ∈ G) && decide (w[G.idxOf j]! = s))
      (eppf α 0 w) 0 N
    rw [countP_range_mem distinct bound (fun j => decide (w[G.idxOf j]! = s)),
      countP_idxOf distinct w length s] at this
    show sumBelow (fun j => if (decide (j ∈ G) && decide (w[G.idxOf j]! = s)) = true
      then eppf α 0 w else 0) N = _
    rw [this]
    grind
  have outsideSum : sumBelow outside N =
      ((N - G.length : Nat) : selection.Carrier) * (eppf α 0 w * seatFactor α 0 w s) := by
    have := sumBelow_indicator (fun j => decide (j ∈ G)) 0
      (eppf α 0 w * seatFactor α 0 w s) N
    rw [members] at this
    show sumBelow (fun j => if decide (j ∈ G) = true
      then 0 else eppf α 0 w * seatFactor α 0 w s) N = _
    rw [this]
    grind
  rw [insideSum, outsideSum]
  have identity := seat_identity positive valid seat
  have cast : ((N : Nat) : selection.Carrier) =
      ((G.length : Nat) : selection.Carrier) + ((N - G.length : Nat) : selection.Carrier) := by
    have split : N = G.length + (N - G.length) := by omega
    calc ((N : Nat) : selection.Carrier)
        = ((G.length + (N - G.length) : Nat) : selection.Carrier) := by rw [← split]
      _ = _ := by grind
  have nonzero : ((N : Nat) : selection.Carrier) + α ≠ 0 := by
    have := natCast_nonnegative N
    grind
  have copyNonnegative : 0 ≤ share * (((w.count s : Nat) : selection.Carrier) * eppf α 0 w +
      ((N - G.length : Nat) : selection.Carrier) * (eppf α 0 w * seatFactor α 0 w s)) :=
    product_nonnegative shareNonnegative (by
      have one := product_nonnegative (natCast_nonnegative (w.count s)) eNonnegative
      have two := product_nonnegative (natCast_nonnegative (N - G.length))
        (product_nonnegative eNonnegative fNonnegative)
      grind)
  have freshShare := share_nonnegative positive N (le_of_lt positive)
  by_cases opened : s = tables w
  · rw [ite_eq_left opened] at identity ⊢
    rw [ofReal_mul' freshShare eNonnegative, ofReal_add' copyNonnegative
      (product_nonnegative freshShare eNonnegative)]
    congr 1
    rw [length] at identity
    grind
  · rw [ite_eq_right opened] at identity ⊢
    rw [ofReal_zero', ENNReal.mul_zero, ENNReal.add_zero]
    congr 1
    rw [length] at identity
    grind

/-- The roots of the urn's pointers at distinct indices seat as the Chinese restaurant process:
their canonical seating has the Ewens law, whatever the indices. -/
theorem pattern_law {α : selection.Carrier} (positive : 0 < α) {pointers : Measure Pointers}
    (product : Pi.IsProduct pointers (urnPointer α)) :
    ∀ N (R : List Nat), R.Nodup → (∀ r ∈ R, r < N) → ∀ π, Valid π → π.length = R.length →
      pointers (fun a => canon (R.map (nroot a)) = π) = ENNReal.ofReal (eppf α 0 π) := by
  have params : AdmissiblePY α 0 := Or.inl ⟨by grind, by grind, by grind⟩
  intro N
  induction N with
  | zero =>
      intro R _ bound π _ length
      have empty : R = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun r member => Nat.not_lt_zero r (bound r member)
      subst empty
      have none : π = [] := List.eq_nil_of_length_eq_zero length
      subst none
      have whole : (fun a : Nat → Nat => canon (([] : List Nat).map (nroot a)) = []) = Set.univ :=
        funext fun _ => propext ⟨fun _ => trivial, fun _ => rfl⟩
      rw [whole, product.probability.univ_eq_one]
      unfold eppf
      rw [ite_eq_left rfl, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]
  | succ N induction =>
      intro R distinct bound π valid length
      rcases (Classical.em (N ∈ R)).symm with present | present
      · exact induction R distinct (fun r member => by
          have lower := bound r member
          have other : r ≠ N := fun same => present (same ▸ member)
          omega) π valid length
      obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp present
      have size : R.length = (R.eraseIdx i).length + 1 := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      have absent : N ∉ R.eraseIdx i := by
        intro member
        obtain ⟨j, hj, different, same⟩ := List.mem_eraseIdx_iff_getElem.mp member
        rw [← at_] at same
        exact different ((distinct.getElem_inj (hi := hj) (hj := hi)).mp same)
      have erasedBound : ∀ g ∈ R.eraseIdx i, g < N := by
        intro g member
        have lower := bound g (List.mem_of_mem_eraseIdx member)
        have other : g ≠ N := fun same => absent (same ▸ member)
        omega
      have πlength : π.length = (R.eraseIdx i).length + 1 := length.trans size
      let index : Fin ((R.eraseIdx i).length + 1) := ⟨i, by omega⟩
      obtain ⟨wValid, wLength, seat⟩ := siteView_valid index πlength
      have split : eppf α 0 π =
          eppf α 0 (deleteCanon index π) * seatFactor α 0 (deleteCanon index π) (slot index π) := by
        calc eppf α 0 π = eppf α 0 (insertCanon index.val (deleteCanon index π) (slot index π)) := by
              rw [insert_siteView index valid πlength]
          _ = _ := eppf_site params index wValid seat
      have event : (fun a => canon (R.map (nroot a)) = π) = fun a =>
          canon ((R.eraseIdx i).map (nroot a)) = deleteCanon index π ∧
            (firstUse ((R.eraseIdx i).map (nroot a))).idxOf (nroot a N) = slot index π := by
        funext a
        apply propext
        have sited := canon_site_iff R i hi (nroot a) valid length
        rw [at_] at sited
        exact sited
      rw [event, split]
      exact seat_mass positive product (induction) (List.Nodup.eraseIdx i distinct) erasedBound
        wValid (by rw [wLength]) seat

end Seating

section Reads

universe w

/-! ### Reads of the copy urn at distinct indices -/

/-- The seating of the roots at a tuple of indices, as a history of first-use labels. -/
noncomputable def rootPattern {n : Nat} (keys : Fin n → Nat) (a : Nat → Nat) : Fin n → Nat :=
  fun k => (firstUse ((List.ofFn keys).map (nroot a))).idxOf (nroot a (keys k))

theorem toList_rootPattern {n : Nat} (keys : Fin n → Nat) (a : Nat → Nat) :
    toList (rootPattern keys a) = canon ((List.ofFn keys).map (nroot a)) := by
  unfold toList rootPattern canon
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem rootPattern_measurable {n : Nat} (keys : Fin n → Nat) :
    MeasurableMap Pointers (historySpace (Space.discrete Nat) n) (rootPattern keys) := by
  intro set _
  have equal : Set.preimage (rootPattern keys) set = fun a =>
      (fun L : List Nat => set fun k => (firstUse L).idxOf (L.getD k.val 0))
        ((List.ofFn keys).map (nroot a)) := by
    funext a
    show set (rootPattern keys a) = set _
    congr 1
    funext k
    unfold rootPattern
    congr 1
    simp [List.getD_eq_getElem?_getD, k.isLt]
  rw [equal]
  exact roots_event_measurable (List.ofFn keys)
    (fun L => set fun k => (firstUse L).idxOf (L.getD k.val 0))

theorem nodup_ofFn_of_injective {n : Nat} {keys : Fin n → Nat} (injective : Function.Injective keys) :
    (List.ofFn keys).Nodup := by
  refine List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj equal => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn] at equal
  exact congrArg Fin.val (injective equal)

theorem exists_bound (R : List Nat) : ∃ N, ∀ r ∈ R, r < N := by
  induction R with
  | nil => exact ⟨0, fun r member => nomatch member⟩
  | cons r rest induction =>
      obtain ⟨N, below⟩ := induction
      refine ⟨max N (r + 1), fun other member => ?_⟩
      rcases List.mem_cons.mp member with same | later
      · rw [same]; omega
      · have := below other later; omega

theorem rootPattern_singleton {α : selection.Carrier} (positive : 0 < α) {pointers : Measure Pointers}
    (product : Pi.IsProduct pointers (urnPointer α)) {n : Nat} (keys : Fin n → Nat)
    (injective : Function.Injective keys) (history : Fin n → Nat) :
    (pointers.map (rootPattern keys) (rootPattern_measurable keys)) (Set.singleton history) =
      @ite _ (Valid (toList history)) (Classical.propDecidable _)
        (ENNReal.ofReal (eppf α 0 (toList history))) ENNReal.zero := by
  rw [Measure.map_apply _ _ _ (historySpace_nat_measurable n _)]
  have equal : Set.preimage (rootPattern keys) (Set.singleton history) =
      fun a => canon ((List.ofFn keys).map (nroot a)) = toList history := by
    funext a
    apply propext
    show rootPattern keys a = history ↔ _
    rw [← toList_rootPattern]
    exact ⟨fun same => by rw [same], fun same => toList_injective same⟩
  rw [equal]
  by_cases valid : Valid (toList history)
  · rw [ite_eq_left valid]
    obtain ⟨N, bound⟩ := exists_bound (List.ofFn keys)
    exact pattern_law positive product N (List.ofFn keys) (nodup_ofFn_of_injective injective) bound
      (toList history) valid (by unfold toList; rw [List.length_ofFn, List.length_ofFn])
  · rw [ite_eq_right valid]
    have none : (fun a => canon ((List.ofFn keys).map (nroot a)) = toList history) = Set.empty :=
      funext fun a => propext ⟨fun same => absurd (same ▸ (canon_valid _).1) valid,
        fun inside => inside.elim⟩
    rw [none, Measure.empty_apply]

/-- The seating of the urn's roots has one law at any distinct indices. -/
theorem rootPattern_reindex {α : selection.Carrier} (positive : 0 < α) {pointers : Measure Pointers}
    (product : Pi.IsProduct pointers (urnPointer α)) {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    pointers.map (rootPattern keys) (rootPattern_measurable keys) =
      pointers.map (rootPattern other) (rootPattern_measurable other) :=
  Measure.ext_of_atoms (encodeTuple n) (encodeTuple_injective n)
    (fun _ => historySpace_nat_measurable n _) fun history => by
      rw [rootPattern_singleton positive product keys injective,
        rootPattern_singleton positive product other otherInjective]

theorem idxOf_injective {l : List Nat} {x y : Nat} (left : x ∈ l) (right : y ∈ l)
    (equal : l.idxOf x = l.idxOf y) : x = y := by
  have first := List.getElem_idxOf (List.idxOf_lt_length_of_mem left)
  have second := List.getElem_idxOf (List.idxOf_lt_length_of_mem right)
  rw [← first, ← second]
  simp only [equal]

theorem readAt_measurable {β : Type w} {target : Space β} (key : Nat) :
    MeasurableMap (Space.product Pointers (Space.pi fun _ : Nat => target)) target
      (fun pair => pair.2 (nroot pair.1 key)) :=
  MeasurableMap.comp
    (MeasurableMap.uncurry_of_countable_first (source := Space.pi fun _ : Nat => target)
      (target := target) id (fun _ _ equal => equal)
      (function := fun index (values : Nat → β) => values index)
      fun index => Space.coordinate_measurable (fun _ : Nat => target) index)
    (Space.pair_measurable (MeasurableMap.comp (nroot_measurable key) (Space.first_measurable _ _))
      (Space.second_measurable _ _))

theorem copyTable_nat_measurable {β : Type w} {target : Space β} :
    MeasurableMap (Space.product Pointers (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Nat => target) (fun pair key => pair.2 (nroot pair.1 key)) :=
  Space.pi_measurable fun key => readAt_measurable key

theorem reads_measurable {β : Type w} {target : Space β} {n : Nat} (keys : Fin n → Nat) :
    MeasurableMap (Space.product Pointers (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Fin n => target) (fun pair position => pair.2 (nroot pair.1 (keys position))) :=
  Space.pi_measurable fun position => readAt_measurable (keys position)

theorem history_ennrealMeasurable {n : Nat} (function : (Fin n → Nat) → ENNReal) :
    ENNRealMeasurable (historySpace (Space.discrete Nat) n) function :=
  fun _ => historySpace_nat_measurable n _

theorem reads_mixture_apply {β : Type w} {target : Space β}
    {pointers : Measure Pointers} {law : Measure target}
    {fresh : Measure (Space.pi fun _ : Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law) (freshFinite : Measure.SFinite fresh)
    {n : Nat} (indices : Fin n → Nat) (set : Set (Fin n → β))
    (measurable : (Space.pi fun _ : Fin n => target).Measurable set) :
    ((Measure.prod pointers fresh freshFinite).map
      (fun pair position => pair.2 (nroot pair.1 (indices position)))
        (reads_measurable indices)) set =
      lintegral (pointers.map (rootPattern indices) (rootPattern_measurable indices)) fun history =>
        (fresh.map (fun point position => point (history position))
          (Space.pi_reindex (fun _ : Nat => target) history)) set := by
  have drawsProduct := freshProduct.reindex (fun position : Fin n => position.val)
    (fun _ _ equal => Fin.ext equal)
  rw [Measure.map_apply _ _ _ measurable, Measure.prod_apply _ _ _ (reads_measurable indices measurable),
    lintegral_map _ _ _ (history_ennrealMeasurable _)]
  apply lintegral_congr
  intro a
  have repeated : ∀ k j, nroot a (indices k) = nroot a (indices j) ↔
      rootPattern indices a k = rootPattern indices a j := by
    intro k j
    have member : ∀ position, nroot a (indices position) ∈
        firstUse ((List.ofFn indices).map (nroot a)) := fun position =>
      (mem_firstUse _ _).mpr (List.mem_map.mpr ⟨indices position,
        List.mem_ofFn.mpr ⟨position, rfl⟩, rfl⟩)
    constructor
    · intro equal
      show (firstUse _).idxOf _ = (firstUse _).idxOf _
      rw [equal]
    · exact idxOf_injective (member k) (member j)
  have congr := freshProduct.reads_congr (fun position => nroot a (indices position))
    (rootPattern indices a) repeated drawsProduct
  rw [← congr, Measure.map_apply _ _ _ measurable]
  rfl

/-- The copy urn's table, fresh values read at the roots of the urn's pointers, has one law at
any distinct indices. -/
theorem reads_reindex {β : Type w} {target : Space β} {α : selection.Carrier} (positive : 0 < α)
    {pointers : Measure Pointers} (product : Pi.IsProduct pointers (urnPointer α))
    {law : Measure target} {fresh : Measure (Space.pi fun _ : Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law) (freshFinite : Measure.SFinite fresh)
    {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (keys position))) (reads_measurable keys) =
      (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (other position))) (reads_measurable other) := by
  apply Measure.ext
  intro set measurable
  rw [reads_mixture_apply freshProduct freshFinite keys set measurable,
    reads_mixture_apply freshProduct freshFinite other set measurable,
    rootPattern_reindex positive product keys other injective otherInjective]

end Reads

section Predictive

universe u v
variable {γ : Type u} {β : Type v} {source : Space γ} {target : Space β}

theorem fallback_measurable :
    MeasurableMap (Space.product (Space.sum (Space.discrete Unit) target) target) target
      (fun pair : Sum Unit β × β => Sum.elim (fun _ => pair.2) id pair.1) := by
  have joined : MeasurableMap (Space.product (Space.sum (Space.discrete Unit) target) target) target
      (fun pair : Sum Unit β × β => Sum.elim (fun inner : Unit × β => inner.2)
        (fun inner : β × β => inner.1)
        (Sum.elim (fun value => Sum.inl (value, pair.2)) (fun value => Sum.inr (value, pair.2))
          pair.1)) := MeasurableMap.comp
    (MeasurableMap.sum_elim (Space.second_measurable (Space.discrete Unit) target)
      (Space.first_measurable target target))
    (Space.distribute_sum_measurable (Space.discrete Unit) target target)
  have equal : (fun pair : Sum Unit β × β => Sum.elim (fun _ => pair.2) id pair.1) =
      fun pair => Sum.elim (fun inner : Unit × β => inner.2) (fun inner : β × β => inner.1)
        (Sum.elim (fun value => Sum.inl (value, pair.2)) (fun value => Sum.inr (value, pair.2))
          pair.1) := by
    funext pair
    cases pair.1 <;> rfl
  rw [equal]
  exact @joined

/-- Copying from a natural key is measurable. -/
theorem copyResolve_nat_measurable :
    MeasurableMap (Space.product (RecSource (Space.discrete Nat) source target)
      (Space.product (Space.discrete Nat) target)) target copyResolve := by
  have indexed : MeasurableMap (Space.product (Space.discrete Nat)
      (Space.product (maskedSpace Nat target) target)) target
      (fun pair : Nat × (Masked Nat β × β) => Sum.elim (fun _ => pair.2.2) id (pair.2.1 pair.1)) :=
    MeasurableMap.uncurry_of_countable_first
    (source := Space.product (maskedSpace Nat target) target) (target := target) id
    (fun _ _ equal => equal)
    (function := fun index (pair : Masked Nat β × β) => Sum.elim (fun _ => pair.2) id (pair.1 index))
    fun index => MeasurableMap.comp (before := fun pair : Masked Nat β × β => (pair.1 index, pair.2))
      fallback_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable
          (fun _ : Nat => Space.sum (Space.discrete Unit) target) index) (Space.first_measurable _ _))
        (Space.second_measurable _ _))
  have composite : MeasurableMap (Space.product (RecSource (Space.discrete Nat) source target)
      (Space.product (Space.discrete Nat) target)) target
      (fun pair : (Nat × Masked Nat β × γ) × (Nat × β) =>
        Sum.elim (fun _ => pair.2.2) id (pair.1.2.1 pair.2.1)) :=
    MeasurableMap.comp (before := fun pair : (Nat × Masked Nat β × γ) × (Nat × β) =>
      (pair.2.1, (pair.1.2.1, pair.2.2))) indexed
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _)
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  exact @composite

/-- The urn's body at index `n`: copy an earlier entry with mass `1 / (n + α)` each, or draw
from the base with mass `α / (n + α)`. -/
theorem lintegral_urnBody {α : selection.Carrier} {law : Measure target}
    (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability) (n : Nat)
    (table : Nat → β) (input : γ) {function : β → ENNReal}
    (measurable : ENNRealMeasurable target function) :
    lintegral ((Measure.prod (urnPointer α n) law lawFinite).map
        (fun value => copyResolve ((n, lowerTable WellOrder.nat id n table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (n, lowerTable WellOrder.nat id n table, input))) function =
      ENNReal.add
        (ENNReal.partialSum (fun j =>
          ENNReal.mul (ENNReal.ofReal (1 / ((n : selection.Carrier) + α))) (function (table j))) n)
        (ENNReal.mul (ENNReal.ofReal (α / ((n : selection.Carrier) + α))) (lintegral law function)) := by
  rw [lintegral_map _ _ _ measurable,
    lintegral_prod _ _ _ (measurable.comp (resolve_section_measurable (copyResolve_nat_measurable (source := source))
      (n, lowerTable WellOrder.nat id n table, input))),
    lintegral_urnPointer]
  have copies : ∀ j, j < n →
      lintegral law (fun value => function (copyResolve
        ((n, lowerTable WellOrder.nat id n table, input), (j, value)))) = function (table j) := by
    intro j below
    have read : ∀ value, copyResolve ((n, lowerTable WellOrder.nat id n table, input), (j, value)) =
        table j := by
      intro value
      show Sum.elim (fun _ => value) id (lowerTable WellOrder.nat id n table j) = table j
      rw [lowerTable_below (show WellOrder.nat.lt (id j) n from below)]
      rfl
    simp only [read]
    rw [lintegral_const, lawProbability.univ_eq_one, ENNReal.mul_one]
  have fresh : lintegral law (fun value => function (copyResolve
      ((n, lowerTable WellOrder.nat id n table, input), (n, value)))) = lintegral law function := by
    have read : ∀ value, copyResolve ((n, lowerTable WellOrder.nat id n table, input), (n, value)) =
        value := by
      intro value
      show Sum.elim (fun _ => value) id (lowerTable WellOrder.nat id n table n) = value
      rw [lowerTable_above (show ¬WellOrder.nat.lt (id n) n from Nat.lt_irrefl n)]
      rfl
    simp only [read]
  rw [fresh, partialSum_congr_below n fun j below => by rw [copies j below]]

/-- Given the entries below `n`, the urn's entry at `n` copies each with mass `1 / (n + α)` or
draws from the base with mass `α / (n + α)`. -/
theorem predictive_dense {α : selection.Carrier}
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (copies : ∀ key table, body (key, lowerTable WellOrder.nat id key table, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key table, input)))
    (n : Nat) {function : β → ENNReal} (measurable : ENNRealMeasurable target function)
    {test : Masked Nat β → ENNReal} (testMeasurable : ENNRealMeasurable (maskedSpace Nat target) test) :
    lintegral table (fun values =>
        ENNReal.mul (test (lowerTable WellOrder.nat id n values)) (function (values n))) =
      lintegral table (fun values =>
        ENNReal.mul (test (lowerTable WellOrder.nat id n values))
          (ENNReal.add
            (ENNReal.partialSum (fun j => ENNReal.mul
              (ENNReal.ofReal (1 / ((n : selection.Carrier) + α))) (function (values j))) n)
            (ENNReal.mul (ENNReal.ofReal (α / ((n : selection.Carrier) + α)))
              (lintegral law function)))) := by
  refine (layered.lintegral_coordinate n measurable testMeasurable).trans ?_
  apply lintegral_congr
  intro values
  show ENNReal.mul _ (lintegral (body (n, lowerTable WellOrder.nat id n values, input)) function) = _
  rw [copies, lintegral_urnBody (source := source) lawFinite lawProbability n values input measurable]
  rfl

end Predictive

section Model

universe u v
variable {γ : Type u} {β : Type v} {source : Space γ} {target : Space β}

theorem prod_map_second {δ : Type} {first : Space δ} (left : Measure first) (right : Measure target)
    (rightFinite : Measure.SFinite right) :
    (Measure.prod left right rightFinite).map (fun pair => pair.2) (Space.second_measurable first target) =
      Measure.smul (left Set.univ) right := by
  apply Measure.ext
  intro set setMeasurable
  have product : Set.preimage (fun pair : δ × β => pair.2) set = Set.product Set.univ set := by
    apply Set.ext
    intro pair
    exact ⟨fun member => ⟨True.intro, member⟩, fun member => member.2⟩
  rw [Measure.map_apply _ _ _ setMeasurable, product,
    Measure.prod_apply_product left right rightFinite first.univ setMeasurable,
    Measure.smul_apply_measurable _ _ setMeasurable]

theorem prod_probability' {δ : Type} {first : Space δ} {left : Measure first} {right : Measure target}
    (rightFinite : Measure.SFinite right) (leftProbability : left.IsProbability)
    (rightProbability : right.IsProbability) :
    (Measure.prod left right rightFinite).IsProbability := by
  constructor
  have whole : (Set.univ : Set (δ × β)) = Set.product Set.univ Set.univ :=
    Set.ext fun _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  rw [whole, Measure.prod_apply_product _ _ _ first.univ target.univ,
    leftProbability.univ_eq_one, rightProbability.univ_eq_one, ENNReal.one_mul]

/-- The urn's choice at a key: its pointer beside a fresh draw from the base. -/
noncomputable def urnChoice (α : selection.Carrier) (law : Measure target)
    (lawFinite : Measure.SFinite law) :
    Kernel (Space.product (Space.discrete Nat) source) (Space.product (Space.discrete Nat) target) where
  toFun := fun point => Measure.prod (urnPointer α point.1) law lawFinite
  measurable := fun {set} _ =>
    (ENNRealMeasurable.from_discrete
      (fun key => Measure.prod (urnPointer α key) law lawFinite set)).comp
      (Space.first_measurable _ _)

/-- A layered law with the urn's body is fresh values read at the roots of the urn's pointers. -/
theorem urn_representation {α : selection.Carrier} (positive : 0 < α)
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table) (probability : table.IsProbability)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target)
    (copies : ∀ key table, body (key, lowerTable WellOrder.nat id key table, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key table, input))) :
    ∃ (pointers : Measure Pointers) (fresh : Measure (Space.pi fun _ : Nat => target))
      (freshFinite : Measure.SFinite fresh),
      Pi.IsProduct pointers (urnPointer α) ∧ Pi.IsProduct fresh (fun _ => law) ∧
        table = (Measure.prod pointers fresh freshFinite).map
          (fun pair key => pair.2 (nroot pair.1 key)) copyTable_nat_measurable := by
  let choice := urnChoice (source := source) α law lawFinite
  have choiceProbability : ∀ point, (choice point).IsProbability := fun point =>
    prod_probability' lawFinite (urnPointer_probability positive point.1) lawProbability
  let selection := Randomizer.ofStandardBorel choice
    (StandardBorel.product StandardBorel.natural presentation) choiceProbability
  have choices := pi_isProduct id (fun _ _ equal => equal) selection input
  have pointersProduct := (choices.map (fun _ pair => pair.1)
    (fun _ => Space.first_measurable _ _)).congr_laws fun key => by
      show (Measure.prod (urnPointer α key) law lawFinite).map (fun pair => pair.1)
        (Space.first_measurable _ _) = urnPointer α key
      rw [Measure.prod_map_first, lawProbability.univ_eq_one, Measure.one_smul]
  have freshProduct := (choices.map (fun _ pair => pair.2)
    (fun _ => Space.second_measurable _ _)).congr_laws (other := fun _ => law) fun key => by
      show (Measure.prod (urnPointer α key) law lawFinite).map (fun pair => pair.2)
        (Space.second_measurable _ _) = law
      rw [prod_map_second, (urnPointer_probability positive key).univ_eq_one, Measure.one_smul]
  have freshFinite := Measure.SFinite.ofFinite freshProduct.probability.to_finite
  refine ⟨_, _, freshFinite, pointersProduct, freshProduct, ?_⟩
  have resolvedLayered : IsLayered WellOrder.nat id
      (resolvedBody selection (copyResolve_nat_measurable (source := source))) input table :=
    layered.congr_lower fun key table =>
      (resolvedBody_apply selection copyResolve_nat_measurable _).trans (copies key table).symm
  exact resolvedLayered.eq_copy probability id (fun _ _ equal => equal) selection
    copyResolve_nat_measurable (pointerLaws := urnPointer α) (freshLaws := fun _ => law)
    (fun _ => lawFinite) (fun _ => rfl) pointersProduct freshProduct freshFinite
    fun key lower => resolvedBody_apply selection copyResolve_nat_measurable (key, lower, input)

/-- A layered law with the urn's body read at distinct indices has one law at any of them. -/
theorem table_reads_reindex {α : selection.Carrier} (positive : 0 < α)
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table) (probability : table.IsProbability)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target)
    (copies : ∀ key table, body (key, lowerTable WellOrder.nat id key table, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key table, input)))
    {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    table.map (fun values position => values (keys position))
        (Space.pi_reindex (fun _ : Nat => target) keys) =
      table.map (fun values position => values (other position))
        (Space.pi_reindex (fun _ : Nat => target) other) := by
  obtain ⟨pointers, fresh, freshFinite, pointersProduct, freshProduct, represented⟩ :=
    urn_representation positive layered probability lawFinite lawProbability presentation copies
  rw [represented, Measure.map_comp, Measure.map_comp]
  exact reads_reindex positive pointersProduct freshProduct freshFinite keys other injective
    otherInjective

theorem snoc_injective {n : Nat} {keys : Fin n → Nat} (injective : Function.Injective keys)
    {x : Nat} (fresh : ∀ k, keys k ≠ x) : Function.Injective (snoc keys x) := by
  intro i j equal
  unfold snoc at equal
  by_cases left : i.val < n
  · by_cases right : j.val < n
    · rw [dite_eq_left left, dite_eq_left right] at equal
      exact Fin.ext (by simpa using congrArg Fin.val (injective equal))
    · rw [dite_eq_left left, dite_eq_right right] at equal
      exact absurd equal (fresh _)
  · by_cases right : j.val < n
    · rw [dite_eq_right left, dite_eq_left right] at equal
      exact absurd equal.symm (fresh _)
    · have := i.isLt
      have := j.isLt
      exact Fin.ext (by omega)

theorem partialSum_measurable {δ : Type v} {space : Space δ} {terms : Nat → δ → ENNReal}
    (measurable : ∀ j, ENNRealMeasurable space (terms j)) :
    ∀ count, ENNRealMeasurable space (fun value => ENNReal.partialSum (fun j => terms j value) count) :=
  ENNRealMeasurable.partialSum measurable

/-- The urn's predictive. Given its entries at distinct indices, the urn's entry at a further index
copies each of them with mass `1 / (n + α)`, or draws from the base with mass `α / (n + α)`. -/
theorem predictive {α : selection.Carrier} (positive : 0 < α)
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table) (probability : table.IsProbability)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target)
    (copies : ∀ key table, body (key, lowerTable WellOrder.nat id key table, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key table, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key table, input)))
    (point : β) {n : Nat} (keys : Fin n → Nat) (injective : Function.Injective keys) (x : Nat)
    (fresh : ∀ k, keys k ≠ x)
    {test : (Fin n → β) → ENNReal} (testMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin n => target) test)
    {function : β → ENNReal} (measurable : ENNRealMeasurable target function) :
    lintegral table (fun values => ENNReal.mul (test fun k => values (keys k)) (function (values x))) =
      lintegral table (fun values => ENNReal.mul (test fun k => values (keys k))
        (ENNReal.add
          (ENNReal.partialSum (fun j => if below : j < n then
              ENNReal.mul (ENNReal.ofReal (1 / ((n : selection.Carrier) + α)))
                (function (values (keys ⟨j, below⟩)))
            else ENNReal.zero) n)
          (ENNReal.mul (ENNReal.ofReal (α / ((n : selection.Carrier) + α))) (lintegral law function)))) := by
  let joint := snoc keys x
  let dense : Fin (n + 1) → Nat := fun position => position.val
  have reindexed := table_reads_reindex positive layered probability lawFinite lawProbability
    presentation copies joint dense (snoc_injective injective fresh) (fun _ _ equal => Fin.ext equal)
  have restrict : MeasurableMap (Space.pi fun _ : Fin (n + 1) => target) (Space.pi fun _ : Fin n => target)
      (fun values k => values k.castSucc) :=
    Space.pi_reindex (fun _ : Fin (n + 1) => target) Fin.castSucc
  let entry : (Fin (n + 1) → β) → ENNReal := fun values =>
    ENNReal.mul (test fun k => values k.castSucc) (function (values (Fin.last n)))
  have entryMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (n + 1) => target) entry :=
    ENNRealMeasurable.mul (testMeasurable.comp restrict)
      (measurable.comp (Space.coordinate_measurable (fun _ : Fin (n + 1) => target) (Fin.last n)))
  let share : (Fin (n + 1) → β) → ENNReal := fun values =>
    ENNReal.mul (test fun k => values k.castSucc)
      (ENNReal.add
        (ENNReal.partialSum (fun j => if below : j < n then
            ENNReal.mul (ENNReal.ofReal (1 / ((n : selection.Carrier) + α)))
              (function (values (Fin.castSucc ⟨j, below⟩)))
          else ENNReal.zero) n)
        (ENNReal.mul (ENNReal.ofReal (α / ((n : selection.Carrier) + α))) (lintegral law function)))
  have shareMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (n + 1) => target) share := by
    refine ENNRealMeasurable.mul (testMeasurable.comp restrict)
      (ENNRealMeasurable.add (partialSum_measurable (fun j => ?_) n)
        (ENNRealMeasurable.constant _ _))
    by_cases below : j < n
    · simp only [dite_eq_left below]
      exact ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
        (measurable.comp (Space.coordinate_measurable (fun _ : Fin (n + 1) => target) _))
    · simp only [dite_eq_right below]
      exact ENNRealMeasurable.constant _ _
  have transfer : ∀ (integrand : (Fin (n + 1) → β) → ENNReal),
      ENNRealMeasurable (Space.pi fun _ : Fin (n + 1) => target) integrand →
      lintegral table (fun values => integrand fun position => values (joint position)) =
        lintegral table (fun values => integrand fun position => values position.val) := by
    intro integrand integrandMeasurable
    rw [← lintegral_map table _ (Space.pi_reindex (fun _ : Nat => target) joint) integrandMeasurable,
      reindexed, lintegral_map table _ _ integrandMeasurable]
  have atJoint : ∀ values : Nat → β, (fun k : Fin n => values (joint k.castSucc)) =
      fun k => values (keys k) := fun values => funext fun k => by
    show values (snoc keys x k.castSucc) = _
    rw [snoc_castSucc]
  have left : lintegral table (fun values =>
        ENNReal.mul (test fun k => values (keys k)) (function (values x))) =
      lintegral table (fun values => entry fun position => values (joint position)) := by
    apply lintegral_congr
    intro values
    show _ = ENNReal.mul (test fun k => values (joint k.castSucc)) (function (values (snoc keys x (Fin.last n))))
    rw [atJoint, snoc_last]
  have right : lintegral table (fun values => ENNReal.mul (test fun k => values (keys k))
        (ENNReal.add
          (ENNReal.partialSum (fun j => if below : j < n then
              ENNReal.mul (ENNReal.ofReal (1 / ((n : selection.Carrier) + α)))
                (function (values (keys ⟨j, below⟩)))
            else ENNReal.zero) n)
          (ENNReal.mul (ENNReal.ofReal (α / ((n : selection.Carrier) + α))) (lintegral law function)))) =
      lintegral table (fun values => share fun position => values (joint position)) := by
    apply lintegral_congr
    intro values
    show _ = ENNReal.mul (test fun k => values (joint k.castSucc)) _
    rw [atJoint]
    congr 2
    apply partialSum_congr_below n
    intro j below
    rw [dite_eq_left below, dite_eq_left below]
    show _ = ENNReal.mul _ (function (values (snoc keys x (Fin.castSucc ⟨j, below⟩))))
    rw [snoc_castSucc]
  let lowerTest : Masked Nat β → ENNReal := fun lower =>
    test fun k => Sum.elim (fun _ => point) id (lower k.val)
  have lowerTestMeasurable : ENNRealMeasurable (maskedSpace Nat target) lowerTest :=
    testMeasurable.comp (Space.pi_measurable fun k =>
      MeasurableMap.comp (MeasurableMap.sum_elim (MeasurableMap.constant _ _ point)
        (MeasurableMap.identity _))
        (Space.coordinate_measurable (fun _ : Nat => Space.sum (Space.discrete Unit) target) k.val))
  have lowered : ∀ values : Nat → β, lowerTest (lowerTable WellOrder.nat id n values) =
      test fun k => values k.val := by
    intro values
    show test _ = test _
    congr 1
    funext k
    rw [lowerTable_below (show WellOrder.nat.lt (id k.val) n from k.isLt)]
    rfl
  have dense := predictive_dense (α := α) layered lawFinite lawProbability copies n measurable
    lowerTestMeasurable
  simp only [lowered] at dense
  rw [left, right, transfer entry entryMeasurable, transfer share shareMeasurable]
  refine dense.trans ?_
  apply lintegral_congr
  intro values
  show _ = ENNReal.mul (test fun k => values k.val) _
  congr 2
  apply partialSum_congr_below n
  intro j below
  rw [dite_eq_left below]
  rfl

end Model

end Probability.Measure.Exchangeable.CopyUrn
