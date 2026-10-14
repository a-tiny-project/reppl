import RePPL.Examples.PitmanYor.Seating

/-! # Canonical partition deletion

Item reorderings act through first-use labels. Moving an item to the end
preserves the categorical partition law; marginalizing that final draw gives
the smaller partition law, even when the removed item was an early singleton.
-/

set_option autoImplicit false
namespace RePPL.Examples.PitmanYor
open RePPL.Ch RePPL.Ch.Semantics Problib.Probability
open Problib.Real Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind Classical
noncomputable section

private theorem firstUse_mem (z : List Nat) (a : Nat) : a ∈ firstUse z ↔ a ∈ z := by
  induction z with
  | nil => simp [firstUse]
  | cons b z ih => simp [firstUse, List.mem_filter, ih]; grind

theorem canon_map_on (z : List Nat) (f : Nat → Nat)
    (injective : ∀ a ∈ z, ∀ b ∈ z, f a = f b → a = b) : canon (z.map f) = canon z := by
  have first : ∀ w : List Nat, (∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) →
      firstUse (w.map f) = (firstUse w).map f := by
    intro w inj
    induction w with
    | nil => rfl
    | cons a w ih =>
        have tail := ih (fun b hb c hc => inj b (by simp [hb]) c (by simp [hc]))
        simp only [List.map_cons, firstUse, tail, List.filter_map]
        congr 2
        apply List.filter_congr
        intro b member
        have equal : f b = f a ↔ b = a :=
          ⟨inj b (by simp [(firstUse_mem w b).mp member]) a (by simp), congrArg f⟩
        simp [equal]
  have index : ∀ keys : List Nat, (∀ k ∈ keys, k ∈ z) → ∀ a ∈ z,
      (keys.map f).idxOf (f a) = keys.idxOf a := by
    intro keys inside a member
    induction keys with
    | nil => rfl
    | cons b keys ih =>
        have equal : f b = f a ↔ b = a :=
          ⟨injective b (inside b (by simp)) a member, congrArg f⟩
        simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, equal,
          ih (fun k hk => inside k (by simp [hk]))]
  simp only [canon, first z injective, List.map_map]
  apply List.map_congr_left
  intro a member
  exact index (firstUse z) (fun k hk => (firstUse_mem z k).mp hk) a member

theorem canon_through (F : List Nat → List Nat)
    (perm : ∀ z, (F z).Perm z) (maps : ∀ z f, F (z.map f) = (F z).map f) (z : List Nat) :
    canon (F (canon z)) = canon (F z) := by
  change canon (F (z.map (firstUse z).idxOf)) = canon (F z)
  rw [maps]
  apply canon_map_on
  intro a left b right same
  have ha := (firstUse_mem z a).mpr ((perm z).mem_iff.mp left)
  have hb := (firstUse_mem z b).mpr ((perm z).mem_iff.mp right)
  have ea := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have eb := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have equal : (firstUse z)[(firstUse z).idxOf a]'(List.idxOf_lt_length_of_mem ha) =
      (firstUse z)[(firstUse z).idxOf b]'(List.idxOf_lt_length_of_mem hb) := by congr 1
  exact ea.symm.trans (equal.trans eb)

/-- A reversible reordering of item positions, compatible with changing labels. -/
structure ItemShuffle where
  forward : List Nat → List Nat
  backward : List Nat → List Nat
  forward_perm : ∀ z, (forward z).Perm z
  backward_perm : ∀ z, (backward z).Perm z
  forward_map : ∀ z f, forward (z.map f) = (forward z).map f
  backward_map : ∀ z f, backward (z.map f) = (backward z).map f
  left_inverse : ∀ z, backward (forward z) = z
  right_inverse : ∀ z, forward (backward z) = z

theorem shuffle_inverse (s : ItemShuffle) {z : List Nat} (valid : Valid z) :
    canon (s.backward (canon (s.forward z))) = z := by
  rw [canon_through s.backward s.backward_perm s.backward_map, s.left_inverse, canon_eq_self valid]

/-- The canonical partition pushforward is invariant under item reordering. -/
@[trust_claim] theorem seatingTable_shuffle (s : ItemShuffle) {n r : Nat} (fits : r ≤ n) :
    (seatingTable n r).map (fun z => canon (s.forward z)) ≈ₘ seatingTable n r := by
  apply FiniteMeasure.Equivalent.of_mass
  intro w
  rw [FiniteMeasure.mass_map]
  by_cases supported : Valid w ∧ w.length = r
  · let u := canon (s.backward w)
    have uValid : Valid u := (canon_valid _).1
    have uLength : u.length = r := (canon_length _).trans ((s.backward_perm w).length_eq.trans supported.2)
    have reverse : canon (s.forward u) = w := by
      rw [canon_through s.forward s.forward_perm s.forward_map, s.right_inverse,
        canon_eq_self supported.1]
    have fiber : ∀ z, Valid z → z.length = r →
        (if canon (s.forward z) = w then (1 : NNRat) else 0) = if z = u then 1 else 0 := by
      intro z valid _
      have equal : canon (s.forward z) = w ↔ z = u :=
        ⟨fun h => (shuffle_inverse s valid).symm.trans (congrArg (fun x => canon (s.backward x)) h),
          fun h => h ▸ reverse⟩
      simp [equal]
    rw [seatingTable_integral_congr fits fiber, ← FiniteMeasure.mass_eq_integral_indicator]
    apply NNRat.ext
    apply ofRat_injective
    rw [seatingTable_mass fits, seatingTable_mass fits, ite_eq_left ⟨uValid, uLength⟩,
      ite_eq_left supported, eppf_canon]
    exact eppf_permute 1 (1 / 2) (s.backward_perm w)
  · have absent : ∀ z, Valid z → z.length = r →
        (if canon (s.forward z) = w then (1 : NNRat) else 0) = 0 := by
      intro z _ length
      apply ite_eq_right
      intro equal
      apply supported
      exact ⟨equal ▸ (canon_valid _).1, equal ▸
        ((canon_length _).trans ((s.forward_perm z).length_eq.trans length))⟩
    rw [seatingTable_integral_congr fits absent, FiniteMeasure.integral_zero_function]
    apply NNRat.ext
    apply ofRat_injective
    rw [seatingTable_mass fits, ite_eq_right supported]
    exact ofRat_zero

private def moveLast : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: z => z ++ [a]
  | i + 1, a :: z => a :: moveLast i z

private def moveBack : Nat → List Nat → List Nat
  | 0, z => z.getLast?.toList ++ z.dropLast
  | _ + 1, [] => []
  | i + 1, a :: z => a :: moveBack i z

private theorem moveLast_perm (i : Nat) (z : List Nat) : (moveLast i z).Perm z := by
  induction i generalizing z with
  | zero => cases z with
    | nil => exact .nil
    | cons a z => exact List.perm_append_comm
  | succ i ih => cases z with
    | nil => exact .nil
    | cons a z => exact (ih z).cons a

private theorem moveLast_map (i : Nat) (z : List Nat) (f : Nat → Nat) :
    moveLast i (z.map f) = (moveLast i z).map f := by
  induction i generalizing z with
  | zero => cases z <;> simp [moveLast]
  | succ i ih => cases z <;> simp [moveLast, ih]

private theorem moveBack_left (i : Nat) (z : List Nat) : moveBack i (moveLast i z) = z := by
  induction i generalizing z with
  | zero => cases z <;> simp [moveLast, moveBack]
  | succ i ih => cases z <;> simp [moveLast, moveBack, ih]

private theorem moveBack_right (i : Nat) (z : List Nat) : moveLast i (moveBack i z) = z := by
  induction i generalizing z with
  | zero =>
      by_cases empty : z = []
      · subst z; rfl
      · rw [moveBack, List.getLast?_eq_some_getLast empty]
        simp only [Option.toList_some, List.singleton_append, moveLast]
        exact List.dropLast_concat_getLast empty
  | succ i ih => cases z <;> simp [moveLast, moveBack, ih]

/-- Move the item at a position to the last position. Out-of-range positions
leave the list unchanged; the deletion theorem uses a bounded index. -/
def lastShuffle (i : Nat) : ItemShuffle where
  forward := moveLast i
  backward := moveBack i
  forward_perm := moveLast_perm i
  backward_perm z := (moveBack_right i z ▸ moveLast_perm i (moveBack i z)).symm
  forward_map := moveLast_map i
  backward_map z f := by
    have injective : Function.Injective (moveLast i) := by
      intro a b same
      exact (moveBack_left i a).symm.trans ((congrArg (moveBack i) same).trans (moveBack_left i b))
    apply injective
    rw [moveBack_right, moveLast_map, moveBack_right]
  left_inverse := moveBack_left i
  right_inverse := moveBack_right i

theorem moveLast_erase (i : Nat) (z : List Nat) :
    moveLast i z = z.eraseIdx i ++ z[i]?.toList := by
  induction i generalizing z with
  | zero => cases z <;> simp [moveLast]
  | succ i ih => cases z <;> simp [moveLast, ih]

/-- Delete an item, then restore first-use labels. -/
def deleteCanon {n : Nat} (i : Fin (n + 1)) (z : List Nat) : List Nat :=
  canon (z.eraseIdx i.val)

/-- Sum the append fibers of the final categorical draw. -/
@[trust_claim] theorem seatingTable_last {n r : Nat} (fits : r + 1 ≤ n) :
    (seatingTable n (r + 1)).map List.dropLast ≈ₘ seatingTable n r := by
  intro f
  rw [FiniteMeasure.integral_map, seatingTable, FiniteMeasure.integral_bind]
  apply seatingTable_integral_congr (by omega)
  intro z valid length
  have prefixFits : z.length ≤ n := by omega
  rw [seatingStepTable, FiniteMeasure.integral_bind]
  simp only [FiniteMeasure.integral_dirac]
  have drop : ∀ lane : Lane n, (z ++ [lane.1.val]).dropLast = z := by
    intro lane
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  simp only [drop]
  have constant : (fun _ : Lane n => f z) = fun _ => f z * 1 := by
    funext lane; exact (NNRat.mul_one _).symm
  rw [constant, FiniteMeasure.integral_mul_left, FiniteMeasure.integral_one,
    laneShares_valid valid prefixFits, laneTable_total valid prefixFits, NNRat.mul_one]

private theorem delete_as_last {n : Nat} (i : Fin (n + 1)) (z : List Nat)
    (length : z.length = n + 1) :
    canon ((moveLast i.val z).dropLast) = deleteCanon i z := by
  rw [moveLast_erase, List.getElem?_eq_getElem (by omega), Option.toList_some,
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  rfl

/-- Arbitrary-item canonical deletion, as an exact finite pushforward law.
The `n = 0` case is included. -/
@[trust_claim] theorem seatingTable_delete (n : Nat) (i : Fin (n + 1)) :
    (seatingTable (n + 1) (n + 1)).map (deleteCanon i) ≈ₘ seatingTable n n := by
  have exchange := seatingTable_shuffle (lastShuffle i.val) (n := n + 1) (r := n + 1) (by omega)
  have dropped := exchange.map List.dropLast
  have canonDrop : ∀ z, canon ((canon z).dropLast) = canon z.dropLast := by
    intro z
    change canon ((z.map (firstUse z).idxOf).dropLast) = _
    rw [← List.map_dropLast]
    apply canon_map_on
    intro a ha b hb same
    have left := (firstUse_mem z a).mpr (List.dropLast_subset z ha)
    have right := (firstUse_mem z b).mpr (List.dropLast_subset z hb)
    have ea := List.getElem_idxOf (List.idxOf_lt_length_of_mem left)
    have eb := List.getElem_idxOf (List.idxOf_lt_length_of_mem right)
    have equal : (firstUse z)[(firstUse z).idxOf a]'(List.idxOf_lt_length_of_mem left) =
        (firstUse z)[(firstUse z).idxOf b]'(List.idxOf_lt_length_of_mem right) := by congr 1
    exact ea.symm.trans (equal.trans eb)
  have law := (dropped.map canon).trans
    ((seatingTable_last (n := n + 1) (r := n) (by omega)).map canon)
  refine FiniteMeasure.Equivalent.trans ?_ (law.trans
    ((seatingTable_canon (n := n + 1) (r := n) (by omega)).trans
      (seatingTable_capacity (n := n + 1) (m := n) (r := n) (by omega) (by omega))))
  intro f
  simp only [FiniteMeasure.integral_map]
  apply seatingTable_integral_congr (by omega)
  intro z _ length
  change f (deleteCanon i z) = f (canon ((canon (moveLast i.val z)).dropLast))
  rw [canonDrop, delete_as_last i z length]

/-- The prior law on canonical partitions of `n` items. -/
def partitionLaw (n : Nat) : Problib.Measure.Measure (FirstOrder.list .nat).space :=
  (seatingTable n n).toMeasure (FirstOrder.list .nat).space

/-- The partition family is the interpreted categorical runtime source. -/
theorem partitionLaw_source (n : Nat) :
    (categoricalSeating_reading n n).meaning.kernel () = partitionLaw n := by
  rw [categoricalSeating_law, seatingTable_measure]
  rfl

/-- Item reorderings preserve the measurable canonical partition law. -/
@[trust_claim] theorem partitionLaw_shuffle (n : Nat) (s : ItemShuffle) :
    (partitionLaw n).map (fun z => canon (s.forward z))
      (Problib.Measure.positions_map_measurable _ _) = partitionLaw n := by
  rw [partitionLaw, ← FiniteMeasure.toMeasure_map]
  exact FiniteMeasure.toMeasure_eq_of_equivalent _ (seatingTable_shuffle s (by omega))

/-- The canonical partition family consists of probability measures. -/
theorem partitionLaw_probability (n : Nat) : Problib.Measure.Measure.IsProbability (partitionLaw n) :=
  FiniteMeasure.toMeasure_isProbability _ _ (seatingTable_total n n)

/-- Measurable pushforward under canonical deletion recovers the smaller law. -/
@[trust_claim] theorem partitionLaw_delete (n : Nat) (i : Fin (n + 1)) :
    (partitionLaw (n + 1)).map (deleteCanon i)
      (Problib.Measure.positions_map_measurable _ _) = partitionLaw n := by
  rw [partitionLaw, ← FiniteMeasure.toMeasure_map]
  exact FiniteMeasure.toMeasure_eq_of_equivalent _ (seatingTable_delete n i)

end
end RePPL.Examples.PitmanYor
