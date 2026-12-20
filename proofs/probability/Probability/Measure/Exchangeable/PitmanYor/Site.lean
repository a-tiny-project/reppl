module
meta import Trust.Claim

public import Probability.Measure.Exchangeable.PitmanYor.Predictive

@[expose] public section

/-! A partition's view with one item removed. Re-seating the item at a slot
inverts this view. The EPPF factors into the others' partition probability
and the item's predictive seat factor for every admissible strength and
discount. Item reorderings and canonical deletion act only on label lists. -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.PitmanYor

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind
noncomputable section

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
          ⟨inj b (by simp [(mem_firstUse w b).mp member]) a (by simp), congrArg f⟩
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
  exact index (firstUse z) (fun k hk => (mem_firstUse z k).mp hk) a member

theorem canon_through (F : List Nat → List Nat)
    (perm : ∀ z, (F z).Perm z) (maps : ∀ z f, F (z.map f) = (F z).map f) (z : List Nat) :
    canon (F (canon z)) = canon (F z) := by
  change canon (F (z.map (firstUse z).idxOf)) = canon (F z)
  rw [maps]
  apply canon_map_on
  intro a left b right same
  have ha := (mem_firstUse z a).mpr ((perm z).mem_iff.mp left)
  have hb := (mem_firstUse z b).mpr ((perm z).mem_iff.mp right)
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

def moveLast : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: z => z ++ [a]
  | i + 1, a :: z => a :: moveLast i z

def moveBack : Nat → List Nat → List Nat
  | 0, z => z.getLast?.toList ++ z.dropLast
  | _ + 1, [] => []
  | i + 1, a :: z => a :: moveBack i z

theorem moveLast_perm (i : Nat) (z : List Nat) : (moveLast i z).Perm z := by
  induction i generalizing z with
  | zero => cases z with
    | nil => exact .nil
    | cons a z => exact List.perm_append_comm
  | succ i ih => cases z with
    | nil => exact .nil
    | cons a z => exact (ih z).cons a

theorem moveLast_map (i : Nat) (z : List Nat) (f : Nat → Nat) :
    moveLast i (z.map f) = (moveLast i z).map f := by
  induction i generalizing z with
  | zero => cases z <;> simp [moveLast]
  | succ i ih => cases z <;> simp [moveLast, ih]

theorem moveBack_left (i : Nat) (z : List Nat) : moveBack i (moveLast i z) = z := by
  induction i generalizing z with
  | zero => cases z <;> simp [moveLast, moveBack]
  | succ i ih => cases z <;> simp [moveLast, moveBack, ih]

theorem moveBack_right (i : Nat) (z : List Nat) : moveLast i (moveBack i z) = z := by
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

/-- The item's slot among the others: its block's index in their first-use
order, or their table count when it sits alone. -/
def slot (i : Nat) (z : List Nat) : Nat := (firstUse (z.eraseIdx i)).idxOf (z.getD i 0)

/-- Re-seat item `i` at slot `a` of the others' partition `w`, in first-use
labels. -/
def insertCanon (i : Nat) (w : List Nat) (a : Nat) : List Nat :=
  canon ((lastShuffle i).backward (w ++ [a]))

/-- The retained-state view at item `i`: the others' canonical partition and
the item's slot. -/
def siteView {n : Nat} (i : Fin (n + 1)) (z : List Nat) : List Nat × Nat :=
  (deleteCanon i z, slot i z)

/-- A valid seating's last label is at most the table count before it. -/
theorem valid_snoc_iff {w : List Nat} {a : Nat} : Valid (w ++ [a]) ↔ Valid w ∧ a ≤ tables w := by
  refine ⟨fun valid => ?_, fun ⟨valid, bound⟩ => .snoc valid bound⟩
  generalize joined : w ++ [a] = z at valid
  cases valid with
  | nil => simp at joined
  | @snoc seating label previous bound =>
      obtain ⟨same, last⟩ := List.append_inj' joined rfl
      cases List.singleton_inj.mp last
      exact same ▸ ⟨previous, bound⟩

/-- Moving the item last and restoring first-use labels gives the others'
canonical partition followed by the item's slot. -/
theorem canon_moveLast {n : Nat} (i : Fin (n + 1)) {z : List Nat} (length : z.length = n + 1) :
    canon ((lastShuffle i.val).forward z) = deleteCanon i z ++ [slot i z] := by
  have inside : i.val < z.length := by omega
  rw [show (lastShuffle i.val).forward z = z.eraseIdx i.val ++ z[i.val]?.toList from
    moveLast_erase i.val z, List.getElem?_eq_getElem inside, Option.toList_some, canon_snoc]
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
  rfl

/-- Re-seating has `n + 1` items. -/
theorem insertCanon_length {n : Nat} (i : Nat) {w : List Nat} (length : w.length = n) (a : Nat) :
    (insertCanon i w a).length = n + 1 := by
  rw [insertCanon, canon_length, ((lastShuffle i).backward_perm _).length_eq, List.length_append,
    length, List.length_singleton]

/-- Re-seating gives a canonical partition. -/
theorem insertCanon_valid (i : Nat) (w : List Nat) (a : Nat) : Valid (insertCanon i w a) :=
  (canon_valid _).1

/-- The view reads back the partition and slot a re-seating was made from. -/
@[trust_claim] theorem siteView_insert {n : Nat} (i : Fin (n + 1)) {w : List Nat} (valid : Valid w)
    (length : w.length = n) {a : Nat} (bound : a ≤ tables w) :
    siteView i (insertCanon i w a) = (w, a) := by
  have round : canon ((lastShuffle i.val).forward (insertCanon i.val w a)) = w ++ [a] := by
    rw [insertCanon, canon_through (lastShuffle i.val).forward (lastShuffle i.val).forward_perm
      (lastShuffle i.val).forward_map, (lastShuffle i.val).right_inverse,
      canon_eq_self (Valid.snoc valid bound)]
  rw [canon_moveLast i (insertCanon_length i.val length a)] at round
  obtain ⟨same, last⟩ := List.append_inj' round rfl
  exact Prod.ext same (List.singleton_inj.mp last)

/-- Re-seating the item at its own slot among the others gives the partition
back. -/
@[trust_claim] theorem insert_siteView {n : Nat} (i : Fin (n + 1)) {z : List Nat} (valid : Valid z)
    (length : z.length = n + 1) :
    insertCanon i (deleteCanon i z) (slot i z) = z := by
  rw [insertCanon, ← canon_moveLast i length]
  exact shuffle_inverse (lastShuffle i.val) valid

/-- The others' partition is canonical with `n` items, and the slot is at most
its table count. -/
theorem siteView_valid {n : Nat} (i : Fin (n + 1)) {z : List Nat} (length : z.length = n + 1) :
    Valid (deleteCanon i z) ∧ (deleteCanon i z).length = n ∧ slot i z ≤ tables (deleteCanon i z) := by
  have joined := (canon_valid ((lastShuffle i.val).forward z)).1
  rw [canon_moveLast i length] at joined
  obtain ⟨valid, bound⟩ := valid_snoc_iff.mp joined
  refine ⟨valid, ?_, bound⟩
  rw [deleteCanon, canon_length, List.length_eraseIdx_of_lt (by omega), length]
  rfl

/-- The partition probability at a re-seating is the others' partition
probability times the item's predictive weight at its slot. -/
@[trust_claim] theorem eppf_site {θ d : selection.Carrier} (params : AdmissiblePY θ d) {n : Nat}
    (i : Fin (n + 1)) {w : List Nat} (valid : Valid w) {a : Nat} (bound : a ≤ tables w) :
    eppf θ d (insertCanon i.val w a) = eppf θ d w * seatFactor θ d w a := by
  rw [insertCanon, eppf_canon, eppf_permute θ d ((lastShuffle i.val).backward_perm _)]
  exact eppf_snoc params valid a bound

/-- In the infinite-block regime every seat factor of a valid seating is
nonnegative. -/
theorem seatFactor_nonnegative {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) {w : List Nat} (valid : Valid w)
    (a : Nat) : 0 ≤ seatFactor θ d w a := by
  obtain ⟨nonnegative, below, strength⟩ := regime
  unfold seatFactor
  split
  · split <;> grind
  · rename_i nonempty
    obtain ⟨label, member⟩ := List.exists_mem_of_ne_nil w nonempty
    have cast : ∀ k : Nat, 1 ≤ k → (1 : selection.Carrier) ≤ (k : selection.Carrier) := fun k one =>
      (ofRat_le_iff 1 k).mpr (by exact_mod_cast one)
    have items := cast _ (List.length_pos_of_mem member)
    have open_ := cast _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (valid.label_lt label member))
    generalize (w.length : selection.Carrier) = m at items ⊢
    split
    · rename_i seated
      have count := cast _ (valid.count_pos a seated)
      generalize (w.count a : selection.Carrier) = k at count ⊢
      have numerator : 0 ≤ k - d := by grind
      have denominator : 0 ≤ θ + m := by grind
      rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
      exact div_nonnegative numerator denominator
    · split
      · generalize (tables w : selection.Carrier) = t at open_ ⊢
        have opened : 0 ≤ t - 1 := by grind
        have product : 0 ≤ (t - 1) * d := by
          rw [← Probability.Real.Grind.zero_eq] at opened nonnegative ⊢
          exact mul_nonnegative opened nonnegative
        have numerator : 0 ≤ θ + t * d := by grind
        have denominator : 0 ≤ θ + m := by grind
        rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
        exact div_nonnegative numerator denominator
      · grind

/-- At admissible parameters every valid seating has nonnegative partition
probability. -/
theorem eppf_nonnegative {θ d : selection.Carrier} (params : AdmissiblePY θ d) {w : List Nat}
    (valid : Valid w) : 0 ≤ eppf θ d w :=
  seating_mass_eq_eppf params valid ▸ seatingMass_nonnegative params w

end
end Probability.Measure.Exchangeable.PitmanYor
