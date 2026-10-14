import RePPL.Examples.PitmanYor.Deletion

/-! # One item's site in a canonical partition

Item `i` of a canonical partition sits in a block of the others or alone. Its
retained-state view is the others' canonical partition with the item's slot:
the index of its block in the others' first-use order, or the others' table
count when it sits alone (`siteView`). Re-seating the item at a slot of a
canonical partition of the others and restoring first-use labels
(`insertCanon`) inverts the view (`siteView_insert`, `insert_siteView`), so the
canonical partitions of `n + 1` items are exactly the pairs of a partition of
`n` items and a slot at most its table count.

The partition probability splits along the view: the others' partition
probability times the item's Pitman–Yor predictive weight at its slot
(`eppf_site`). This is exchangeability: moving the item last is a reordering,
and the last item's factor is its seat factor.
-/

set_option autoImplicit false
namespace RePPL.Examples.PitmanYor
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind
noncomputable section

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
      exact div_nonnegative numerator denominator
    · split
      · generalize (tables w : selection.Carrier) = t at open_ ⊢
        have opened : 0 ≤ t - 1 := by grind
        have product : 0 ≤ (t - 1) * d := mul_nonnegative opened nonnegative
        have numerator : 0 ≤ θ + t * d := by grind
        have denominator : 0 ≤ θ + m := by grind
        exact div_nonnegative numerator denominator
      · grind

/-- In the infinite-block regime every valid seating has nonnegative partition
probability. -/
theorem eppf_nonnegative {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) {w : List Nat} (valid : Valid w) :
    0 ≤ eppf θ d w := by
  induction valid with
  | nil =>
      unfold eppf
      rw [ite_eq_left rfl]
      grind
  | @snoc seating label previous bound induction =>
      rw [eppf_snoc (Or.inl regime) previous label bound]
      exact mul_nonnegative induction (seatFactor_nonnegative regime previous label)

end
end RePPL.Examples.PitmanYor
