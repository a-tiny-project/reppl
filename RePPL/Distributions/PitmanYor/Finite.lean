module

public import Probability.Measure.Exchangeable.Gibbs
public import RePPL.Distributions.PitmanYor.Realize
meta import Trust.Claim

@[expose] public section

/-! # The Pitman–Yor draw kernel is finite

At a valid seating the Pitman–Yor draw kernel is the runtime categorical law at
the seat factors (`law_seatFactors`), so it is the sum of its point masses at
the occupied tables and the next one (`pyFinite`). The slots are read at the
smaller of the table count and the seating's length, so a history of `n` labels
has at most `n + 1` slots whether or not it is a valid seating
(`pySlots_length`). This is the storage bound a site loop sizes from.

The partition view's site transport supplies the two facts the urn-level site
move takes as premises. Every listed slot of a valid seating is a transport
slot (`pySlot_of_mem`), and deleting the item a re-seating placed gives the
seating back (`pySiteDelete`).

A re-seating keeps the items' observations attached to their labels. Read as
label and observation pairs, the seated items relabeled injectively, with the
re-seated item appended, are a reordering of the re-seated history's pairs
(`pyRelabels`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.PitmanYor.Finite

open RePPL.Distributions.PitmanYor.Realize

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open Probability.Measure Probability.Measure.Exchangeable Probability.Analysis
open Probability.Real Probability.Real.Construction.Dedekind
open RePPL.Distributions.Categorical.Runtime.Code

noncomputable section

/-- At a valid seating the draw kernel is the sum of its point masses at the
occupied tables and the next one. -/
theorem py_decomp {θ d : selection.Carrier} (regime : InfinitePY θ d) {z : List Nat}
    (valid : Valid z) :
    pyKernel θ d z =
      Measure.listSum ((List.range (min (tables z) z.length + 1)).map fun a =>
        Measure.smul (pyKernel θ d z (· = a)) (Measure.dirac (Space.discrete Nat) a)) := by
  have length : (seatFactors θ d z).length = tables z + 1 := by
    rw [seatFactors, List.length_map, List.length_range]
  have nonempty : seatFactors θ d z ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [Nat.min_eq_left valid.tables_le_length, ← law_seatFactors regime valid]
  unfold law
  rw [ite_eq_right nonempty, length]
  show Measure.listSum _ = _
  refine congrArg Measure.listSum (List.map_congr_left fun a member => ?_)
  rw [categorical_apply_member List.nodup_range _ member]

/-- Pitman–Yor's draw kernel is finite: the slots are the occupied tables and
the next one. -/
@[trust_claim] def pyFinite {θ d : selection.Carrier} (regime : InfinitePY θ d) :
    (pyUrn θ d).Finite (pySampled regime) where
  slots z := List.range (min (tables z) z.length + 1)
  nodup _ := List.nodup_range
  singleton _ := Space.discrete_measurable _
  decomp valid := py_decomp regime valid

/-- A history of `n` labels has at most `n + 1` slots. -/
@[trust_claim] theorem pySlots_length {θ d : selection.Carrier} (regime : InfinitePY θ d) (n : Nat)
    (c : Fin n → Nat) : ((pyFinite regime).slots ((pySite regime).stat n c)).length ≤ n + 1 := by
  show (List.range (min (tables ((pyUrn θ d).stat (pyUrn θ d).init (toList c)))
        ((pyUrn θ d).stat (pyUrn θ d).init (toList c)).length + 1)).length ≤ n + 1
  rw [py_stat_init, List.length_range, toList_length]
  have := Nat.min_le_right (tables (toList c)) n
  omega

/-- Every listed slot of a valid seating is a slot of the site transport. -/
@[trust_claim] theorem pySlot_of_mem {θ d : selection.Carrier} (regime : InfinitePY θ d) (n : Nat)
    (c : Fin n → Nat) (a : Nat) (valid : (pySampled regime).Valid ((pySite regime).stat n c))
    (member : a ∈ (pyFinite regime).slots ((pySite regime).stat n c)) :
    (pySite regime).Slot n c a := by
  change Valid ((pyUrn θ d).stat (pyUrn θ d).init (toList c)) at valid
  change a ∈ List.range (min (tables ((pyUrn θ d).stat (pyUrn θ d).init (toList c)))
    ((pyUrn θ d).stat (pyUrn θ d).init (toList c)).length + 1) at member
  rw [py_stat_init] at valid member
  have below := List.mem_range.mp member
  have := Nat.min_le_left (tables (toList c)) (toList c).length
  exact ⟨valid, by omega⟩

/-- Deleting the item a re-seating placed at slot `i` gives the seating back. -/
@[trust_claim] theorem pySiteDelete {θ d : selection.Carrier} (regime : InfinitePY θ d) (n : Nat)
    (i : Fin (n + 1)) (c : Fin n → Nat) (a : Nat) (slot : (pySite regime).Slot n c a) :
    patternView.deleteView n i ((pySite regime).insert n i c a) = c := by
  apply toList_injective
  change toList (pattern (eraseAt i (ofSeating (n + 1) (insertCanon i.val (toList c) a)))) =
    toList c
  rw [toList_pattern, toList_eraseAt,
    toList_ofSeating (insertCanon_length i.val (toList_length c) a)]
  exact congrArg Prod.fst (siteView_insert i slot.1 (toList_length c) slot.2)

/-- Listing pairs of two histories zips their lists. -/
private theorem toList_pair {n : Nat} {α : Type} (c : Fin n → Nat) (y : Fin n → α) :
    (toList fun j => (c j, y j)) = (toList c).zip (toList y) := by
  unfold toList
  apply List.ext_getElem (by simp)
  intro k _ _
  simp

/-- Moving position `i` of both lists last moves it last in their zip. -/
private theorem zip_moveLast {β : Type} (i : Nat) :
    ∀ (l : List Nat) (vs : List β),
      l.length = vs.length →
        ((l.eraseIdx i ++ l[i]?.toList).zip (vs.eraseIdx i ++ vs[i]?.toList)).Perm (l.zip vs)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, v :: vs, length => by
      cases i with
      | zero =>
          rw [List.eraseIdx_cons_zero, List.eraseIdx_cons_zero, List.getElem?_cons_zero,
            List.getElem?_cons_zero, Option.toList_some, Option.toList_some,
            List.zip_append (by simpa using length), List.zip_cons_cons]
          exact List.perm_append_singleton _ _
      | succ i =>
          rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.cons_append, List.cons_append, List.zip_cons_cons,
            List.zip_cons_cons]
          exact (zip_moveLast i l vs (by simpa using length)).cons _

/-- A re-seating relabels the appended seating injectively and moves its last
item to slot `i`: the relabeling is the first-use index of the re-seated
labels, extended past them off the seating. -/
@[trust_claim] theorem pyRelabels {θ d : selection.Carrier} (regime : InfinitePY θ d) (n : Nat)
    (i : Fin (n + 1)) (c : Fin n → Nat) (a : Nat) {α : Type} (y : Fin (n + 1) → α) :
    ∃ π : Nat → Nat,
      Function.Injective π ∧
        (((toList fun j => (c j, eraseAt i y j)) ++ [(a, y i)]).map fun p => (π p.1, p.2)).Perm
          (toList fun j => ((pySite regime).insert n i c a j, y j)) := by
  let first := firstUse ((lastShuffle i.val).backward (toList c ++ [a]))
  let π : Nat → Nat := fun k => if k ∈ first then first.idxOf k else first.length + k
  have relabel : (toList c ++ [a]).map π =
      (lastShuffle i.val).forward (insertCanon i.val (toList c) a) := by
    rw [insertCanon, canon, (lastShuffle i.val).forward_map, (lastShuffle i.val).right_inverse]
    refine List.map_congr_left fun k member => ?_
    have listed : k ∈ first :=
      (mem_firstUse _ k).mpr (((lastShuffle i.val).backward_perm _).mem_iff.mpr member)
    simp only [π, listed, ite_true]
    rfl
  refine ⟨π, fun k k' same => ?_, ?_⟩
  · by_cases left : k ∈ first <;>
      by_cases right : k' ∈ first <;>
      simp only [π, left, right, ite_true, ite_false] at same
    · have equal : first[first.idxOf k]'(List.idxOf_lt_length_of_mem left) =
          first[first.idxOf k']'(List.idxOf_lt_length_of_mem right) := by congr 1
      exact (List.getElem_idxOf _).symm.trans (equal.trans (List.getElem_idxOf _))
    · have := List.idxOf_lt_length_of_mem left
      omega
    · have := List.idxOf_lt_length_of_mem right
      omega
    · omega
  · have length := insertCanon_length i.val (toList_length c) a
    show List.Perm _ (toList fun j => (ofSeating (n + 1) (insertCanon i.val (toList c) a) j, y j))
    rw [toList_pair, toList_pair, toList_ofSeating length]
    refine List.Perm.trans (List.Perm.of_eq ?_)
      (zip_moveLast i.val _ (toList y) (by rw [length]; simp [toList]))
    have forward : (lastShuffle i.val).forward (insertCanon i.val (toList c) a) =
        (insertCanon i.val (toList c) a).eraseIdx i.val ++
          (insertCanon i.val (toList c) a)[i.val]?.toList := moveLast_erase i.val _
    have last : (toList y)[i.val]? = some (y i) := by
      unfold toList
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    rw [← forward, ← relabel, last, Option.toList_some, ← toList_eraseAt, List.map_append,
      List.map_append, List.zip_append (by simp [toList])]
    simp [List.zip_map_left, Prod.map]

end

end RePPL.Distributions.PitmanYor.Finite
