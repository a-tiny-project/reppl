module
meta import Trust.Claim

public import Examples.Studies.PitmanYor.Seating
public import Probability.Measure.Exchangeable.PitmanYor.Site

@[expose] public section

/-! # Canonical partition deletion

Item reorderings act through first-use labels. Moving an item to the end
preserves the categorical partition law; marginalizing that final draw gives
the smaller partition law, even when the removed item was an early singleton.
-/

set_option autoImplicit false
namespace Examples.Studies.PitmanYor.Deletion

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor
open RePPL.Ch RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.LiteralSum RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision Probability.Discrete
open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind Classical
noncomputable section

/-- The canonical partition pushforward is invariant under item reordering. -/
@[trust_claim] theorem seatingTable_shuffle (s : ItemShuffle) {n r : Nat} (fits : r ≤ n) :
    (Seating.seatingTable n r).map (fun z => canon (s.forward z)) ≈ₘ Seating.seatingTable n r := by
  apply FiniteMeasure.Equivalent.of_mass
  intro w
  rw [FiniteMeasure.mass_map]
  by_cases supported : Valid w ∧ w.length = r
  · let u := canon (s.backward w)
    have uValid : Valid u := (canon_valid _).1
    have uLength : u.length = r :=
      (canon_length _).trans ((s.backward_perm w).length_eq.trans supported.2)
    have reverse : canon (s.forward u) = w := by
      rw [canon_through s.forward s.forward_perm s.forward_map, s.right_inverse,
        canon_eq_self supported.1]
    have fiber : ∀ z,
        Valid z →
          z.length = r →
          (if canon (s.forward z) = w then (1 : NNRat) else 0) = if z = u then 1 else 0 := by
      intro z valid _
      have equal : canon (s.forward z) = w ↔ z = u :=
        ⟨fun h => (shuffle_inverse s valid).symm.trans (congrArg (fun x => canon (s.backward x)) h),
          fun h => h ▸ reverse⟩
      simp [equal]
    rw [Seating.seatingTable_integral_congr fits fiber, ← FiniteMeasure.mass_eq_integral_indicator]
    apply NNRat.ext
    apply ofRat_injective
    rw [Seating.seatingTable_mass fits, Seating.seatingTable_mass fits,
      ite_eq_left ⟨uValid, uLength⟩, ite_eq_left supported, eppf_canon]
    exact eppf_permute 1 (1 / 2) (s.backward_perm w)
  · have absent : ∀ z,
        Valid z → z.length = r → (if canon (s.forward z) = w then (1 : NNRat) else 0) = 0 := by
      intro z _ length
      apply ite_eq_right
      intro equal
      apply supported
      exact ⟨equal ▸ (canon_valid _).1, equal ▸
        ((canon_length _).trans ((s.forward_perm z).length_eq.trans length))⟩
    rw [Seating.seatingTable_integral_congr fits absent, FiniteMeasure.integral_zero_function]
    apply NNRat.ext
    apply ofRat_injective
    rw [Seating.seatingTable_mass fits, ite_eq_right supported]
    exact ofRat_zero.trans Probability.Real.Grind.zero_eq

/-- Sum the append fibers of the final categorical draw. -/
@[trust_claim] theorem seatingTable_last {n r : Nat} (fits : r + 1 ≤ n) :
    (Seating.seatingTable n (r + 1)).map List.dropLast ≈ₘ Seating.seatingTable n r := by
  intro f
  rw [FiniteMeasure.integral_map, Seating.seatingTable, FiniteMeasure.integral_bind,
    Exact.Table.pruneFinite_equivalent _ _]
  apply Seating.seatingTable_integral_congr (by omega)
  intro z valid length
  have prefixFits : z.length ≤ n := by omega
  rw [Seating.seatingStepTable, FiniteMeasure.integral_bind, Exact.Table.pruneFinite_equivalent _ _]
  simp only [FiniteMeasure.integral_dirac]
  have drop : ∀ lane : Lane n, (z ++ [lane.1.val]).dropLast = z := by
    intro lane
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  simp only [drop]
  have constant : (fun _ : Lane n => f z) = fun _ => f z * 1 := by
    funext lane; exact (NNRat.mul_one _).symm
  rw [constant, FiniteMeasure.integral_mul_left, FiniteMeasure.integral_one,
    Seating.laneShares_valid valid prefixFits, Seating.laneTable_total valid prefixFits,
    NNRat.mul_one]

private theorem delete_as_last {n : Nat} (i : Fin (n + 1)) (z : List Nat)
    (length : z.length = n + 1) : canon ((moveLast i.val z).dropLast) = deleteCanon i z := by
  rw [moveLast_erase, List.getElem?_eq_getElem
      (by omega), Option.toList_some, List.dropLast_append_of_ne_nil
      (by simp), List.dropLast_singleton, List.append_nil]
  rfl

/-- Arbitrary-item canonical deletion, as an exact finite pushforward law.
The `n = 0` case is included. -/
@[trust_claim] theorem seatingTable_delete (n : Nat) (i : Fin (n + 1)) :
    (Seating.seatingTable (n + 1) (n + 1)).map (deleteCanon i) ≈ₘ Seating.seatingTable n n := by
  have exchange := seatingTable_shuffle (lastShuffle i.val) (n := n + 1) (r := n + 1) (by omega)
  have dropped := exchange.map List.dropLast
  have canonDrop : ∀ z, canon ((canon z).dropLast) = canon z.dropLast := by
    intro z
    change canon ((z.map (firstUse z).idxOf).dropLast) = _
    rw [← List.map_dropLast]
    apply canon_map_on
    intro a ha b hb same
    have left := (mem_firstUse z a).mpr (List.dropLast_subset z ha)
    have right := (mem_firstUse z b).mpr (List.dropLast_subset z hb)
    have ea := List.getElem_idxOf (List.idxOf_lt_length_of_mem left)
    have eb := List.getElem_idxOf (List.idxOf_lt_length_of_mem right)
    have equal : (firstUse z)[(firstUse z).idxOf a]'(List.idxOf_lt_length_of_mem left) =
        (firstUse z)[(firstUse z).idxOf b]'(List.idxOf_lt_length_of_mem right) := by congr 1
    exact ea.symm.trans (equal.trans eb)
  have law :=
    (dropped.map canon).trans ((seatingTable_last (n := n + 1) (r := n) (by omega)).map canon)
  refine FiniteMeasure.Equivalent.trans ?_
    (law.trans ((Seating.seatingTable_canon (n := n + 1) (r := n)
        (by omega)).trans
      (Seating.seatingTable_capacity (n := n + 1) (m := n) (r := n) (by omega) (by omega))))
  intro f
  simp only [FiniteMeasure.integral_map]
  apply Seating.seatingTable_integral_congr (by omega)
  intro z _ length
  change f (deleteCanon i z) = f (canon ((canon (moveLast i.val z)).dropLast))
  rw [canonDrop, delete_as_last i z length]

/-- The prior law on canonical partitions of `n` items. -/
def partitionLaw (n : Nat) :
    Probability.Measure.Measure
      (Probability.Measure.Space.list (Probability.Measure.Space.discrete Nat)) :=
  (Seating.seatingTable n n).toMeasure _

/-- The partition family, encoded as the code's lists, is the interpreted
categorical runtime source. -/
theorem partitionLaw_source (n : Nat) :
    (Seating.categoricalSeating_reading n n).kernel () =
      (partitionLaw n).map (Surface.Derived.ListLaw.denoteEncode base .nat)
        (Probability.Measure.positions_map_measurable _ _) := by
  rw [Seating.categoricalSeating_law, Seating.seatingTable_measure, partitionLaw,
    ← FiniteMeasure.toMeasure_map]

/-- Item reorderings preserve the measurable canonical partition law. -/
@[trust_claim] theorem partitionLaw_shuffle (n : Nat) (s : ItemShuffle) :
    (partitionLaw n).map (fun z => canon (s.forward z))
        (Probability.Measure.positions_map_measurable _ _) = partitionLaw n := by
  rw [partitionLaw, ← FiniteMeasure.toMeasure_map]
  exact FiniteMeasure.toMeasure_eq_of_equivalent _ (seatingTable_shuffle s (by omega))

/-- Measurable pushforward under canonical deletion recovers the smaller law. -/
@[trust_claim] theorem partitionLaw_delete (n : Nat) (i : Fin (n + 1)) :
    (partitionLaw (n + 1)).map (deleteCanon i) (Probability.Measure.positions_map_measurable _ _) =
      partitionLaw n := by
  rw [partitionLaw, ← FiniteMeasure.toMeasure_map]
  exact FiniteMeasure.toMeasure_eq_of_equivalent _ (seatingTable_delete n i)

end
end Examples.Studies.PitmanYor.Deletion
