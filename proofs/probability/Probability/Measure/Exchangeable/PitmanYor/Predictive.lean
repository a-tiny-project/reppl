module
import Probability.Real.Grind

public import Probability.Measure.Exchangeable.PitmanYor
public import Probability.Real.Extended.Conversion
public import Probability.Real.Series.Tail
meta import Trust.Claim

@[expose] public section

/-! The Pitman–Yor predictive at every admissible strength and discount. A
seating is reachable when it is valid and the creation mass at its next table
is nonnegative; in the finite-block regime that holds exactly while at most
`m` tables are open. At a reachable seating every seat factor is nonnegative
and the factors sum to one, and seating at a label of nonzero factor stays
reachable. The sequential mass of every label list is nonnegative and is
nonzero only at reachable seatings. -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.PitmanYor

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind
noncomputable section

/-- A valid seating whose next table has nonnegative creation mass. -/
def Reachable (θ d : selection.Carrier) (z : List Nat) : Prop :=
  Valid z ∧ (z = [] ∨ 0 ≤ θ + (tables z : selection.Carrier) * d)

private theorem cast_le {j k : Nat} (le : j ≤ k) :
    (j : selection.Carrier) ≤ (k : selection.Carrier) :=
  (ofRat_le_iff j k).mpr (by exact_mod_cast le)

private theorem product_nonnegative {x y : selection.Carrier} (left : 0 ≤ x) (right : 0 ≤ y) :
    0 ≤ x * y := by
  rw [← Probability.Real.Grind.zero_eq] at left right ⊢
  exact mul_nonnegative left right

private theorem quotient_nonnegative {x y : selection.Carrier} (left : 0 ≤ x) (right : 0 ≤ y) :
    0 ≤ x / y := by
  rw [← Probability.Real.Grind.zero_eq] at left right ⊢
  exact div_nonnegative left right

private theorem discount_below {θ d : selection.Carrier} (params : AdmissiblePY θ d) : d < 1 := by
  rcases params with ⟨_, below, _⟩ | ⟨negative, _, _, _⟩ <;> grind

private theorem creation_first {θ d : selection.Carrier} (params : AdmissiblePY θ d) :
    0 ≤ θ + ((1 : Nat) : selection.Carrier) * d := by
  rcases params with ⟨nonnegative, _, strength⟩ | ⟨negative, m, positive, strength⟩
  · grind
  · have spare : 0 ≤ (m : selection.Carrier) - ((1 : Nat) : selection.Carrier) := by
      have := cast_le (Nat.succ_le_of_lt positive)
      grind
    have mass := product_nonnegative spare (show (0 : selection.Carrier) ≤ -d by grind)
    grind

private theorem creation_next {θ d : selection.Carrier} (params : AdmissiblePY θ d) (K : Nat)
    (nonnegative : 0 ≤ θ + (K : selection.Carrier) * d)
    (nonzero : θ + (K : selection.Carrier) * d ≠ 0) :
    0 ≤ θ + ((K + 1 : Nat) : selection.Carrier) * d := by
  rcases params with ⟨discount, _, _⟩ | ⟨negative, m, _, strength⟩
  · grind
  · have opposite : (0 : selection.Carrier) ≤ -d := by grind
    by_cases room : K + 1 ≤ m
    · have spare : 0 ≤ (m : selection.Carrier) - ((K + 1 : Nat) : selection.Carrier) := by
        have := cast_le room
        grind
      have mass := product_nonnegative spare opposite
      grind
    · have over : 0 ≤ (K : selection.Carrier) - (m : selection.Carrier) := by
        have := cast_le (show m ≤ K by omega)
        grind
      have mass := product_nonnegative over opposite
      grind

theorem Reachable.nil (θ d : selection.Carrier) : Reachable θ d [] := ⟨.nil, .inl rfl⟩

/-- In the infinite-block regime every valid seating is reachable. -/
theorem reachable_of_infinite {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    {z : List Nat} (valid : Valid z) : Reachable θ d z := by
  refine ⟨valid, ?_⟩
  by_cases empty : z = []
  · exact .inl empty
  · obtain ⟨nonnegative, _, strength⟩ := regime
    obtain ⟨label, member⟩ := List.exists_mem_of_ne_nil z empty
    have opened := cast_le (Nat.succ_le_of_lt (valid.label_lt label member))
    have mass := product_nonnegative
      (show 0 ≤ (tables z : selection.Carrier) - ((0 + 1 : Nat) : selection.Carrier) by grind)
      nonnegative
    exact .inr (by grind)

/-- At a reachable seating every seat factor is nonnegative. -/
@[trust_claim] theorem Reachable.seatFactor_nonnegative {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) {z : List Nat} (reach : Reachable θ d z) (a : Nat) :
    0 ≤ seatFactor θ d z a := by
  have below := discount_below params
  unfold seatFactor
  split
  · split <;> grind
  · rename_i nonempty
    have denominator := denominator_pos params z.length (List.length_pos_iff.mpr nonempty)
    split
    · rename_i seated
      have count := cast_le (Nat.succ_le_of_lt (reach.1.count_pos a seated))
      exact quotient_nonnegative (by grind) (by grind)
    · split
      · exact quotient_nonnegative (reach.2.resolve_left nonempty) (by grind)
      · grind

/-- Seating at a label of nonzero factor keeps the seating reachable. -/
@[trust_claim] theorem Reachable.snoc {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (reach : Reachable θ d z) {a : Nat} (bound : a ≤ tables z)
    (nonzero : seatFactor θ d z a ≠ 0) : Reachable θ d (z ++ [a]) := by
  refine ⟨.snoc reach.1 bound, .inr ?_⟩
  rw [tables_snoc]
  by_cases empty : z = []
  · subst empty
    have zero : a = 0 := by simpa [tables] using bound
    subst zero
    exact creation_first params
  · have creation := reach.2.resolve_left empty
    by_cases seated : a < tables z
    · rw [Nat.max_eq_left (by omega)]
      exact creation
    · have opened : a = tables z := by omega
      subst opened
      rw [Nat.max_eq_right (by omega)]
      apply creation_next params _ creation
      intro zero
      apply nonzero
      unfold seatFactor
      rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, zero]
      real_grind

private theorem past_frontier (θ d : selection.Carrier) {z : List Nat} {a : Nat}
    (beyond : tables z < a) : seatFactor θ d z a = 0 := by
  unfold seatFactor
  by_cases empty : z = []
  · subst empty
    have nonzero : a ≠ 0 := by
      have zero : tables ([] : List Nat) = 0 := rfl
      omega
    rw [ite_eq_left rfl, ite_eq_right nonzero]
  · rw [ite_eq_right empty, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem mass_invariant {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    (z : List Nat) : 0 ≤ seatingMass θ d z ∧ (seatingMass θ d z ≠ 0 → Reachable θ d z) := by
  have reverse : ∀ w : List Nat,
      0 ≤ seatingMass θ d w.reverse ∧ (seatingMass θ d w.reverse ≠ 0 → Reachable θ d w.reverse) := by
    intro w
    induction w with
    | nil =>
        refine ⟨?_, fun _ => Reachable.nil θ d⟩
        show (0 : selection.Carrier) ≤ 1
        grind
    | cons a w ih =>
        rw [List.reverse_cons, seatingMass_snoc]
        obtain ⟨nonnegative, reachable⟩ := ih
        by_cases zero : seatingMass θ d w.reverse = 0
        · rw [zero]
          refine ⟨by grind, fun nonzero => absurd (by grind) nonzero⟩
        · have reach := reachable zero
          have factor := reach.seatFactor_nonnegative params a
          refine ⟨product_nonnegative nonnegative factor, fun nonzero => ?_⟩
          have positive : seatFactor θ d w.reverse a ≠ 0 := by
            intro vanish
            rw [vanish] at nonzero
            exact nonzero (by grind)
          have bound : a ≤ tables w.reverse := by
            by_cases bound : a ≤ tables w.reverse
            · exact bound
            · exact absurd (past_frontier θ d (by omega)) positive
          exact reach.snoc params bound positive
  simpa only [List.reverse_reverse] using reverse z.reverse

/-- The sequential mass of every label list is nonnegative. -/
@[trust_claim] theorem seatingMass_nonnegative {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) (z : List Nat) : 0 ≤ seatingMass θ d z :=
  (mass_invariant params z).1

/-- A label list of nonzero sequential mass is a reachable seating. -/
@[trust_claim] theorem reachable_of_seatingMass {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) {z : List Nat} (nonzero : seatingMass θ d z ≠ 0) :
    Reachable θ d z :=
  (mass_invariant params z).2 nonzero

private def openCount (z : List Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => openCount z count + z.count count

private theorem openCount_nil : ∀ count, openCount [] count = 0
  | 0 => rfl
  | count + 1 => by rw [openCount, openCount_nil count]; rfl

private theorem openCount_cons (z : List Nat) (b : Nat) :
    ∀ count, openCount (b :: z) count = openCount z count + if b < count then 1 else 0
  | 0 => rfl
  | count + 1 => by
      simp only [openCount, openCount_cons z b count, List.count_cons, beq_iff_eq]
      split <;> split <;> split <;> omega

private theorem openCount_length : ∀ (z : List Nat) (count : Nat), (∀ a ∈ z, a < count) →
    openCount z count = z.length
  | [], count, _ => openCount_nil count
  | b :: z, count, below => by
      rw [openCount_cons, openCount_length z count (fun a member => below a (.tail _ member)),
        ite_eq_left (below b (.head _)), List.length_cons]

private def openFactor (θ d : selection.Carrier) (z : List Nat) : Nat → selection.Carrier
  | 0 => 0
  | count + 1 => openFactor θ d z count + seatFactor θ d z count

private theorem openFactor_open (θ d : selection.Carrier) {z : List Nat} (nonempty : z ≠ []) :
    ∀ count, count ≤ tables z → openFactor θ d z count =
      ((openCount z count : selection.Carrier) - (count : selection.Carrier) * d) /
        (θ + (z.length : selection.Carrier))
  | 0, _ => by
      simp only [openFactor, openCount]
      grind
  | count + 1, bound => by
      rw [openFactor, openFactor_open θ d nonempty count (by omega), openCount]
      unfold seatFactor
      rw [ite_eq_right nonempty, ite_eq_left (by omega)]
      grind

private theorem openFactor_total {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (valid : Valid z) : openFactor θ d z (tables z + 1) = 1 := by
  by_cases empty : z = []
  · subst empty
    show openFactor θ d [] 0 + seatFactor θ d [] 0 = 1
    simp only [openFactor, seatFactor, ite_eq_left]
    grind
  · have denominator := denominator_pos params z.length (List.length_pos_iff.mpr empty)
    rw [openFactor, openFactor_open θ d empty (tables z) (Nat.le_refl _),
      openCount_length z (tables z) valid.label_lt]
    unfold seatFactor
    rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    generalize (z.length : selection.Carrier) = m at denominator ⊢
    have positive : θ + m ≠ 0 := by grind
    grind

private theorem partialSum_openFactor {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (reach : Reachable θ d z) : ∀ count,
    ENNReal.partialSum (fun a => ENNReal.ofReal (seatFactor θ d z a)) count =
      ENNReal.ofReal (openFactor θ d z count)
  | 0 => by
      show ENNReal.zero = ENNReal.ofReal 0
      rw [← Probability.Real.Grind.zero_eq]
      exact ENNReal.ofReal_zero.symm
  | count + 1 => by
      have sumNonnegative : ∀ count, 0 ≤ openFactor θ d z count := by
        intro count
        induction count with
        | zero => exact le_refl _
        | succ count induction =>
            have term := reach.seatFactor_nonnegative params count
            change 0 ≤ openFactor θ d z count + seatFactor θ d z count
            grind
      rw [ENNReal.partialSum, partialSum_openFactor params reach count, openFactor]
      have sum := sumNonnegative count
      have term := reach.seatFactor_nonnegative params count
      rw [← Probability.Real.Grind.zero_eq] at sum term
      exact (ENNReal.ofReal_add sum term).symm

/-- At a reachable seating the seat factors sum to one. -/
@[trust_claim] theorem Reachable.seatFactor_tsum {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) {z : List Nat} (reach : Reachable θ d z) :
    ENNReal.tsum (fun a => ENNReal.ofReal (seatFactor θ d z a)) = ENNReal.one := by
  rw [← ENNReal.partialSum_add_tail _ (tables z + 1), partialSum_openFactor params reach,
    openFactor_total params reach.1]
  have tail : ∀ index, ENNReal.ofReal (seatFactor θ d z (tables z + 1 + index)) =
      ENNReal.zero := by
    intro index
    rw [past_frontier θ d (by omega), ← Probability.Real.Grind.zero_eq]
    exact ENNReal.ofReal_zero
  rw [ENNReal.tsum_congr tail, ENNReal.tsum_zero, ENNReal.add_zero, ← Probability.Real.Grind.one_eq]
  exact ENNReal.ofReal_one

end
end Probability.Measure.Exchangeable.PitmanYor
