module

public import Probability.Analysis.Real.MonotoneSequence
import Probability.Real.Grind

/-! Subsequences of real sequences, and the Bolzano–Weierstrass theorem.

A subsequence reads a sequence at strictly increasing indices. Every real
sequence has a monotone subsequence: either infinitely many indices are peaks,
whose value no later value exceeds, and the peaks descend; or past some index
none is, and each value is exceeded later, so an ascending subsequence can be
chosen. A bounded monotone sequence converges by Dedekind completeness
(`monotone_bounded_converges`), so a bounded sequence has a convergent
subsequence.

The interval Heine–Borel theorem (`Probability.Measure.Real.Compact.exists_prefix_cover`)
is the other compactness fact about the line. Both are proved from the least
upper bound (`exists_lub`), and neither restates the other, so they cannot
drift apart. Bolzano–Weierstrass is proved here directly: a derivation from
countable interval covers would enumerate rational intervals, find a cluster
point and then extract the subsequence, and would make a fact about sequences
depend on a measure-theory module.
-/

set_option autoImplicit false

namespace Probability.Analysis.Real

open Probability.Real.Construction.Dedekind

noncomputable section

/-- The indices of a subsequence: each is larger than the one before. -/
@[expose] public def StrictlyIncreasing (index : Nat → Nat) : Prop :=
  ∀ position, index position < index (position + 1)

namespace StrictlyIncreasing

variable {index : Nat → Nat}

/-- Strictly increasing indices keep strict order. -/
public theorem lt (increasing : StrictlyIncreasing index) {first second : Nat}
    (ordered : first < second) : index first < index second := by
  induction second with
  | zero => exact absurd ordered (Nat.not_lt_zero first)
  | succ second induction =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp ordered with earlier | same
      · exact Nat.lt_trans (induction earlier) (increasing second)
      · subst same
        exact increasing first

/-- Strictly increasing indices keep weak order. -/
public theorem le (increasing : StrictlyIncreasing index) {first second : Nat}
    (ordered : first ≤ second) : index first ≤ index second := by
  rcases Nat.lt_or_eq_of_le ordered with earlier | same
  · exact Nat.le_of_lt (increasing.lt earlier)
  · exact Nat.le_of_eq (congrArg index same)

/-- A subsequence's index at a position is at least the position. -/
public theorem self_le (increasing : StrictlyIncreasing index) (position : Nat) :
    position ≤ index position := by
  induction position with
  | zero => exact Nat.zero_le _
  | succ position induction => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt induction
      (increasing position))

/-- A subsequence of a subsequence is a subsequence. -/
public theorem comp {outer : Nat → Nat} (increasing : StrictlyIncreasing index)
    (outerIncreasing : StrictlyIncreasing outer) :
    StrictlyIncreasing fun position => index (outer position) :=
  fun position => increasing.lt (outerIncreasing position)

end StrictlyIncreasing

/-- Every subsequence of a convergent sequence converges to its limit. -/
public theorem ConvergesTo.subsequence {values : Nat → selection.Carrier}
    {limit : selection.Carrier} (converges : ConvergesTo values limit)
    {index : Nat → Nat} (increasing : StrictlyIncreasing index) :
    ConvergesTo (fun position => values (index position)) limit := by
  intro epsilon positive
  obtain ⟨stage, close⟩ := converges epsilon positive
  exact ⟨stage, fun position later =>
    close _ (Nat.le_trans later (increasing.self_le position))⟩

/-- Steps that never decrease make a monotone sequence. -/
private theorem monotone_of_steps {values : Nat → selection.Carrier}
    (steps : ∀ position, le (values position) (values (position + 1))) :
    ∀ first second, first ≤ second → le (values first) (values second) := by
  intro first second ordered
  induction second with
  | zero =>
      rw [Nat.le_zero.mp ordered]
      exact le_refl _
  | succ second induction =>
      rcases Nat.lt_or_eq_of_le ordered with earlier | same
      · exact le_trans (induction (Nat.le_of_lt_succ earlier)) (steps second)
      · rw [same]
        exact le_refl _

/-- Indices chosen by a successor rule: each index is the rule applied to the
one before, starting from `start`. -/
private def iterate (step : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | position + 1 => step (iterate step start position)

/-- Every real sequence has a monotone subsequence, ascending or descending. -/
public theorem exists_monotone_subsequence (values : Nat → selection.Carrier) :
    ∃ index : Nat → Nat, StrictlyIncreasing index ∧
      ((∀ position, le (values (index position)) (values (index (position + 1)))) ∨
        (∀ position, le (values (index (position + 1))) (values (index position)))) := by
  classical
  -- A peak is an index whose value no later value exceeds.
  let peak : Nat → Prop := fun index => ∀ later, index < later → le (values later) (values index)
  by_cases unbounded : ∀ stage, ∃ index, stage ≤ index ∧ peak index
  · -- Infinitely many peaks descend.
    have next : ∀ current, ∃ index, current < index ∧ peak index := fun current =>
      let ⟨index, above, isPeak⟩ := unbounded (current + 1)
      ⟨index, above, isPeak⟩
    let step : Nat → Nat := fun current => Classical.choose (next current)
    have stepAbove : ∀ current, current < step current := fun current =>
      (Classical.choose_spec (next current)).1
    have stepPeak : ∀ current, peak (step current) := fun current =>
      (Classical.choose_spec (next current)).2
    let index := iterate step (step 0)
    have indexPeak : ∀ position, peak (index position) := by
      intro position
      cases position with
      | zero => exact stepPeak 0
      | succ position => exact stepPeak _
    refine ⟨index, fun position => stepAbove _, Or.inr fun position => ?_⟩
    exact indexPeak position _ (stepAbove _)
  · -- Past some stage no index is a peak, and each value is exceeded later.
    obtain ⟨stage, beyond⟩ := Classical.not_forall.mp unbounded
    have rise : ∀ current, ∃ index, current < index ∧
        (stage ≤ current → lt (values current) (values index)) := by
      intro current
      by_cases late : stage ≤ current
      · have notPeak : ¬peak current := fun isPeak => beyond ⟨current, late, isPeak⟩
        obtain ⟨index, rest⟩ := Classical.not_forall.mp notPeak
        obtain ⟨above, exceeds⟩ := Classical.not_imp.mp rest
        exact ⟨index, above, fun _ => lt_of_not_le exceeds⟩
      · exact ⟨current + 1, Nat.lt_add_one current, fun early => absurd early late⟩
    let step : Nat → Nat := fun current => Classical.choose (rise current)
    have stepAbove : ∀ current, current < step current := fun current =>
      (Classical.choose_spec (rise current)).1
    have stepRises : ∀ current, stage ≤ current → lt (values current) (values (step current)) :=
      fun current => (Classical.choose_spec (rise current)).2
    let index := iterate step stage
    have indexLate : ∀ position, stage ≤ index position := by
      intro position
      induction position with
      | zero => exact Nat.le_refl stage
      | succ position induction => exact Nat.le_trans induction (Nat.le_of_lt (stepAbove _))
    refine ⟨index, fun position => stepAbove _, Or.inl fun position => ?_⟩
    exact le_of_lt (stepRises _ (indexLate position))

/-- A real sequence that falls at every step. -/
@[expose] public def StrictlyDecreasing (values : Nat → selection.Carrier) : Prop :=
  ∀ position, lt (values (position + 1)) (values position)

namespace StrictlyDecreasing

variable {values : Nat → selection.Carrier}

/-- A falling sequence reverses strict order. -/
public theorem lt (falling : StrictlyDecreasing values) {first second : Nat}
    (ordered : first < second) : lt (values second) (values first) := by
  induction second with
  | zero => exact absurd ordered (Nat.not_lt_zero first)
  | succ second induction =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp ordered with earlier | same
      · exact lt_trans (falling second) (induction earlier)
      · subst same
        exact falling first

/-- A falling sequence reverses weak order. -/
public theorem le (falling : StrictlyDecreasing values) {first second : Nat}
    (ordered : first ≤ second) : le (values second) (values first) := by
  rcases Nat.lt_or_eq_of_le ordered with earlier | same
  · exact le_of_lt (falling.lt earlier)
  · rw [same]
    exact le_refl _

/-- A falling sequence takes each value once. -/
public theorem injective (falling : StrictlyDecreasing values) {first second : Nat}
    (same : values first = values second) : first = second := by
  rcases Nat.lt_trichotomy first second with earlier | equal | later
  · have reversed := falling.lt earlier
    rw [same] at reversed
    exact absurd reversed (lt_irrefl _)
  · exact equal
  · have reversed := falling.lt later
    rw [same] at reversed
    exact absurd reversed (lt_irrefl _)

end StrictlyDecreasing

/-- A positive sequence converging to zero has a falling subsequence: past
each value, a later one lies below it. -/
public theorem exists_strictly_decreasing_subsequence {values : Nat → selection.Carrier}
    (positive : ∀ position, lt zero (values position))
    (converges : ConvergesTo values zero) :
    ∃ index : Nat → Nat, StrictlyIncreasing index ∧
      StrictlyDecreasing fun position => values (index position) := by
  classical
  have below : ∀ current, ∃ later, current < later ∧
      lt (values later) (values current) := by
    intro current
    obtain ⟨stage, close⟩ := converges (values current) (positive current)
    refine ⟨max stage (current + 1),
      Nat.lt_of_lt_of_le (Nat.lt_add_one current) (Nat.le_max_right _ _), ?_⟩
    have near := close (max stage (current + 1)) (Nat.le_max_left stage (current + 1))
    rwa [sub_zero, abs_of_nonnegative (le_of_lt (positive _))] at near
  let step : Nat → Nat := fun current => Classical.choose (below current)
  exact ⟨iterate step 0, fun position => (Classical.choose_spec (below _)).1,
    fun position => (Classical.choose_spec (below _)).2⟩

/-- A negated sequence converges to the negated limit. -/
private theorem convergesTo_neg {values : Nat → selection.Carrier} {limit : selection.Carrier}
    (converges : ConvergesTo (fun position => neg (values position)) limit) :
    ConvergesTo values (neg limit) := by
  intro epsilon positive
  obtain ⟨stage, close⟩ := converges epsilon positive
  refine ⟨stage, fun position later => ?_⟩
  have near := close position later
  rwa [← abs_neg, show neg (sub (neg (values position)) limit) =
    sub (values position) (neg limit) by real_grind] at near

/-- Bolzano–Weierstrass: a bounded real sequence has a convergent subsequence. -/
public theorem exists_convergent_subsequence {values : Nat → selection.Carrier}
    {bound : selection.Carrier} (bounded : ∀ position, le (abs (values position)) bound) :
    ∃ (index : Nat → Nat) (limit : selection.Carrier), StrictlyIncreasing index ∧
      ConvergesTo (fun position => values (index position)) limit := by
  obtain ⟨index, increasing, ascending | descending⟩ := exists_monotone_subsequence values
  · obtain ⟨limit, converges⟩ := monotone_bounded_converges
      (fun position => values (index position)) (monotone_of_steps ascending)
      ⟨bound, fun position => le_trans (le_abs _) (bounded _)⟩
    exact ⟨index, limit, increasing, converges⟩
  · obtain ⟨limit, converges⟩ := monotone_bounded_converges
      (fun position => neg (values (index position)))
      (monotone_of_steps fun position => neg_le_neg_iff.mpr (descending position))
      ⟨bound, fun position => le_trans (le_abs _) (by rw [abs_neg]; exact bounded _)⟩
    exact ⟨index, neg limit, increasing, convergesTo_neg converges⟩

end

end Probability.Analysis.Real
