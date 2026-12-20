module

public import Probability.Analysis.Real.FiniteVector
public import Probability.Analysis.Real.Subsequence

/-! Bolzano–Weierstrass for finite-dimensional vectors.

A sequence of vectors bounded in the sup norm has a convergent subsequence.
The proof takes the coordinates in turn. Each step extracts, from the
subsequence that already converges on the coordinates taken so far, a further
subsequence on which one more coordinate converges, by the theorem on the line
(`Probability.Analysis.Real.exists_convergent_subsequence`). A subsequence of a
convergent sequence keeps its limit, so the coordinates already settled stay
settled.
-/

set_option autoImplicit false

namespace Probability.Analysis.Real.FiniteVector

open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real

noncomputable section

/-- Every subsequence of a convergent vector sequence converges to its limit. -/
public theorem ConvergesTo.subsequence {dimension : Nat}
    {values : Nat → carrier dimension} {limit : carrier dimension}
    (converges : ConvergesTo values limit) {index : Nat → Nat}
    (increasing : StrictlyIncreasing index) :
    ConvergesTo (fun position => values (index position)) limit := by
  intro radius positive
  obtain ⟨stage, close⟩ := converges radius positive
  exact ⟨stage, fun position later =>
    close _ (Nat.le_trans later (increasing.self_le position))⟩

/-- One subsequence converges on every coordinate of a list. -/
private theorem exists_subsequence_on {dimension : Nat}
    {values : Nat → carrier dimension} {bound : selection.Carrier}
    (bounded : ∀ position, le (supNorm (values position)) bound)
    (coordinates : List (Fin dimension)) :
    ∃ (index : Nat → Nat) (limit : carrier dimension), StrictlyIncreasing index ∧
      ∀ coordinate ∈ coordinates, Probability.Analysis.Real.ConvergesTo
        (fun position => values (index position) coordinate) (limit coordinate) := by
  classical
  induction coordinates with
  | nil =>
      exact ⟨fun position => position, zeroVector dimension, fun position =>
        Nat.lt_add_one position, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons first rest induction =>
      obtain ⟨index, limit, increasing, converges⟩ := induction
      obtain ⟨inner, value, innerIncreasing, innerConverges⟩ :=
        Probability.Analysis.Real.exists_convergent_subsequence
          (values := fun position => values (index position) first)
          fun position => le_trans (coordinate_le_supNorm _ first) (bounded _)
      refine ⟨fun position => index (inner position),
        fun coordinate => if coordinate = first then value else limit coordinate,
        increasing.comp innerIncreasing, fun coordinate member => ?_⟩
      show Probability.Analysis.Real.ConvergesTo
        (fun position => values (index (inner position)) coordinate)
        (if coordinate = first then value else limit coordinate)
      by_cases same : coordinate = first
      · rw [ite_eq_left same, same]
        exact innerConverges
      · rw [ite_eq_right same]
        rcases List.mem_cons.mp member with equal | inRest
        · exact absurd equal same
        · exact (converges coordinate inRest).subsequence innerIncreasing

/-- Bolzano–Weierstrass in finite dimension: a sequence of vectors bounded in
the sup norm has a convergent subsequence. -/
public theorem exists_convergent_subsequence {dimension : Nat}
    {values : Nat → carrier dimension} {bound : selection.Carrier}
    (bounded : ∀ position, le (supNorm (values position)) bound) :
    ∃ (index : Nat → Nat) (limit : carrier dimension), StrictlyIncreasing index ∧
      ConvergesTo (fun position => values (index position)) limit := by
  obtain ⟨index, limit, increasing, converges⟩ :=
    exists_subsequence_on bounded (List.finRange dimension)
  exact ⟨index, limit, increasing, converges_to_of_coordinates fun coordinate =>
    converges coordinate (List.mem_finRange coordinate)⟩

end

end Probability.Analysis.Real.FiniteVector
