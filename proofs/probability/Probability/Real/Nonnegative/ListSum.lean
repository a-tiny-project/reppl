module

public import Probability.Algebra.Sum
public import Probability.Real.Nonnegative.Finite
public import Probability.Linear.Rational.Sum

@[expose] public section

/-! Clamping embedded rationals at zero commutes with summing nonnegative ones. -/

namespace Probability.Real.NNReal

open Probability.Linear.Rational (listSum listSum_nonneg)

theorem listSum_ofReal_ofRat {ι : Type} (indices : List ι) (term : ι → Rat)
    (nonnegative : ∀ index ∈ indices, 0 ≤ term index) :
    additiveLaws.listSum
        (indices.map fun index => ofReal (Construction.Dedekind.selection.ofRat (term index))) =
      ofReal (Construction.Dedekind.selection.ofRat (listSum indices term)) := by
  induction indices with
  | nil =>
      show zero = _
      rw [ofReal_ofRat_of_nonnegative
        (show (0 : Rat) ≤ listSum ([] : List ι) term from Rat.le_refl)]
      exact ofRat_zero.symm
  | cons index rest previous =>
      have restNonnegative := fun other member => nonnegative other (List.mem_cons_of_mem index member)
      show add (ofReal (Construction.Dedekind.selection.ofRat (term index))) (additiveLaws.listSum _) = _
      rw [previous restNonnegative,
        ofReal_ofRat_of_nonnegative (nonnegative index List.mem_cons_self),
        ofReal_ofRat_of_nonnegative (listSum_nonneg rest term restNonnegative),
        ofReal_ofRat_of_nonnegative (listSum_nonneg (index :: rest) term nonnegative)]
      exact (ofRat_add _ _ _ _).symm

/-- A list sum of nonnegative reals vanishes only if every member does. -/
public theorem listSum_member_zero {ι : Type} (values : ι → NNReal) (indices : List ι) (index : ι)
    (member : index ∈ indices)
    (vanishing : NNReal.additiveLaws.listSum (indices.map values) = NNReal.zero) :
    values index = NNReal.zero := by
  induction indices with
  | nil => cases member
  | cons head rest ih =>
    have split : NNReal.add (values head) (NNReal.additiveLaws.listSum (rest.map values)) = NNReal.zero :=
      vanishing
    obtain ⟨first, others⟩ := NNReal.add_eq_zero_iff.mp split
    cases member with
    | head => exact first
    | tail _ later => exact ih later others


end Probability.Real.NNReal
