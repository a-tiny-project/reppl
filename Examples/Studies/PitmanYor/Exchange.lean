module
meta import Trust.Claim

public import Examples.Studies.PitmanYor
public import RePPL.Ch.Meaning.Memo.Chain.ObserveLaws
public import Probability.Measure.Kernel.Pi.Law
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

@[expose] public section

/-! # Partitions in first-use order

Canonical labels number the occupied blocks in their first-use order. The
restaurant factors multiply to Pitman's partition probability (TR 621,
§3.2, Theorem 25, equation (155)), including the empty partition.

These claims concern the seat-factor product and the runtime `seatWeights`
factors. Identifying the categorical seating program's law at every horizon
and arbitrary-item deletion consistency remain separate obligations.
-/

set_option autoImplicit false
namespace Examples.Studies.PitmanYor.Exchange

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind
noncomputable section

/-- The collapsed-filter example's parameters lie in Pitman's infinite-block domain. -/
theorem appendix_params : AdmissiblePY (1 : selection.Carrier) (1 / 2) := by
  apply Or.inl
  grind

private theorem nat_eq (n : Nat) : selection.ofRat (n : Rat) = (n : selection.Carrier) := rfl

private theorem half_eq : selection.ofRat (1 / 2) = (1 / 2 : selection.Carrier) := by
  rw [ofRat_div]
  rfl

/-- The actual runtime seat weights equal the specialized general predictive,
including the first seat and the zero padding. -/
@[trust_claim] theorem seatWeights_factor {n : Nat} {z : List Nat} (valid : Valid z)
    (fits : z.length ≤ n) (lane : Lane n) :
    (weightsAt n z lane).toReal = seatFactor 1 (1 / 2) z lane.1.val := by
  by_cases empty : z = []
  · subst z
    by_cases zero : lane.1.val = 0
    · have next : lane.1.val = tables [] := zero
      rw [seatWeights_new valid fits lane next]
      simp only [seatFactor, ↓reduceIte, zero, tables, List.foldl_nil]
      have rational : (1 + (1 / 2 : Rat) * (0 : Nat)) / ((([] : List Nat).length : Rat) + 1) =
          1 := by decide +kernel
      rw [rational]
      rfl
    · rw [seatWeights_padding valid lane
          (by simpa [tables] using Nat.zero_lt_of_ne_zero zero),
        Probability.Real.NNReal.toReal_zero]
      simp only [seatFactor, ↓reduceIte, zero]
      exact Probability.Real.Grind.zero_eq
  · unfold seatFactor
    rw [ite_eq_right empty]
    by_cases occupied : lane.1.val < tables z
    · rw [ite_eq_left occupied, seatWeights_occupied valid lane occupied]
      simp only [count]
      rw [ofRat_div, ofRat_sub, ofRat_add, half_eq, nat_eq, nat_eq]
      real_grind
    · rw [ite_eq_right occupied]
      by_cases next : lane.1.val = tables z
      · rw [ite_eq_left next, seatWeights_new valid fits lane next]
        rw [ofRat_div, ofRat_add, ofRat_mul, ofRat_add, half_eq, nat_eq, nat_eq]
        real_grind
      · rw [ite_eq_right next, seatWeights_padding valid lane
            (by omega), Probability.Real.NNReal.toReal_zero]
        exact Probability.Real.Grind.zero_eq

end
end Examples.Studies.PitmanYor.Exchange
