import Problib.Probability.Finite.Measure
import Trust.Claim

/-! An unbiased inner mass cannot in general replace an exact mass inside
normalization. This witness uses exact rationals and kernel-checked proofs. -/

set_option autoImplicit false

namespace RePPL.Examples.Teaching

open Problib.Probability

def innerEstimate : FiniteMeasure NNRat :=
  ⟨[(0, ⟨1 / 2, by decide +kernel⟩), (1 + 1, ⟨1 / 2, by decide +kernel⟩)]⟩

def normalizedFirst (mass : NNRat) : NNRat :=
  ⟨(mass : Rat) / ((mass : Rat) + 1), by
    apply Rat.mul_nonneg mass.nonnegative
    apply Rat.le_of_lt
    apply Rat.inv_pos.mpr
    apply Rat.lt_of_le_of_ne (Rat.add_nonneg mass.nonnegative (by decide))
    intro zero
    have oneLe : (1 : Rat) ≤ (mass : Rat) + 1 := by
      simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := 1)).mpr mass.nonnegative
    rw [← zero] at oneLe
    exact (by decide : ¬ ((1 : Rat) ≤ 0)) oneLe⟩

@[trust_claim] theorem unbiased : innerEstimate.integral id = 1 := by decide +kernel

@[trust_claim] theorem normalization_bias :
    (innerEstimate.integral normalizedFirst : Rat) = 1 / 3 := by decide +kernel

@[trust_claim] theorem differs_from_exact :
    innerEstimate.integral normalizedFirst ≠ normalizedFirst 1 := by decide +kernel

end RePPL.Examples.Teaching
