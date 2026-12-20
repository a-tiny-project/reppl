module
public import Probability.Real.Arithmetic

set_option autoImplicit false

namespace Probability.Analysis.Count
public section

open Probability.Real.Construction.Dedekind

@[expose] def IsFloor (floor : selection.Carrier → Nat) : Prop :=
  ∀ value count, floor value = count ↔
    lt value (selection.ofRat ((count + 1 : Nat) : Rat)) ∧
    ∀ smaller, smaller < count → ¬lt value (selection.ofRat ((smaller + 1 : Nat) : Rat))

namespace IsFloor

variable {floor : selection.Carrier → Nat}

theorem lt_succ_iff (criterion : IsFloor floor) (value : selection.Carrier) (count : Nat) :
    floor value < count + 1 ↔ lt value (selection.ofRat ((count + 1 : Nat) : Rat)) := by
  obtain ⟨below, least⟩ := (criterion value (floor value)).mp rfl
  exact ⟨fun h => lt_of_lt_of_le below ((ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr h)),
    fun h => Nat.lt_succ_of_le (Nat.le_of_not_gt fun smaller => least _ smaller h)⟩

theorem lt_iff (criterion : IsFloor floor) {value : selection.Carrier}
    (nonnegative : le zero value) (bound : Nat) :
    floor value < bound ↔ lt value (selection.ofRat (bound : Rat)) := by
  cases bound with
  | zero =>
    rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero]
    exact iff_of_false (Nat.not_lt_zero _) (fun h => h.right nonnegative)
  | succ n => exact criterion.lt_succ_iff value n

theorem eq_iff (criterion : IsFloor floor) {value : selection.Carrier}
    (nonnegative : le zero value) (count : Nat) :
    floor value = count ↔ lt value (selection.ofRat ((count + 1 : Nat) : Rat)) ∧
      ¬lt value (selection.ofRat (count : Rat)) := by
  rw [← criterion.lt_succ_iff, ← criterion.lt_iff nonnegative]
  omega

end IsFloor

end
end Probability.Analysis.Count
