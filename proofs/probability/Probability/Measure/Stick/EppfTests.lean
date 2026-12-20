module

public import Probability.Measure.Stick.Eppf

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.EppfTests

open Probability.Real Probability.Measure Probability.Measure.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Exchangeable.PitmanYor
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

private theorem blockFactor_two (discount : C) : blockFactor discount 2 = 1 - discount := by
  change rising (-discount) 1 1 = 1 - discount
  simp only [rising]
  grind

private theorem one (theta discount : C) : sizeEppf theta discount [1] = 1 := by
  change (1 : C) / 1 * (blockFactor discount 1 * 1) = 1
  rw [blockFactor_one]
  grind

private theorem two (theta discount : C) :
    sizeEppf theta discount [2] = (1 - discount) / (theta + 1) := by
  change (1 : C) / up (theta + 1) 1 * (blockFactor discount 2 * 1) = _
  rw [blockFactor_two]
  simp only [up]
  grind

private theorem pair (theta discount : C) :
    sizeEppf theta discount [1, 1] = (theta + discount) / (theta + 1) := by
  change rising theta discount 1 / up (theta + 1) 1 *
    (blockFactor discount 1 * (blockFactor discount 1 * 1)) = _
  rw [blockFactor_one]
  simp only [rising, up]
  grind

private theorem triple (theta discount : C) : sizeEppf theta discount [2, 1] =
    (theta + discount) * (1 - discount) / ((theta + 1) * (theta + 2)) := by
  change rising theta discount 1 / up (theta + 1) 2 *
    (blockFactor discount 2 * (blockFactor discount 1 * 1)) = _
  rw [blockFactor_one, blockFactor_two]
  simp only [rising, up]
  grind

example : sizeEppf (-(1 / 4 : C)) (1 / 2) [1] = 1 := one _ _

example : sizeEppf (-(1 / 4 : C)) (1 / 2) [2] = 2 / 3 := by
  rw [two]
  grind

example : sizeEppf (-(1 / 4 : C)) (1 / 2) [1, 1] = 1 / 3 := by
  rw [pair]
  grind

example : sizeEppf (-(1 / 4 : C)) (1 / 2) [2, 1] = 2 / 21 := by
  rw [triple]
  grind

example {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    canonicalMass unitBreak table 1 [0] = ENNReal.one := by
  have valid : Valid [0] := Valid.snoc Valid.nil (by simp [tables])
  change canonicalMass unitBreak table [0].length [0] = ENNReal.one
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  rw [show blockSizes [0] = [1] from rfl, one,
    ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]

example {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    canonicalMass unitBreak table 3 [0, 1, 0] = ENNReal.ofReal (2 / 21 : C) := by
  have first : Valid [0] := Valid.snoc Valid.nil (by simp [tables])
  have second : Valid [0, 1] := Valid.snoc first (by decide)
  have valid : Valid [0, 1, 0] := Valid.snoc second (by decide)
  change canonicalMass unitBreak table [0, 1, 0].length [0, 1, 0] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid,
    show blockSizes [0, 1, 0] = [2, 1] from rfl, triple]
  congr 1
  grind

end Probability.Measure.Stick.EppfTests
