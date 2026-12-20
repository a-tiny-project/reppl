module
import Probability.Real.Grind

public import Probability.Measure.Stick.PitmanYorExhaust

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.PitmanYorExhaustTests

open Probability.Real Probability.Measure.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

example : expectedStop unitBreak (pitmanYorLaws (-(1 / 4 : C)) (1 / 2)) 0 = 2 / 3 := by
  rw [expectedStop_pitmanYor (by real_grind) (by real_grind) (by real_grind)]
  rw [show ((0 : Nat) : Rat) = 0 from rfl, ofRat_zero]
  real_grind

example (index : Nat) : expectedStop unitBreak (pitmanYorLaws (1 : C) 0) index = 1 / 2 := by
  rw [expectedStop_pitmanYor (by real_grind) (by real_grind) (by real_grind)]
  real_grind

example (index : Nat) :
    (2 / 5 : C) * Exhaustion.reciprocal index ≤
      expectedStop unitBreak (pitmanYorLaws (-(1 / 4 : C)) (1 / 2)) index := by
  have bounded := pitmanYor_expectedStop_harmonic
    (theta := -(1 / 4 : C)) (discount := (1 / 2 : C))
    (by real_grind) (by real_grind) (by real_grind) index
  have scale : (1 - (1 / 2 : C)) / (-(1 / 4 : C) + 1 + 1 / 2) = 2 / 5 := by grind
  rwa [scale] at bounded

example {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws (-(1 / 4 : C)) (1 / 2)))
    (start draws : Nat) (drawsPositive : 0 < draws) :
    ∀ error : ENNReal, ENNReal.lt ENNReal.zero error →
      ∃ count, ENNReal.le
        (survive (stickMoment unitBreak (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) draws start count)
        error :=
  exhausts_pitmanYor product (by real_grind) (by real_grind) (by real_grind)
    start draws drawsPositive

example {table : Measure (Space.pi fun _ : Nat => borel)}
    (product : Pi.IsProduct table (pitmanYorLaws (1 : C) 0)) :
    table.AEEq (fun point => ENNReal.tsum (weight unitBreak point)) (fun _ => ENNReal.one) :=
  weights_sum_one_pitmanYor product (by real_grind) (by real_grind) (by real_grind)

end Probability.Measure.Stick.PitmanYorExhaustTests
