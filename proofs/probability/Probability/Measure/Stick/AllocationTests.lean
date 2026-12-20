module

public import Probability.Measure.Stick.Allocation
public import Probability.Measure.Stick.Tests

@[expose] public section

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

namespace Probability.Measure.Stick.AllocationTests

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Exchangeable.PitmanYor
open scoped Probability.Real.Grind

variable {α : Type} {space : Space α}

example (breaks : Break space) (table : Measure (Space.pi fun _ : Nat => space)) :
    allocation breaks table 2 (Set.singleton [7, 2, 7]) = ENNReal.zero := by
  rw [allocation_singleton, ite_eq_right (by decide)]

example (breaks : Break space) (table : Measure (Space.pi fun _ : Nat => space)) :
    allocation breaks table 3 (Set.singleton [7, 2, 7]) =
      lintegral table (fun point => ENNReal.mul (weight breaks point 7)
        (ENNReal.mul (weight breaks point 2) (weight breaks point 7))) := by
  rw [allocation_singleton, ite_eq_left (by decide : [7, 2, 7].length = 3)]
  simp only [drawMass, ENNReal.mul_one]

example (breaks : Break space) (table : Measure (Space.pi fun _ : Nat => space)) :
    (allocation breaks table 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 2, 0]) =
      ENNReal.zero := by
  rw [allocation_canon_singleton]
  apply canonicalMass_invalid
  intro valid
  have different : canon [0, 2, 0] ≠ [0, 2, 0] := by decide
  exact different (canon_eq_self valid)

example (breaks : Break space) {table : Measure (Space.pi fun _ : Nat => space)}
    (probability : table.IsProbability) :
    allocation breaks table 0 (Set.singleton []) = ENNReal.one := by
  rw [allocation_singleton, ite_eq_left (by decide : ([] : List Nat).length = 0)]
  change lintegral table (fun _ => ENNReal.one) = ENNReal.one
  rw [lintegral_const, probability.univ_eq_one, ENNReal.one_mul]

example {table : Measure (Space.pi fun _ : Nat => Space.discrete Unit)}
    (probability : table.IsProbability) :
    allocation Tests.allStop table 3 (Set.singleton [0, 0, 0]) = ENNReal.one := by
  rw [allocation_singleton, ite_eq_left (by decide : [0, 0, 0].length = 3)]
  change lintegral table (fun _ => ENNReal.mul ENNReal.one
    (ENNReal.mul ENNReal.one (ENNReal.mul ENNReal.one ENNReal.one))) = ENNReal.one
  simp only [ENNReal.one_mul]
  rw [lintegral_const, probability.univ_eq_one, ENNReal.one_mul]

example {table : Measure (Space.pi fun _ : Nat => Space.discrete Unit)}
    (probability : table.IsProbability) (count : Nat) :
    (allocation Tests.allStop table count).IsProbability :=
  allocation_probability Tests.allStop probability
    (Measure.ae_of_forall fun point => weights_sum_one_of_terminal Tests.allStop point 0 rfl) count

example (table : Measure (Space.pi fun _ : Nat => Space.discrete Unit)) :
    allocation Tests.noStop table 1 Set.univ = ENNReal.zero := by
  rw [allocation_apply]
  calc
    _ = lintegral table (fun _ => ENNReal.zero) := by
      apply lintegral_congr
      intro point
      change (ENNReal.tsum fun atom =>
        if Set.univ [atom] then drawMass (weight Tests.noStop point) [atom] else ENNReal.zero) = _
      calc
        _ = ENNReal.tsum (fun _ => ENNReal.zero) := by
          apply ENNReal.tsum_congr
          intro atom
          calc
            _ = drawMass (weight Tests.noStop point) [atom] := ite_eq_left True.intro
            _ = ENNReal.zero := by
              simp only [drawMass, Tests.noStop_weight, ENNReal.zero_mul]
        _ = ENNReal.zero := ENNReal.tsum_zero
    _ = ENNReal.zero := lintegral_zero table

local notation "C" => selection.Carrier

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 1).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0]) =
      ENNReal.one := by
  rw [allocation_canon_singleton]
  have valid : Valid [0] := Valid.snoc Valid.nil (by simp [tables])
  change canonicalMass unitBreak sticks [0].length [0] = ENNReal.one
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [1]) = ENNReal.one
  have mass : sizeEppf (-(1 / 4 : C)) (1 / 2) [1] = 1 := by
    change (1 : C) / 1 * (blockFactor (1 / 2) 1 * 1) = 1
    rw [blockFactor_one]
    grind
  rw [mass, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 2).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 0]) =
      ENNReal.ofReal (2 / 3 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 0] := by
    have same : canon [0, 0] = [0, 0] := by decide
    exact same ▸ (canon_valid [0, 0]).1
  change canonicalMass unitBreak sticks [0, 0].length [0, 0] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [2]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_nil,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 2).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 1]) =
      ENNReal.ofReal (1 / 3 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 1] := by
    have same : canon [0, 1] = [0, 1] := by decide
    exact same ▸ (canon_valid [0, 1]).1
  change canonicalMass unitBreak sticks [0, 1].length [0, 1] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [1, 1]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 0, 0]) =
      ENNReal.ofReal (4 / 7 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 0, 0] := by
    have same : canon [0, 0, 0] = [0, 0, 0] := by decide
    exact same ▸ (canon_valid [0, 0, 0]).1
  change canonicalMass unitBreak sticks [0, 0, 0].length [0, 0, 0] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [3]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_nil,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 0, 1]) =
      ENNReal.ofReal (2 / 21 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 0, 1] := by
    have same : canon [0, 0, 1] = [0, 0, 1] := by decide
    exact same ▸ (canon_valid [0, 0, 1]).1
  change canonicalMass unitBreak sticks [0, 0, 1].length [0, 0, 1] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [2, 1]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 1, 0]) =
      ENNReal.ofReal (2 / 21 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 1, 0] := by
    have same : canon [0, 1, 0] = [0, 1, 0] := by decide
    exact same ▸ (canon_valid [0, 1, 0]).1
  change canonicalMass unitBreak sticks [0, 1, 0].length [0, 1, 0] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [2, 1]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 1, 1]) =
      ENNReal.ofReal (2 / 21 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 1, 1] := by
    have same : canon [0, 1, 1] = [0, 1, 1] := by decide
    exact same ▸ (canon_valid [0, 1, 1]).1
  change canonicalMass unitBreak sticks [0, 1, 1].length [0, 1, 1] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [1, 2]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

example {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct sticks (pitmanYorLaws (-(1 / 4 : C)) (1 / 2))) :
    (allocation unitBreak sticks 3).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) (Set.singleton [0, 1, 2]) =
      ENNReal.ofReal (1 / 7 : C) := by
  rw [allocation_canon_singleton]
  have valid : Valid [0, 1, 2] := by
    have same : canon [0, 1, 2] = [0, 1, 2] := by decide
    exact same ▸ (canon_valid [0, 1, 2]).1
  change canonicalMass unitBreak sticks [0, 1, 2].length [0, 1, 2] = _
  rw [canonicalMass_pitmanYor product (by grind) (by grind) (by grind) valid]
  change ENNReal.ofReal (sizeEppf (-(1 / 4 : C)) (1 / 2) [1, 1, 1]) = _
  congr 1
  simp only [sizeEppf, blocks, blockFactor, rising, up, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub]
  grind

universe u

example {β : Type u} {atomSpace : Space β} {theta discount : C}
    {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (stickProduct : Pi.IsProduct sticks (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1) (above : -discount < theta)
    {atoms : Measure (Space.pi fun _ : Nat => atomSpace)} {base : Measure atomSpace}
    (atomProduct : Pi.IsProduct atoms (fun _ => base))
    {score : List Nat → List β → ENNReal}
    (measurable : ∀ seating, ENNRealMeasurable (Space.list atomSpace) (score seating)) :
    (allocation unitBreak sticks 3).bind
        (rawHistoryAtoms atoms (fun history => score (canon history))) =
      (pitmanYorPartition theta discount 3).bind (partitionAtoms atoms score) :=
  allocation_pitmanYor_atoms_scored stickProduct nonnegative below above atomProduct 3 measurable

end Probability.Measure.Stick.AllocationTests
