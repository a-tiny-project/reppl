module

public import Probability.Measure.Stick.Atoms

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.AtomsTests

open Probability.Real Probability.Measure.Exchangeable.PitmanYor

universe u

variable {α : Type u} {space : Space α}

example : canon [7, 2, 7] = [0, 1, 0] ∧ firstUse [7, 2, 7] = [7, 2] := by decide

example : ¬ ([7, 7] : List Nat).Nodup := by decide

example (point : Nat → α) : readAtoms (firstUse [7, 2, 7]) point = [point 7, point 2] := rfl

example (atom fallback : α) :
    readAtoms (firstUse [7, 2, 7]) (fun _ => atom) = [atom, atom] ∧
      replayAtoms (canon [7, 2, 7]) fallback [atom, atom] = [atom, atom, atom] := by
  exact ⟨rfl, rfl⟩

example (point : Nat → α) (same : point 7 = point 2) :
    (readAtoms (firstUse [7, 2, 7]) point).length = 2 ∧
      readAtoms (firstUse [7, 2, 7]) point = [point 7, point 7] := by
  exact ⟨rfl, by simp only [readAtoms, show firstUse [7, 2, 7] = [7, 2] from rfl,
    List.map_cons, List.map_nil, same]⟩

example (point : Nat → α) (fallback : α) (first second third : α → ENNReal) :
    (fun values : List α => ENNReal.mul (first (values.getD 0 fallback))
      (ENNReal.mul (second (values.getD 1 fallback)) (third (values.getD 2 fallback))))
      (replayAtoms (canon [7, 2, 7]) fallback (readAtoms (firstUse [7, 2, 7]) point)) =
        ENNReal.mul (first (point 7)) (ENNReal.mul (second (point 2)) (third (point 7))) := rfl

example (atom fallback : α) (first second third : α → ENNReal) :
    (fun values : List α => ENNReal.mul (first (values.getD 0 fallback))
      (ENNReal.mul (second (values.getD 1 fallback)) (third (values.getD 2 fallback))))
      (replayAtoms (canon [7, 2, 7]) fallback [atom, atom]) =
        ENNReal.mul (first atom) (ENNReal.mul (second atom) (third atom)) := rfl

example {table : Measure (Space.pi fun _ : Nat => space)} {base : Measure space}
    (product : Pi.IsProduct table (fun _ => base)) :
    table.map (readAtoms [7, 2]) (readAtoms_measurable _) = iidAtoms table 2 :=
  select_distinct product (by decide)

example {table : Measure (Space.pi fun _ : Nat => space)} {base : Measure space}
    (product : Pi.IsProduct table (fun _ => base)) {score : List α → ENNReal}
    (measurable : ENNRealMeasurable (Space.list space) score) :
    scoredAtoms table (firstUse [7, 2, 7]) score = (iidAtoms table 2).withDensity score :=
  firstUse_atoms_scored product [7, 2, 7] measurable

example {table : Measure (Space.pi fun _ : Nat => space)} {base : Measure space}
    (product : Pi.IsProduct table (fun _ => base)) (history : List Nat) (mass : ENNReal) :
    scoredAtoms table (firstUse history) (fun _ => mass) =
      (iidAtoms table (firstUse history).length).withDensity (fun _ => mass) :=
  firstUse_atoms_scored product history (ENNRealMeasurable.constant _ mass)

example {table : Measure (Space.pi fun _ : Nat => space)} {base : Measure space}
    (product : Pi.IsProduct table (fun _ => base))
    (histories : Measure (Space.discrete (List Nat)))
    {score : List Nat → List α → ENNReal}
    (measurable : ∀ seating, ENNRealMeasurable (Space.list space) (score seating)) :
    histories.bind (rawHistoryAtoms table (fun history => score (canon history))) =
      (histories.map canon (MeasurableMap.from_discrete _ _)).bind
        (partitionAtoms table score) :=
  canonical_atoms_scored product histories measurable

end Probability.Measure.Stick.AtomsTests
