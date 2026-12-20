module

public import Probability.Measure.Stick.Partition

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.Tests

open Probability.Real Probability.Measure Probability.Measure.Exchangeable.PitmanYor

example : canon [7, 2, 7] = [0, 1, 0] := by decide

example : firstUse [7, 2, 7] = [7, 2] := by decide

example {β : Type} (atom : β) :
    ((firstUse [7, 2, 7]).map fun _ => atom) = [atom, atom] := rfl

example {β : Type} (atoms : Nat → β) :
    ((firstUse [7, 2, 7]).map atoms, [7, 2, 7].map atoms) =
      ([atoms 7, atoms 2], [atoms 7, atoms 2, atoms 7]) := rfl

example (weights : Nat → ENNReal) (score : List Nat → ENNReal) :
    overHistories 3 (fun history =>
      if canon history = [0, 1, 0] then
        ENNReal.mul (drawMass weights history) (score history)
      else ENNReal.zero) =
    atomSum 2 (fun _ => true) (fun atoms =>
      ENNReal.mul (drawMass weights ([0, 1, 0].map (seat atoms)))
        (score ([0, 1, 0].map (seat atoms)))) :=
  overHistories_canon_scored weights (canon_valid [7, 2, 7]).1 score

example (weights : Nat → ENNReal) (term : List Nat → ENNReal) :
    overHistories 3 (fun history =>
      if canon history = [0, 1, 0] then
        ENNReal.mul (drawMass weights history) (term (firstUse history))
      else ENNReal.zero) =
    atomSum 2 (fun _ => true) (fun atoms =>
      ENNReal.mul (drawMass weights ([0, 1, 0].map (seat atoms))) (term atoms)) :=
  overHistories_canon weights (canon_valid [7, 2, 7]).1 term

example (weights : Nat → ENNReal) :
    overHistories 2 (fun history =>
      if canon history = [0, 0] then drawMass weights history else ENNReal.zero) =
    assign [2] weights (fun _ => true) :=
  canon_mass weights (canon_valid [7, 7]).1

example (weights : Nat → ENNReal) :
    overHistories 2 (fun history =>
      if canon history = [0, 1] then drawMass weights history else ENNReal.zero) =
    assign [1, 1] weights (fun _ => true) :=
  canon_mass weights (canon_valid [7, 2]).1

example (weights : Nat → ENNReal) :
    overHistories 3 (fun history =>
      if canon history = [0, 1, 0] then drawMass weights history else ENNReal.zero) =
    assign [2, 1] weights (fun _ => true) :=
  canon_mass weights (canon_valid [7, 2, 7]).1

noncomputable def allStop : Break (Space.discrete Unit) where
  take := fun _ => ENNReal.one
  pass := fun _ => ENNReal.zero
  take_measurable := ENNRealMeasurable.constant _ _
  pass_measurable := ENNRealMeasurable.constant _ _
  total := fun _ => ENNReal.add_zero _

noncomputable def noStop : Break (Space.discrete Unit) where
  take := fun _ => ENNReal.zero
  pass := fun _ => ENNReal.one
  take_measurable := ENNRealMeasurable.constant _ _
  pass_measurable := ENNRealMeasurable.constant _ _
  total := fun _ => ENNReal.zero_add _

example (point : Nat → Unit) : survival allStop point 1 = ENNReal.zero :=
  survival_zero_of_terminal allStop point 0 rfl

example (point : Nat → Unit) : ENNReal.tsum (weight allStop point) = ENNReal.one :=
  weights_sum_one_of_terminal allStop point 0 rfl

theorem noStop_weight (point : Nat → Unit) (atom : Nat) :
    weight noStop point atom = ENNReal.zero := by
  induction atom generalizing point with
  | zero => rfl
  | succ atom induction =>
      rw [weight, induction, ENNReal.mul_zero]

example (point : Nat → Unit) : ENNReal.tsum (weight noStop point) ≠ ENNReal.one := by
  have all : weight noStop point = (fun _ => ENNReal.zero) := funext (noStop_weight point)
  rw [all, ENNReal.tsum_zero]
  exact ENNReal.one_ne_zero.symm

example (point : Nat → Unit) (count : Nat) : survival noStop point count = ENNReal.one := by
  induction count generalizing point with
  | zero => rfl
  | succ count induction =>
      rw [survival, induction]
      exact ENNReal.one_mul _

end Probability.Measure.Stick.Tests
