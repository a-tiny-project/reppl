module

public import Probability.Measure.Stick.Assign
public import Probability.Real.Extended.Approximation

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real

def Solves (moment : Nat → Nat → Nat → ENNReal) (mass : Nat → List Nat → ENNReal) : Prop :=
  ∀ start sizes, (∀ size ∈ sizes, 0 < size) → mass start sizes =
    ENNReal.add (ENNReal.mul (moment start 0 sizes.sum) (mass (start + 1) sizes))
      (pickSum sizes fun chosen rest =>
        ENNReal.mul (moment start chosen rest.sum) (mass (start + 1) rest))

noncomputable def survive (moment : Nat → Nat → Nat → ENNReal) (draws : Nat) :
    Nat → Nat → ENNReal
  | _, 0 => ENNReal.one
  | start, count + 1 => ENNReal.mul (moment start 0 draws) (survive moment draws (start + 1) count)

theorem survive_le_pow {moment : Nat → Nat → Nat → ENNReal} {draws : Nat}
    {ratio : ENNReal} (bounded : ∀ start, ENNReal.le (moment start 0 draws) ratio)
    (start count : Nat) :
    ENNReal.le (survive moment draws start count) (ENNReal.pow ratio count) := by
  induction count generalizing start with
  | zero => exact ENNReal.le_refl _
  | succ count induction =>
      exact ENNReal.mul_le_mul (bounded start) (induction (start + 1))

def Exhausts (moment : Nat → Nat → Nat → ENNReal) : Prop :=
  ∀ start draws, 0 < draws → ∀ error : ENNReal, ENNReal.lt ENNReal.zero error →
    ∃ count, ENNReal.le (survive moment draws start count) error

private theorem le_of_same_rest {moment : Nat → Nat → Nat → ENNReal}
    {left right : Nat → List Nat → ENNReal} (leftSolves : Solves moment left)
    (rightSolves : Solves moment right) {sizes : List Nat}
    (positive : ∀ size ∈ sizes, 0 < size)
    (bounded : ∀ start, ENNReal.le (left start sizes) ENNReal.one)
    (sameRest : ∀ start,
      pickSum sizes (fun chosen rest =>
        ENNReal.mul (moment start chosen rest.sum) (left (start + 1) rest)) =
      pickSum sizes (fun chosen rest =>
        ENNReal.mul (moment start chosen rest.sum) (right (start + 1) rest)))
    (count : Nat) (start : Nat) :
    ENNReal.le (left start sizes)
      (ENNReal.add (right start sizes) (survive moment sizes.sum start count)) := by
  induction count generalizing start with
  | zero =>
      exact ENNReal.le_trans (bounded start) (by
        have := ENNReal.add_le_add_right (ENNReal.zero_le (right start sizes)) ENNReal.one
        rwa [ENNReal.zero_add] at this)
  | succ count induction =>
      rw [leftSolves start sizes positive, sameRest start, rightSolves start sizes positive]
      simp only [survive]
      generalize pickSum sizes (fun chosen rest =>
        ENNReal.mul (moment start chosen rest.sum) (right (start + 1) rest)) = shared
      generalize moment start 0 sizes.sum = factor
      have scaled := ENNReal.mul_le_mul_left (induction (start + 1)) factor
      rw [ENNReal.mul_add] at scaled
      have added := ENNReal.add_le_add_right scaled shared
      refine ENNReal.le_trans added ?_
      rw [ENNReal.add_assoc, ENNReal.add_comm (ENNReal.mul factor _) shared, ← ENNReal.add_assoc]
      exact ENNReal.le_refl _

theorem solves_unique {moment : Nat → Nat → Nat → ENNReal}
    {left right : Nat → List Nat → ENNReal} (leftSolves : Solves moment left)
    (rightSolves : Solves moment right) (exhausts : Exhausts moment)
    (leftEmpty : ∀ start, left start [] = ENNReal.one)
    (rightEmpty : ∀ start, right start [] = ENNReal.one)
    (leftBounded : ∀ start sizes, (∀ size ∈ sizes, 0 < size) →
      ENNReal.le (left start sizes) ENNReal.one)
    (rightBounded : ∀ start sizes, (∀ size ∈ sizes, 0 < size) →
      ENNReal.le (right start sizes) ENNReal.one)
    (sizes : List Nat) (positive : ∀ size ∈ sizes, 0 < size) (start : Nat) :
    left start sizes = right start sizes := by
  induction sizeCount : sizes.length using Nat.strongRecOn generalizing sizes start with
  | ind length induction =>
      cases sizes with
      | nil => rw [leftEmpty, rightEmpty]
      | cons size others =>
          have total : 0 < (size :: others).sum := by
            have := positive size (List.mem_cons_self ..)
            simp only [List.sum_cons]
            omega
          have sameRest : ∀ start,
              pickSum (size :: others) (fun chosen rest =>
                ENNReal.mul (moment start chosen rest.sum) (left (start + 1) rest)) =
              pickSum (size :: others) (fun chosen rest =>
                ENNReal.mul (moment start chosen rest.sum) (right (start + 1) rest)) := by
            intro start
            apply pickSum_congr
            intro chosen rest perm
            have shorter : rest.length < length := by
              have := perm.length_eq
              have countEq : length = others.length + 1 := by
                simpa only [List.length_cons] using sizeCount.symm
              simp only [List.length_cons] at this
              omega
            rw [induction rest.length shorter rest
              (fun n held => positive n (perm.subset (List.mem_cons_of_mem _ held))) (start + 1) rfl]
          have below (first second : Nat → List Nat → ENNReal) (firstSolves : Solves moment first)
              (secondSolves : Solves moment second)
              (bound : ∀ start, ENNReal.le (first start (size :: others)) ENNReal.one)
              (same : ∀ start,
                pickSum (size :: others) (fun chosen rest =>
                  ENNReal.mul (moment start chosen rest.sum) (first (start + 1) rest)) =
                pickSum (size :: others) (fun chosen rest =>
                  ENNReal.mul (moment start chosen rest.sum) (second (start + 1) rest))) :
              ENNReal.le (first start (size :: others)) (second start (size :: others)) := by
            apply ENNReal.le_of_forall_positive_le_add
            intro error errorPositive
            obtain ⟨count, small⟩ := exhausts start _ total error errorPositive
            refine ENNReal.le_trans
              (le_of_same_rest firstSolves secondSolves positive bound same count start) ?_
            exact ENNReal.add_le_add_left small _
          exact ENNReal.le_antisymm
            (below left right leftSolves rightSolves
              (fun start => leftBounded start _ positive) sameRest)
            (below right left rightSolves leftSolves
              (fun start => rightBounded start _ positive) fun start => (sameRest start).symm)

end Probability.Measure.Stick
