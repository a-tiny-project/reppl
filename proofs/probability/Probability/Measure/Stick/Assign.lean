module

public import Probability.Real.Series.Tail
public import Probability.Real.Series.Convergence
public import Probability.Real.Extended.Power

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real

noncomputable def pickSum : List Nat → (Nat → List Nat → ENNReal) → ENNReal
  | [], _ => ENNReal.zero
  | size :: sizes, term =>
      ENNReal.add (term size sizes) (pickSum sizes fun chosen rest => term chosen (size :: rest))

def close (openAtoms : Nat → Bool) (atom : Nat) : Nat → Bool :=
  fun other => openAtoms other && other != atom

noncomputable def assign : List Nat → (Nat → ENNReal) → (Nat → Bool) → ENNReal
  | [], _, _ => ENNReal.one
  | size :: sizes, weights, openAtoms =>
      ENNReal.tsum fun atom =>
        if openAtoms atom then
          ENNReal.mul (ENNReal.pow (weights atom) size)
            (assign sizes weights (close openAtoms atom))
        else ENNReal.zero

theorem tsum_head (values : Nat → ENNReal) :
    ENNReal.tsum values =
      ENNReal.add (values 0) (ENNReal.tsum fun index => values (index + 1)) := by
  have split := ENNReal.partialSum_add_tail values 1
  have first : ENNReal.partialSum values 1 = values 0 := by
    simp only [ENNReal.partialSum, ENNReal.zero_add]
  rw [first] at split
  rw [← split]
  simp only [Nat.add_comm]

theorem pickSum_congr {sizes : List Nat} {left right : Nat → List Nat → ENNReal}
    (same : ∀ chosen rest, (chosen :: rest).Perm sizes → left chosen rest = right chosen rest) :
    pickSum sizes left = pickSum sizes right := by
  induction sizes generalizing left right with
  | nil => rfl
  | cons size sizes induction =>
      simp only [pickSum]
      rw [same size sizes (List.Perm.refl _)]
      congr 1
      apply induction
      intro chosen rest perm
      exact same chosen (size :: rest) ((List.Perm.swap _ _ _).trans (perm.cons _))

theorem pickSum_mul_left (factor : ENNReal) (sizes : List Nat) (term : Nat → List Nat → ENNReal) :
    pickSum sizes (fun chosen rest => ENNReal.mul factor (term chosen rest)) =
      ENNReal.mul factor (pickSum sizes term) := by
  induction sizes generalizing term with
  | nil => exact (ENNReal.mul_zero _).symm
  | cons size sizes induction =>
      simp only [pickSum]
      rw [ENNReal.mul_add, induction]

theorem pickSum_tsum (sizes : List Nat) (term : Nat → Nat → List Nat → ENNReal) :
    ENNReal.tsum (fun index => pickSum sizes (term index)) =
      pickSum sizes (fun chosen rest => ENNReal.tsum fun index => term index chosen rest) := by
  induction sizes generalizing term with
  | nil => exact ENNReal.tsum_zero
  | cons size sizes induction =>
      simp only [pickSum]
      rw [ENNReal.tsum_add, induction]

theorem pickSum_zero (sizes : List Nat) : pickSum sizes (fun _ _ => ENNReal.zero) = ENNReal.zero := by
  induction sizes with
  | nil => rfl
  | cons size sizes induction =>
      simp only [pickSum]
      rw [induction, ENNReal.add_zero]

theorem assign_closed (sizes : List Nat) (weights : Nat → ENNReal) (openAtoms : Nat → Bool)
    (closed : openAtoms 0 = false) :
    assign sizes weights openAtoms =
      assign sizes (fun atom => weights (atom + 1)) (fun atom => openAtoms (atom + 1)) := by
  induction sizes generalizing openAtoms with
  | nil => rfl
  | cons size sizes induction =>
      simp only [assign]
      rw [tsum_head]
      simp only [closed, Bool.false_eq_true, ite_false, ENNReal.zero_add]
      apply ENNReal.tsum_congr
      intro atom
      split
      · congr 1
        rw [induction _ (by simp [close, closed])]
        congr 1
      · rfl

theorem assign_first (sizes : List Nat) (weights : Nat → ENNReal) (openAtoms : Nat → Bool)
    (atomOpen : openAtoms 0 = true) :
    assign sizes weights openAtoms =
      ENNReal.add
        (assign sizes (fun atom => weights (atom + 1)) (fun atom => openAtoms (atom + 1)))
        (pickSum sizes fun chosen rest =>
          ENNReal.mul (ENNReal.pow (weights 0) chosen)
            (assign rest (fun atom => weights (atom + 1)) (fun atom => openAtoms (atom + 1)))) := by
  induction sizes generalizing openAtoms with
  | nil => simp only [assign, pickSum, ENNReal.add_zero]
  | cons size sizes induction =>
      have closedShift : (fun atom => close openAtoms 0 (atom + 1)) =
          fun atom => openAtoms (atom + 1) := by
        funext other
        simp [close]
      have laterShift (atom : Nat) : (fun other => close openAtoms (atom + 1) (other + 1)) =
          close (fun other => openAtoms (other + 1)) atom := by
        funext other
        simp [close]
      have term (atom : Nat) :
          (if openAtoms (atom + 1) then
            ENNReal.mul (ENNReal.pow (weights (atom + 1)) size)
              (assign sizes weights (close openAtoms (atom + 1)))
          else ENNReal.zero) =
            ENNReal.add
              (if openAtoms (atom + 1) then
                ENNReal.mul (ENNReal.pow (weights (atom + 1)) size)
                  (assign sizes (fun other => weights (other + 1))
                    (close (fun other => openAtoms (other + 1)) atom))
              else ENNReal.zero)
              (pickSum sizes fun chosen rest =>
                ENNReal.mul (ENNReal.pow (weights 0) chosen)
                  (if openAtoms (atom + 1) then
                    ENNReal.mul (ENNReal.pow (weights (atom + 1)) size)
                      (assign rest (fun other => weights (other + 1))
                        (close (fun other => openAtoms (other + 1)) atom))
                  else ENNReal.zero)) := by
        by_cases held : openAtoms (atom + 1) = true
        · simp only [held, ite_true]
          rw [induction (close openAtoms (atom + 1)) (by simp [close, atomOpen]), laterShift,
            ENNReal.mul_add]
          congr 1
          rw [← pickSum_mul_left]
          apply pickSum_congr
          intro chosen rest _
          rw [← ENNReal.mul_assoc, ← ENNReal.mul_assoc,
            ENNReal.mul_comm (ENNReal.pow (weights (atom + 1)) size)]
        · simp only [held, Bool.false_eq_true, ite_false, ENNReal.mul_zero, pickSum_zero,
            ENNReal.add_zero]
      simp only [assign]
      rw [tsum_head]
      simp only [atomOpen, ite_true, term]
      rw [assign_closed sizes weights (close openAtoms 0) (by simp [close]), closedShift,
        ENNReal.tsum_add, pickSum_tsum]
      simp only [pickSum, ENNReal.tsum_mul_left, assign]
      rw [ENNReal.add_comm, ENNReal.add_assoc, ENNReal.add_comm (pickSum _ _)]

theorem pow_mul_left (factor base : ENNReal) (count : Nat) :
    ENNReal.pow (ENNReal.mul factor base) count =
      ENNReal.mul (ENNReal.pow factor count) (ENNReal.pow base count) := by
  induction count with
  | zero => exact (ENNReal.one_mul _).symm
  | succ count induction =>
      simp only [ENNReal.pow_succ]
      rw [induction, ENNReal.mul_mul_mul_comm]

theorem assign_scale (factor : ENNReal) (sizes : List Nat) (weights : Nat → ENNReal)
    (openAtoms : Nat → Bool) :
    assign sizes (fun atom => ENNReal.mul factor (weights atom)) openAtoms =
      ENNReal.mul (ENNReal.pow factor sizes.sum) (assign sizes weights openAtoms) := by
  induction sizes generalizing openAtoms with
  | nil => simp only [assign, List.sum_nil, ENNReal.pow_zero, ENNReal.mul_one]
  | cons size sizes induction =>
      simp only [assign, List.sum_cons]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_congr
      intro atom
      split
      · rw [induction, pow_mul_left, ENNReal.pow_add, ENNReal.mul_mul_mul_comm]
      · rw [ENNReal.mul_zero]

end Probability.Measure.Stick
