module

public import Probability.Measure.Stick.Sticks
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.Exhaustion

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

noncomputable def total (terms : Nat → C) : Nat → C
  | 0 => 0
  | count + 1 => total terms count + terms count

noncomputable def passing : (Nat → C) → Nat → C
  | _, 0 => 1
  | stops, count + 1 => (1 - stops 0) * passing (fun key => stops (key + 1)) count

theorem total_head (terms : Nat → C) (count : Nat) :
    total terms (count + 1) = terms 0 + total (fun key => terms (key + 1)) count := by
  induction count with
  | zero => simp only [total]; grind
  | succ count induction =>
      rw [total, induction, total]
      grind

private theorem mul_nn {a b : C} (left : 0 ≤ a) (right : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg left right

theorem total_nonneg {terms : Nat → C} (nonneg : ∀ key, 0 ≤ terms key) (count : Nat) :
    0 ≤ total terms count := by
  induction count with
  | zero => show (0 : C) ≤ 0; grind
  | succ count induction =>
      have := nonneg count
      show 0 ≤ total terms count + terms count
      grind

theorem passing_bound {stops : Nat → C} (nonneg : ∀ key, 0 ≤ stops key)
    (atMostOne : ∀ key, stops key ≤ 1) (count : Nat) :
    0 ≤ passing stops count ∧ passing stops count * (1 + total stops count) ≤ 1 := by
  induction count generalizing stops with
  | zero => simp only [passing, total]; grind
  | succ count induction =>
      obtain ⟨resting, product⟩ := induction (stops := fun key => stops (key + 1))
        (fun key => nonneg _) (fun key => atMostOne _)
      have first := nonneg 0
      have below := atMostOne 0
      have rest := total_nonneg (terms := fun key => stops (key + 1)) (fun key => nonneg _) count
      have gap := mul_nn (mul_nn first resting) (show 0 ≤ total (fun key => stops (key + 1)) count + stops 0 by grind)
      rw [total_head, passing]
      refine ⟨mul_nn (by grind) resting, ?_⟩
      grind

theorem passing_small {stops : Nat → C} (nonneg : ∀ key, 0 ≤ stops key)
    (atMostOne : ∀ key, stops key ≤ 1) (unbounded : ∀ bound : C, ∃ count, bound ≤ total stops count)
    {error : C} (positive : 0 < error) : ∃ count, passing stops count ≤ error := by
  obtain ⟨count, large⟩ := unbounded (1 / error)
  refine ⟨count, ?_⟩
  obtain ⟨resting, product⟩ := passing_bound nonneg atMostOne count
  have scale : passing stops count * (total stops count - 1 / error) ≥ 0 :=
    mul_nn resting (by grind)
  have ratio : 1 / error * error = 1 := by grind
  have final : passing stops count * (1 / error) ≤ 1 := by grind
  have multiplied := mul_nn (show 0 ≤ 1 - passing stops count * (1 / error) by grind)
    (Lean.Grind.Preorder.le_of_lt positive)
  have simplify : (1 - passing stops count * (1 / error)) * error =
      error - passing stops count := by
    calc
      _ = error - passing stops count * (1 / error * error) := by grind
      _ = _ := by rw [ratio]; grind
  rw [simplify] at multiplied
  grind

noncomputable def reciprocal (key : Nat) : C := 1 / ((key : C) + 1)

private theorem reciprocal_double (count : Nat) :
    total reciprocal (count + 1) + 1 / 2 ≤ total reciprocal (2 * (count + 1)) := by
  induction count with
  | zero =>
      show (0 : C) + reciprocal 0 + 1 / 2 ≤ (0 : C) + reciprocal 0 + reciprocal 1
      have : reciprocal 1 = 1 / 2 := by
        show (1 : C) / (((1 : Nat) : C) + 1) = 1 / 2
        grind
      grind
  | succ count induction =>
      have shape : 2 * (count + 1 + 1) = 2 * (count + 1) + 1 + 1 := by omega
      rw [shape, total, total, total]
      have cast : ((count + 1 : Nat) : C) = (count : C) + 1 := by grind
      have castFirst : ((2 * (count + 1) : Nat) : C) = 2 * (count : C) + 2 := by grind
      have castSecond : ((2 * (count + 1) + 1 : Nat) : C) = 2 * (count : C) + 3 := by grind
      have nonneg : (0 : C) ≤ (count : C) := Lean.Grind.OrderedRing.natCast_nonneg
      have halves : reciprocal (count + 1) = 2 * (1 / (2 * (count : C) + 4)) := by
        show (1 : C) / (((count + 1 : Nat) : C) + 1) = _
        rw [cast]
        have one : (count : C) + 2 ≠ 0 := by grind
        have two : 2 * (count : C) + 4 ≠ 0 := by grind
        grind
      have last : reciprocal (2 * (count + 1) + 1) = 1 / (2 * (count : C) + 4) := by
        show (1 : C) / (((2 * (count + 1) + 1 : Nat) : C) + 1) = _
        rw [castSecond]
        grind
      have middle : 1 / (2 * (count : C) + 4) ≤ reciprocal (2 * (count + 1)) := by
        show _ ≤ (1 : C) / (((2 * (count + 1) : Nat) : C) + 1)
        rw [castFirst]
        have big : 0 < 2 * (count : C) + 4 := by grind
        have small : 0 < 2 * (count : C) + 3 := by grind
        have one : 1 / (2 * (count : C) + 4) * (2 * (count : C) + 4) = 1 := by grind
        have two : 1 / (2 * (count : C) + 3) * (2 * (count : C) + 3) = 1 := by grind
        have gap : 0 ≤ 1 / (2 * (count : C) + 4) * (1 / (2 * (count : C) + 3)) :=
          mul_nn (by
            have h := div_nonnegative (left := (1 : C)) (right := 2 * (count : C) + 4)
              (by real_grind) (by real_grind)
            simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq, Probability.Real.Grind.div_eq] using h) (by
            have h := div_nonnegative (left := (1 : C)) (right := 2 * (count : C) + 3)
              (by real_grind) (by real_grind)
            simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq, Probability.Real.Grind.div_eq] using h)
        have difference : 1 / (2 * (count : C) + 3) - 1 / (2 * (count : C) + 4) =
            1 / (2 * (count : C) + 4) * (1 / (2 * (count : C) + 3)) := by grind
        rw [← difference] at gap
        grind
      rw [total] at induction ⊢
      rw [halves, last] 
      grind

theorem harmonic_unbounded (bound : C) : ∃ count, bound ≤ total reciprocal count := by
  have doubling (steps : Nat) : (steps : C) / 2 ≤ total reciprocal (2 ^ steps) := by
    induction steps with
    | zero =>
        have : reciprocal 0 = 1 := by
          show (1 : C) / (((0 : Nat) : C) + 1) = 1
          grind
        show ((0 : Nat) : C) / 2 ≤ (0 : C) + reciprocal 0
        grind
    | succ steps induction =>
        obtain ⟨previous, shape⟩ : ∃ previous, 2 ^ steps = previous + 1 :=
          ⟨2 ^ steps - 1, by have := Nat.two_pow_pos steps; omega⟩
        have double := reciprocal_double previous
        have power : 2 ^ (steps + 1) = 2 * (previous + 1) := by
          rw [Nat.pow_succ, shape, Nat.mul_comm]
        rw [power]
        rw [shape] at induction
        have cast : ((steps + 1 : Nat) : C) = (steps : C) + 1 := by grind
        rw [cast]
        grind
  obtain ⟨steps, large⟩ := exists_nat_upper (2 * bound)
  have reach : 2 * bound ≤ (steps : C) := large
  have half := doubling steps
  exact ⟨2 ^ steps, by grind⟩

theorem total_add (terms : Nat → C) (start count : Nat) :
    total terms (start + count) = total terms start + total (fun key => terms (start + key)) count := by
  induction count with
  | zero => simp only [Nat.add_zero, total]; grind
  | succ count induction =>
      rw [show start + (count + 1) = (start + count) + 1 by omega, total, induction, total]
      grind

theorem total_mono {left right : Nat → C} (bounded : ∀ key, left key ≤ right key) (count : Nat) :
    total left count ≤ total right count := by
  induction count with
  | zero => simp only [total]; grind
  | succ count induction =>
      have here := bounded count
      simp only [total]
      grind

theorem total_scale (scale : C) (terms : Nat → C) (count : Nat) :
    total (fun key => scale * terms key) count = scale * total terms count := by
  induction count with
  | zero => simp only [total]; grind
  | succ count induction => simp only [total, induction]; grind

theorem unbounded_tail {terms : Nat → C} (nonnegative : ∀ key, 0 ≤ terms key)
    (unbounded : ∀ bound : C, ∃ count, bound ≤ total terms count)
    (start : Nat) (bound : C) : ∃ count, bound ≤ total (fun key => terms (start + key)) count := by
  obtain ⟨count, large⟩ := unbounded (bound + total terms start)
  have extra := total_nonneg (terms := fun key => terms (count + key))
    (fun key => nonnegative _) start
  have append := total_add terms count start
  have split := total_add terms start count
  rw [Nat.add_comm count start] at append
  exact ⟨count, by grind⟩

theorem unbounded_of_harmonic_lower {terms : Nat → C} {scale : C}
    (positive : 0 < scale) (bounded : ∀ key, scale * reciprocal key ≤ terms key)
    (bound : C) : ∃ count, bound ≤ total terms count := by
  obtain ⟨count, large⟩ := harmonic_unbounded (bound / scale)
  have scaled := Lean.Grind.OrderedRing.mul_nonneg
    (show 0 ≤ scale by grind) (show 0 ≤ total reciprocal count - bound / scale by grind)
  have cancel : scale * (bound / scale) = bound := by grind
  have compare := total_mono bounded count
  rw [total_scale] at compare
  exact ⟨count, by grind⟩

theorem passing_lower {stops : Nat → C} (nonnegative : ∀ key, 0 ≤ stops key)
    (atMostOne : ∀ key, stops key ≤ 1) (count : Nat) :
    1 - total stops count ≤ passing stops count := by
  induction count generalizing stops with
  | zero => simp only [total, passing]; grind
  | succ count induction =>
      have rest := induction (stops := fun key => stops (key + 1))
        (fun key => nonnegative _) (fun key => atMostOne _)
      have amount := total_nonneg (terms := fun key => stops (key + 1))
        (fun key => nonnegative _) count
      have first := nonnegative 0
      have below := atMostOne 0
      have scale := Lean.Grind.OrderedRing.mul_nonneg
        (show 0 ≤ 1 - stops 0 by grind)
        (show 0 ≤ passing (fun key => stops (key + 1)) count -
          (1 - total (fun key => stops (key + 1)) count) by grind)
      have product := Lean.Grind.OrderedRing.mul_nonneg first amount
      rw [total_head, passing]
      grind

end Probability.Measure.Stick.Exhaustion

namespace Probability.Measure.Stick

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

variable {α : Type} {space : Space α}
variable {table : Measure (Space.pi fun _ : Nat => space)} {laws : Nat → Measure space}

noncomputable def expectedStop (breaks : Break space) (laws : Nat → Measure space)
    (start : Nat) : C := ENNReal.toReal (stickMoment breaks laws start 1 0)

theorem stickMoment_total (product : Pi.IsProduct table laws) (breaks : Break space)
    (start : Nat) :
    ENNReal.add (stickMoment breaks laws start 1 0) (stickMoment breaks laws start 0 1) =
      ENNReal.one := by
  unfold stickMoment
  simp only [ENNReal.pow_zero, ENNReal.pow_succ, ENNReal.mul_one, ENNReal.one_mul]
  rw [← lintegral_add _ breaks.take_measurable breaks.pass_measurable]
  have same : (fun value => ENNReal.add (breaks.take value) (breaks.pass value)) =
      (fun _ => ENNReal.one) := funext breaks.total
  rw [same, lintegral_const, (product.law_probability start).univ_eq_one, ENNReal.mul_one]

theorem expectedStop_nonnegative (breaks : Break space) (start : Nat) :
    0 ≤ expectedStop breaks laws start := by
  simpa only [expectedStop, Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq] using
    (ENNReal.toReal_nonnegative (stickMoment breaks laws start 1 0))

theorem expectedStop_le_one (product : Pi.IsProduct table laws) (breaks : Break space)
    (start : Nat) : expectedStop breaks laws start ≤ 1 := by
  have bound := le_of_add_eq (stickMoment_total product breaks start)
  have finite := ENNReal.finite_of_le bound True.intro
  have converted := (ENNReal.toReal_le_toReal_iff (right := ENNReal.one) finite True.intro).mpr bound
  simpa only [expectedStop, ENNReal.toReal_one, Probability.Real.Grind.one_eq, Probability.Real.Grind.le_eq] using converted

theorem passMoment_of_expectedStop (product : Pi.IsProduct table laws) (breaks : Break space)
    (start : Nat) : stickMoment breaks laws start 0 1 =
      ENNReal.ofReal (1 - expectedStop breaks laws start) := by
  have total := stickMoment_total product breaks start
  have takeBound := le_of_add_eq total
  have passBound : ENNReal.le (stickMoment breaks laws start 0 1) ENNReal.one := by
    rw [ENNReal.add_comm] at total
    exact le_of_add_eq total
  obtain ⟨taken, takenEq⟩ := ENNReal.exists_finite_of_finite
    (ENNReal.finite_of_le takeBound True.intro)
  obtain ⟨passed, passedEq⟩ := ENNReal.exists_finite_of_finite
    (ENNReal.finite_of_le passBound True.intro)
  have realTotal : NNReal.toReal taken + NNReal.toReal passed = 1 := by
    rw [takenEq, passedEq] at total
    have converted := congrArg ENNReal.toReal total
    change Construction.Dedekind.add (NNReal.toReal taken) (NNReal.toReal passed) =
      Construction.Dedekind.one at converted
    simpa only [Probability.Real.Grind.add_eq, Probability.Real.Grind.one_eq] using converted
  unfold expectedStop
  rw [takenEq, passedEq]
  have complement : 1 - ENNReal.toReal (ENNReal.finite taken) =
      ENNReal.toReal (ENNReal.finite passed) := by
    change 1 - NNReal.toReal taken = NNReal.toReal passed
    grind
  rw [complement, ENNReal.ofReal_toReal_finite]

private theorem ofReal_mul_nonnegative {left right : C} (leftNonneg : 0 ≤ left)
    (rightNonneg : 0 ≤ right) :
    ENNReal.ofReal (left * right) =
      ENNReal.mul (ENNReal.ofReal left) (ENNReal.ofReal right) :=
  by
  exact congrArg ENNReal.finite (NNReal.ofReal_mul
    (by simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq, Probability.Real.Grind.div_eq] using leftNonneg)
    (by simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq, Probability.Real.Grind.div_eq] using rightNonneg))

theorem survive_expectedStop (product : Pi.IsProduct table laws) (breaks : Break space)
    (start count : Nat) : survive (stickMoment breaks laws) 1 start count =
      ENNReal.ofReal (Exhaustion.passing (fun key => expectedStop breaks laws (start + key)) count) := by
  induction count generalizing start with
  | zero =>
      simpa only [survive, Exhaustion.passing, Probability.Real.Grind.one_eq] using ENNReal.ofReal_one.symm
  | succ count induction =>
      rw [survive, induction, passMoment_of_expectedStop product breaks]
      rw [Exhaustion.passing, ofReal_mul_nonnegative]
      · congr 2
        apply congrArg (fun stops => Exhaustion.passing stops count)
        funext key
        simp only [Nat.add_assoc, Nat.add_comm 1 key]
      · have := expectedStop_le_one product breaks start
        grind
      · exact (Exhaustion.passing_bound
          (fun key => expectedStop_nonnegative breaks _) (fun key => expectedStop_le_one product breaks _)
          count).left

theorem exhausts_of_divergent_expectedStop (product : Pi.IsProduct table laws)
    (breaks : Break space)
    (unbounded : ∀ start, ∀ bound : C, ∃ count,
      bound ≤ Exhaustion.total (fun key => expectedStop breaks laws (start + key)) count) :
    Exhausts (stickMoment breaks laws) := by
  apply exhausts_of_one product breaks
  intro start error positive
  cases error with
  | top => exact ⟨0, ENNReal.le_top _⟩
  | finite error =>
      obtain ⟨count, small⟩ := Exhaustion.passing_small
        (fun key => expectedStop_nonnegative breaks _)
        (fun key => expectedStop_le_one product breaks _) (unbounded start)
        (by
          have realPositive := (ENNReal.toReal_lt_toReal_iff
            (left := ENNReal.zero) (right := ENNReal.finite error) True.intro True.intro).mpr positive
          simpa only [ENNReal.toReal_zero, Probability.Real.Grind.zero_eq, Probability.Real.Grind.lt_eq] using realPositive)
      refine ⟨count, ?_⟩
      rw [survive_expectedStop product breaks]
      apply (ENNReal.ofReal_le_iff_le_toReal (upper := ENNReal.finite error) True.intro).mpr
      exact small

theorem weights_sum_one_of_divergent_expectedStop (product : Pi.IsProduct table laws)
    (breaks : Break space)
    (unbounded : ∀ start, ∀ bound : C, ∃ count,
      bound ≤ Exhaustion.total (fun key => expectedStop breaks laws (start + key)) count) :
    table.AEEq (fun point => ENNReal.tsum (weight breaks point)) (fun _ => ENNReal.one) :=
  weights_sum_one product breaks
    (exhausts_of_divergent_expectedStop product breaks unbounded 0 1 (Nat.zero_lt_one))

theorem exhausts_of_unbounded_expectedStop (product : Pi.IsProduct table laws)
    (breaks : Break space)
    (unbounded : ∀ bound : C, ∃ count, bound ≤ Exhaustion.total (expectedStop breaks laws) count) :
    Exhausts (stickMoment breaks laws) :=
  exhausts_of_divergent_expectedStop product breaks
    (Exhaustion.unbounded_tail (expectedStop_nonnegative breaks) unbounded)

theorem exhausts_of_harmonic_expectedStop (product : Pi.IsProduct table laws)
    (breaks : Break space) {scale : C} (positive : 0 < scale)
    (bounded : ∀ key, scale * Exhaustion.reciprocal key ≤ expectedStop breaks laws key) :
    Exhausts (stickMoment breaks laws) :=
  exhausts_of_unbounded_expectedStop product breaks
    (Exhaustion.unbounded_of_harmonic_lower positive bounded)

end Probability.Measure.Stick
