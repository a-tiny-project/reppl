module

public import Probability.Measure.Stick.Partition
public import Probability.Measure.Stick.PitmanYorExhaust

@[expose] public section


set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Exchangeable.PitmanYor
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

noncomputable def up (x : C) : Nat → C
  | 0 => 1
  | k + 1 => up x k * (x + (k : C))

theorem up_head (x : C) (k : Nat) : up x (k + 1) = x * up (x + 1) k := by
  induction k with
  | zero => simp only [up]; grind
  | succ k induction =>
      have : ((k + 1 : Nat) : C) = (k : C) + 1 := by grind
      rw [up, induction, up, this]
      grind

theorem rising_one (x : C) (n : Nat) : rising x 1 n = up (x + 1) n := by
  induction n with
  | zero => rfl
  | succ n induction =>
      have : ((n + 1 : Nat) : C) = (n : C) + 1 := by grind
      rw [rising, up, induction, this]
      grind

theorem rising_shift (x d : C) (k : Nat) : (x + d) * rising (x + d) d k = rising x d (k + 1) := by
  induction k with
  | zero =>
      have : ((0 + 1 : Nat) : C) = 1 := by grind
      simp only [rising, this]
      grind
  | succ k induction =>
      have first : ((k + 1 : Nat) : C) = (k : C) + 1 := by grind
      have second : ((k + 1 + 1 : Nat) : C) = (k : C) + 2 := by grind
      rw [rising, rising, ← induction, first, second]
      grind

theorem up_zero (x : C) : up x 0 = 1 := rfl

theorem blockFactor_one (d : C) : blockFactor d 1 = 1 := rfl

theorem blockFactor_succ (d : C) (n : Nat) :
    blockFactor d (n + 2) = blockFactor d (n + 1) * (((n + 1 : Nat) : C) - d) := by
  show rising (-d) 1 (n + 1) = rising (-d) 1 n * (((n + 1 : Nat) : C) - d)
  rw [rising]
  grind

theorem up_discount (d : C) (n : Nat) : up (1 - d) n = blockFactor d (n + 1) := by
  induction n with
  | zero => rfl
  | succ n induction =>
      rw [up, induction, blockFactor_succ]
      have : ((n + 1 : Nat) : C) = (n : C) + 1 := by grind
      rw [this]
      grind

theorem up_discount_succ (d : C) (n : Nat) :
    up (1 - d) (n + 1) = blockFactor d (n + 1) * (((n + 1 : Nat) : C) - d) := by
  rw [up_discount, blockFactor_succ]

noncomputable def blocks (d : C) : List Nat → C
  | [] => 1
  | size :: sizes => blockFactor d size * blocks d sizes

theorem blocks_perm (d : C) {left right : List Nat} (perm : left.Perm right) :
    blocks d left = blocks d right := by
  induction perm with
  | nil => rfl
  | cons _ _ induction => simp only [blocks, induction]
  | swap => simp only [blocks]; grind
  | trans _ _ first second => exact first.trans second

noncomputable def sizeEppf (p d : C) : List Nat → C
  | [] => 1
  | size :: sizes =>
      rising p d sizes.length / up (p + 1) (size + sizes.sum - 1) * blocks d (size :: sizes)

noncomputable def stickRatio (p d : C) (taken passed : Nat) : C :=
  up (1 - d) taken * up (p + d) passed / up (p + 1) (taken + passed)

noncomputable def pickTotal : List Nat → (Nat → List Nat → C) → C
  | [], _ => 0
  | size :: sizes, term => term size sizes + pickTotal sizes fun chosen rest => term chosen (size :: rest)

theorem pickTotal_congr {sizes : List Nat} {left right : Nat → List Nat → C}
    (same : ∀ chosen rest, (chosen :: rest).Perm sizes → left chosen rest = right chosen rest) :
    pickTotal sizes left = pickTotal sizes right := by
  induction sizes generalizing left right with
  | nil => rfl
  | cons size sizes induction =>
      simp only [pickTotal]
      rw [same size sizes (List.Perm.refl _)]
      congr 1
      apply induction
      intro chosen rest perm
      exact same chosen (size :: rest) ((List.Perm.swap _ _ _).trans (perm.cons _))

theorem pickTotal_linear (d factor : C) (sizes : List Nat) :
    pickTotal sizes (fun chosen _ => ((chosen : C) - d) * factor) =
      ((sizes.sum : C) - (sizes.length : C) * d) * factor := by
  induction sizes with
  | nil => simp only [pickTotal, List.sum_nil, List.length_nil]; grind
  | cons size sizes induction =>
      have first : ((size + sizes.sum : Nat) : C) = (size : C) + (sizes.sum : C) := by grind
      have second : ((sizes.length + 1 : Nat) : C) = (sizes.length : C) + 1 := by grind
      simp only [pickTotal, List.sum_cons, List.length_cons, induction, first, second]
      grind

theorem sum_pos_of_cons {size : Nat} {sizes : List Nat}
    (positive : ∀ n ∈ size :: sizes, 0 < n) : 0 < size :=
  positive size (List.mem_cons_self ..)

theorem length_le_sum {sizes : List Nat} (positive : ∀ n ∈ sizes, 0 < n) :
    sizes.length ≤ sizes.sum := by
  induction sizes with
  | nil => exact Nat.le_refl _
  | cons size sizes induction =>
      have := sum_pos_of_cons positive
      have rest := induction fun n held => positive n (List.mem_cons_of_mem _ held)
      simp only [List.length_cons, List.sum_cons]
      omega

private theorem pick_term {p d : C} (upNext : ∀ r, up (p + d + 1) r ≠ 0)
    {chosen : Nat} {rest sizes : List Nat} (perm : (chosen :: rest).Perm sizes)
    (positive : ∀ n ∈ sizes, 0 < n) :
    stickRatio p d chosen rest.sum * sizeEppf (p + d) d rest =
      ((chosen : C) - d) * (rising p d rest.length * blocks d sizes / up (p + 1) sizes.sum) := by
  have total : sizes.sum = chosen + rest.sum := by
    have := perm.sum_nat
    simpa only [List.sum_cons] using this.symm
  have chosenPositive : 0 < chosen := positive chosen (perm.subset (List.mem_cons_self ..))
  obtain ⟨previous, rfl⟩ : ∃ previous, chosen = previous + 1 := ⟨chosen - 1, by omega⟩
  rw [← blocks_perm d perm, total]
  have discount := up_discount_succ d previous
  cases rest with
  | nil =>
      simp only [sizeEppf, stickRatio, List.sum_nil, Nat.add_zero, up_zero, blocks, rising,
        List.length_nil]
      rw [discount]
      grind
  | cons next others =>
      have nextPositive : 0 < next + others.sum := by
        have := positive next (perm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        omega
      obtain ⟨gap, gapEq⟩ : ∃ gap, next + others.sum = gap + 1 :=
        ⟨next + others.sum - 1, by omega⟩
      have shift := rising_shift p d others.length
      have nz := upNext gap
      simp only [sizeEppf, stickRatio, List.sum_cons, List.length_cons, gapEq, Nat.add_sub_cancel,
        blocks]
      rw [up_head (p + d) gap, discount, ← shift]
      grind

theorem sizeEppf_step {p d : C} (upHere : ∀ r, up (p + 1) r ≠ 0)
    (upNext : ∀ r, up (p + d + 1) r ≠ 0) {sizes : List Nat} (nonempty : sizes ≠ [])
    (positive : ∀ n ∈ sizes, 0 < n) :
    sizeEppf p d sizes =
      stickRatio p d 0 sizes.sum * sizeEppf (p + d) d sizes +
        pickTotal sizes fun chosen rest =>
          stickRatio p d chosen rest.sum * sizeEppf (p + d) d rest := by
  obtain ⟨size, others, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have sizePositive := sum_pos_of_cons positive
  obtain ⟨gap, gapEq⟩ : ∃ gap, size + others.sum = gap + 1 :=
    ⟨size + others.sum - 1, by omega⟩
  have sumEq : (size :: others).sum = gap + 1 := by simpa only [List.sum_cons] using gapEq
  obtain ⟨factor, factorEq⟩ : ∃ factor : C, factor =
      rising p d others.length * blocks d (size :: others) / up (p + 1) (gap + 1) := ⟨_, rfl⟩
  have picks : (pickTotal (size :: others) fun chosen rest =>
      stickRatio p d chosen rest.sum * sizeEppf (p + d) d rest) =
      pickTotal (size :: others) fun chosen _ => ((chosen : C) - d) * factor := by
    apply pickTotal_congr
    intro chosen rest perm
    have shape := pick_term upNext perm positive
    have lengths : rest.length = others.length := by
      have := perm.length_eq
      simp only [List.length_cons] at this
      omega
    rw [shape, lengths, sumEq, factorEq]
  have shift := rising_shift p d others.length
  have stepFactor : rising p d (others.length + 1) = rising p d others.length *
      (p + ((others.length + 1 : Nat) : C) * d) := rfl
  have nz := upHere gap
  have nzNext := upNext gap
  have nz' := upHere (gap + 1)
  have sumCast : ((gap + 1 : Nat) : C) = (gap : C) + 1 := by grind
  have lengthCast : (((size :: others).length : Nat) : C) = ((others.length + 1 : Nat) : C) := rfl
  rw [picks, pickTotal_linear, sumEq, lengthCast, sumCast]
  simp only [sizeEppf, stickRatio, gapEq, Nat.add_sub_cancel, Nat.zero_add, up_zero]
  rw [up_head (p + d) gap]
  have top : up (p + 1) (gap + 1) = up (p + 1) gap * (p + 1 + (gap : C)) := rfl
  rw [factorEq]
  rw [top] at nz' ⊢
  have shifted : (p + d) * (rising (p + d) d others.length) =
      rising p d others.length * (p + ((others.length + 1 : Nat) : C) * d) := by
    rw [shift, stepFactor]
  grind



theorem up_risingFactorial (x : C) (n : Nat) : up x n = Probability.Analysis.risingFactorial x n := by
  induction n with
  | zero => exact Probability.Real.Grind.one_eq.symm
  | succ n induction =>
      rw [up, Probability.Analysis.risingFactorial, ← induction]
      exact mul_comm _ _

theorem up_positive {x : C} (positive : 0 < x) (n : Nat) : 0 < up x n := by
  rw [up_risingFactorial]
  rw [← Probability.Real.Grind.zero_eq] at positive ⊢
  exact Probability.Analysis.risingFactorial_positive positive n

private theorem nat_nonnegative (n : Nat) : (0 : C) ≤ (n : C) :=
  Lean.Grind.OrderedRing.natCast_nonneg

private theorem mul_nn {a b : C} (left : 0 ≤ a) (right : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg left right

private theorem mul_p {a b : C} (left : 0 < a) (right : 0 < b) : 0 < a * b :=
  Lean.Grind.OrderedRing.mul_pos left right

theorem eppf_here_positive {p d : C} (below : d < 1) (above : -d < p) : 0 < p + 1 := by
  grind

theorem eppf_rising_positive {p d : C} (nonnegative : 0 ≤ d) (above : -d < p)
    (n : Nat) : 0 < rising p d n := by
  induction n with
  | zero => show (0 : C) < 1; grind
  | succ n induction =>
      have term := mul_nn (nat_nonnegative n) nonnegative
      have cast : ((n + 1 : Nat) : C) = (n : C) + 1 := by grind
      exact mul_p induction (by rw [cast]; grind)

theorem blocks_positive {d : C} (below : d < 1) {sizes : List Nat}
    (positive : ∀ size ∈ sizes, 0 < size) : 0 < blocks d sizes := by
  induction sizes with
  | nil => show (0 : C) < 1; grind
  | cons size sizes induction =>
      have first := sum_pos_of_cons positive
      have eq : size = (size - 1) + 1 := by omega
      have block : 0 < blockFactor d size := by
        rw [eq, ← up_discount]
        exact up_positive (by grind) _
      exact mul_p block (induction fun n held => positive n (List.mem_cons_of_mem _ held))

theorem sizeEppf_positive {p d : C} (nonnegative : 0 ≤ d) (below : d < 1) (above : -d < p)
    {sizes : List Nat} (positive : ∀ size ∈ sizes, 0 < size) : 0 < sizeEppf p d sizes := by
  cases sizes with
  | nil => show (0 : C) < 1; grind
  | cons size sizes =>
      have first := eppf_rising_positive nonnegative above sizes.length
      have second := up_positive (eppf_here_positive below above) (size + sizes.sum - 1)
      have third := blocks_positive below positive
      have ratio : 0 < rising p d sizes.length / up (p + 1) (size + sizes.sum - 1) := by
        rw [← Probability.Real.Grind.zero_eq] at first second ⊢
        exact div_positive first second
      exact mul_p ratio third

theorem sizeEppf_succ_head {p d : C} (nonzero : ∀ n, up (p + 1) n ≠ 0)
    (size : Nat) (rest : List Nat) :
    sizeEppf p d ((size + 2) :: rest) =
      sizeEppf p d ((size + 1) :: rest) *
        (((size + 1 : Nat) : C) - d) / (p + ((size + 1 + rest.sum : Nat) : C)) := by
  have index : size + 2 + rest.sum - 1 = (size + 1 + rest.sum - 1) + 1 := by omega
  have cast : ((size + 1 + rest.sum - 1 : Nat) : C) + 1 =
      ((size + 1 + rest.sum : Nat) : C) := by
    have : size + 1 + rest.sum = (size + 1 + rest.sum - 1) + 1 := by omega
    rw [this]; grind
  have nz := nonzero (size + 1 + rest.sum - 1)
  simp only [sizeEppf, blocks, index, up, blockFactor_succ]
  grind

theorem sizeEppf_one_head {p d : C} (nonzero : ∀ n, up (p + 1) n ≠ 0)
    {size : Nat} {rest : List Nat} (positive : 0 < size) :
    sizeEppf p d (1 :: size :: rest) =
      sizeEppf p d (size :: rest) * (p + (((size :: rest).length : Nat) : C) * d) /
        (p + (((size :: rest).sum : Nat) : C)) := by
  have index : 1 + (size + rest.sum) - 1 = (size + rest.sum - 1) + 1 := by omega
  have cast : ((size + rest.sum - 1 : Nat) : C) + 1 = ((size + rest.sum : Nat) : C) := by
    have : size + rest.sum = (size + rest.sum - 1) + 1 := by omega
    rw [this]; grind
  have nz := nonzero (size + rest.sum - 1)
  simp only [sizeEppf, List.length_cons, List.sum_cons, blocks, blockFactor_one,
    rising, index, up]
  grind


private theorem mul_div_le_one {mass numerator denominator : C} (_massNonnegative : 0 ≤ mass)
    (massBounded : mass ≤ 1) (numeratorNonnegative : 0 ≤ numerator)
    (denominatorPositive : 0 < denominator) (numeratorBounded : numerator ≤ denominator) :
    mass * numerator / denominator ≤ 1 := by
  have inverseNonnegative : 0 ≤ denominator⁻¹ := by
    rw [← Probability.Real.Grind.zero_eq] at denominatorPositive ⊢
    exact inverse_nonnegative denominatorPositive.1
  have first := mul_nn (by show 0 ≤ 1 - mass; grind) numeratorNonnegative
  have second := mul_nn (by show 0 ≤ denominator - numerator; grind) inverseNonnegative
  have third := mul_nn (by show 0 ≤ numerator - mass * numerator; grind) inverseNonnegative
  grind

theorem sizeEppf_le_one {p d : C} (nonnegative : 0 ≤ d) (below : d < 1) (above : -d < p)
    {sizes : List Nat} (positive : ∀ size ∈ sizes, 0 < size) : sizeEppf p d sizes ≤ 1 := by
  have nonzero (n : Nat) : up (p + 1) n ≠ 0 := by
    have := up_positive (eppf_here_positive below above) n
    grind
  induction totalEq : sizes.sum using Nat.strongRecOn generalizing sizes with
  | ind total induction =>
      cases sizes with
      | nil => show (1 : C) ≤ 1; grind
      | cons size rest =>
          have sizePositive := sum_pos_of_cons positive
          have restPositive : ∀ size ∈ rest, 0 < size :=
            fun n held => positive n (List.mem_cons_of_mem _ held)
          cases size with
          | zero => omega
          | succ previous =>
              cases previous with
              | zero =>
                  cases rest with
                  | nil =>
                      show (1 : C) / up (p + 1) (1 + [].sum - 1) * blocks d [1] ≤ 1
                      simp only [List.sum_nil, Nat.add_zero, Nat.sub_self, up, blocks, blockFactor_one]
                      grind
                  | cons size rest =>
                      have smaller : (size :: rest).sum < total := by
                        simp only [List.sum_cons] at totalEq ⊢; omega
                      have bound := induction _ smaller restPositive rfl
                      have mass := sizeEppf_positive nonnegative below above restPositive
                      have first := restPositive size (List.mem_cons_self ..)
                      have lengthBound := length_le_sum restPositive
                      have lengthCast : (((size :: rest).length : Nat) : C) ≤
                          (((size :: rest).sum : Nat) : C) := by
                        exact (ofRat_le_iff _ _).mpr (by exact_mod_cast lengthBound)
                      have lengthPositive : (1 : C) ≤ (((size :: rest).length : Nat) : C) := by
                        simp only [List.length_cons]
                        have := nat_nonnegative rest.length
                        grind
                      have discountProduct := mul_nn
                        (show 0 ≤ (((size :: rest).length : Nat) : C) - 1 by grind) nonnegative
                      have gapProduct := mul_nn
                        (show 0 ≤ (((size :: rest).length : Nat) : C) by grind)
                        (show 0 ≤ 1 - d by grind)
                      rw [sizeEppf_one_head nonzero first]
                      apply mul_div_le_one (by grind) bound (by grind) (by grind) (by grind)
              | succ previous =>
                  have smaller : ((previous + 1) :: rest).sum < total := by
                    simp only [List.sum_cons] at totalEq ⊢; omega
                  have smallerPositive : ∀ n ∈ (previous + 1) :: rest, 0 < n := by
                    intro n member
                    rcases List.mem_cons.mp member with rfl | member
                    · omega
                    · exact restPositive n member
                  have bound := induction _ smaller smallerPositive rfl
                  have mass := sizeEppf_positive nonnegative below above smallerPositive
                  have sizeCast : (1 : C) ≤ ((previous + 1 : Nat) : C) := by
                    have := nat_nonnegative previous
                    grind
                  have restCast := nat_nonnegative rest.sum
                  have sumCast : ((previous + 1 + rest.sum : Nat) : C) =
                      ((previous + 1 : Nat) : C) + (rest.sum : C) := by grind
                  rw [sizeEppf_succ_head nonzero previous rest]
                  apply mul_div_le_one (by grind) bound (by grind) (by rw [sumCast]; grind)
                    (by rw [sumCast]; grind)


theorem stickRatio_positive {p d : C} (below : d < 1) (above : -d < p)
    (taken passed : Nat) : 0 < stickRatio p d taken passed := by
  have first := up_positive (x := 1 - d) (by grind) taken
  have second := up_positive (x := p + d) (by grind) passed
  have third := up_positive (eppf_here_positive below above) (taken + passed)
  have top := mul_p first second
  rw [← Probability.Real.Grind.zero_eq] at top third ⊢
  exact div_positive top third

theorem pickTotal_nonnegative {sizes : List Nat} {term : Nat → List Nat → C}
    (positive : ∀ chosen rest, (chosen :: rest).Perm sizes → 0 ≤ term chosen rest) :
    0 ≤ pickTotal sizes term := by
  induction sizes generalizing term with
  | nil => show (0 : C) ≤ 0; grind
  | cons size sizes induction =>
      have first := positive size sizes (List.Perm.refl _)
      have second := induction (term := fun chosen rest => term chosen (size :: rest))
        fun chosen rest perm => positive chosen (size :: rest)
          ((List.Perm.swap _ _ _).trans (perm.cons _))
      show 0 ≤ term size sizes + pickTotal sizes (fun chosen rest => term chosen (size :: rest))
      grind

private theorem nn_explicit {value : C} (nonnegative : 0 ≤ value) : le zero value := by
  rwa [Probability.Real.Grind.zero_eq]

private theorem ofReal_add_nn {left right : C} (first : 0 ≤ left) (second : 0 ≤ right) :
    ENNReal.ofReal (left + right) = ENNReal.add (ENNReal.ofReal left) (ENNReal.ofReal right) := by
  simpa only [Probability.Real.Grind.add_eq] using
    ENNReal.ofReal_add (nn_explicit first) (nn_explicit second)

private theorem ofReal_mul_nn {left right : C} (first : 0 ≤ left) (second : 0 ≤ right) :
    ENNReal.ofReal (left * right) = ENNReal.mul (ENNReal.ofReal left) (ENNReal.ofReal right) := by
  simpa only [Probability.Real.Grind.mul_eq] using
    Probability.Measure.Real.ofReal_mul (nn_explicit first) (nn_explicit second)

theorem ofReal_pickTotal {sizes : List Nat} {term : Nat → List Nat → C}
    (positive : ∀ chosen rest, (chosen :: rest).Perm sizes → 0 ≤ term chosen rest) :
    ENNReal.ofReal (pickTotal sizes term) =
      pickSum sizes (fun chosen rest => ENNReal.ofReal (term chosen rest)) := by
  induction sizes generalizing term with
  | nil => change ENNReal.ofReal (0 : C) = ENNReal.zero; rw [← Probability.Real.Grind.zero_eq]; exact ENNReal.ofReal_zero
  | cons size sizes induction =>
      have tail : ∀ chosen rest, (chosen :: rest).Perm sizes → 0 ≤ term chosen (size :: rest) :=
        fun chosen rest perm => positive chosen (size :: rest)
          ((List.Perm.swap _ _ _).trans (perm.cons _))
      change ENNReal.ofReal (term size sizes + pickTotal sizes _) = ENNReal.add _ _
      rw [ofReal_add_nn (positive size sizes (List.Perm.refl _)) (pickTotal_nonnegative tail), induction tail]

theorem sizeEppf_enn_step {p d : C} (nonnegative : 0 ≤ d) (below : d < 1) (above : -d < p)
    {sizes : List Nat} (nonempty : sizes ≠ []) (positive : ∀ size ∈ sizes, 0 < size) :
    ENNReal.ofReal (sizeEppf p d sizes) =
      ENNReal.add (ENNReal.mul (ENNReal.ofReal (stickRatio p d 0 sizes.sum))
        (ENNReal.ofReal (sizeEppf (p + d) d sizes)))
        (pickSum sizes fun chosen rest => ENNReal.mul
          (ENNReal.ofReal (stickRatio p d chosen rest.sum))
          (ENNReal.ofReal (sizeEppf (p + d) d rest))) := by
  have nextAbove : -d < p + d := by grind
  have nonzero (n : Nat) : up (p + 1) n ≠ 0 := by
    have := up_positive (eppf_here_positive below above) n; grind
  have nextNonzero (n : Nat) : up (p + d + 1) n ≠ 0 := by
    have := up_positive (eppf_here_positive below nextAbove) n; grind
  have first := stickRatio_positive below above 0 sizes.sum
  have second := sizeEppf_positive nonnegative below nextAbove positive
  have termPositive : ∀ chosen rest, (chosen :: rest).Perm sizes →
      0 ≤ stickRatio p d chosen rest.sum * sizeEppf (p + d) d rest := by
    intro chosen rest perm
    have first := stickRatio_positive below above chosen rest.sum
    have second := sizeEppf_positive nonnegative below nextAbove
      (fun n held => positive n (perm.subset (List.mem_cons_of_mem _ held)))
    exact (mul_p first second).1
  rw [sizeEppf_step nonzero nextNonzero nonempty positive,
    ofReal_add_nn (mul_p first second).1 (pickTotal_nonnegative termPositive),
    ofReal_mul_nn first.1 second.1, ofReal_pickTotal termPositive]
  congr 1
  apply pickSum_congr
  intro chosen rest perm
  exact ofReal_mul_nn (stickRatio_positive below above chosen rest.sum).1
    (sizeEppf_positive nonnegative below nextAbove
      (fun n held => positive n (perm.subset (List.mem_cons_of_mem _ held)))).1

noncomputable def pitmanYorCandidate (theta discount : C) (start : Nat) (sizes : List Nat) : ENNReal :=
  ENNReal.ofReal (sizeEppf (theta + (start : C) * discount) discount sizes)

theorem pitmanYorCandidate_empty (theta discount : C) (start : Nat) :
    pitmanYorCandidate theta discount start [] = ENNReal.one := by
  change ENNReal.ofReal (1 : C) = ENNReal.one
  rw [← Probability.Real.Grind.one_eq]
  exact ENNReal.ofReal_one

theorem pitmanYor_shift_admissible {theta discount : C} (nonnegative : 0 ≤ discount)
    (above : -discount < theta) (start : Nat) : -discount < theta + (start : C) * discount := by
  have := mul_nn (nat_nonnegative start) nonnegative
  grind

theorem stickMoment_pitmanYor_ratio {theta discount : C} (nonnegative : 0 ≤ discount)
    (below : discount < 1) (above : -discount < theta) (start taken passed : Nat) :
    stickMoment unitBreak (pitmanYorLaws theta discount) start taken passed =
      ENNReal.ofReal (stickRatio (theta + (start : C) * discount) discount taken passed) := by
  rw [stickMoment_pitmanYor (nn_explicit nonnegative)
    (by simpa only [Probability.Real.Grind.lt_eq, Probability.Real.Grind.one_eq] using below) above]
  simp only [stickRatio, up_risingFactorial]
  have first : theta + ((start + 1 : Nat) : C) * discount =
      theta + (start : C) * discount + discount := by grind
  have second : theta + 1 + (start : C) * discount =
      theta + (start : C) * discount + 1 := by grind
  rw [show add theta (mul (selection.ofRat ((start + 1 : Nat) : Rat)) discount) =
    theta + ((start + 1 : Nat) : C) * discount from rfl, first]
  rw [show add (add theta one) (mul (selection.ofRat (start : Rat)) discount) =
    theta + 1 + (start : C) * discount by rw [Probability.Real.Grind.one_eq]; rfl, second]
  simp only [Probability.Real.Grind.one_eq, Probability.Real.Grind.sub_eq,
    Probability.Real.Grind.mul_eq, Probability.Real.Grind.div_eq]


theorem pitmanYorCandidate_solves {theta discount : C} (nonnegative : 0 ≤ discount)
    (below : discount < 1) (above : -discount < theta) :
    Solves (stickMoment unitBreak (pitmanYorLaws theta discount))
      (pitmanYorCandidate theta discount) := by
  intro start sizes positive
  have shifted := pitmanYor_shift_admissible nonnegative above start
  have next : theta + ((start + 1 : Nat) : C) * discount =
      theta + (start : C) * discount + discount := by grind
  cases sizes with
  | nil =>
      simp only [pitmanYorCandidate_empty, List.sum_nil, pickSum, ENNReal.mul_one, ENNReal.add_zero]
      rw [stickMoment_pitmanYor_ratio nonnegative below above]
      have ratio : stickRatio (theta + (start : C) * discount) discount 0 0 = 1 := by
        simp only [stickRatio, up]
        grind
      rw [ratio, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]
  | cons size sizes =>
      simp only [stickMoment_pitmanYor_ratio nonnegative below above, pitmanYorCandidate, next]
      exact sizeEppf_enn_step nonnegative below shifted (by simp) positive

theorem pitmanYorCandidate_bounded {theta discount : C} (nonnegative : 0 ≤ discount)
    (below : discount < 1) (above : -discount < theta) (start : Nat) {sizes : List Nat}
    (positive : ∀ size ∈ sizes, 0 < size) :
    ENNReal.le (pitmanYorCandidate theta discount start sizes) ENNReal.one := by
  rw [pitmanYorCandidate, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_monotone
  rw [Probability.Real.Grind.one_eq, Probability.Real.Grind.le_eq]
  exact sizeEppf_le_one nonnegative below
    (pitmanYor_shift_admissible nonnegative above start) positive

theorem canonicalMass_pitmanYor {theta discount : C}
    {table : Probability.Measure.Measure (Probability.Measure.Space.pi fun _ : Nat => Probability.Measure.Real.borel)}
    (product : Probability.Measure.Pi.IsProduct table (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1) (above : -discount < theta)
    {seating : List Nat} (valid : Valid seating) :
    canonicalMass unitBreak table seating.length seating =
      ENNReal.ofReal (sizeEppf theta discount (blockSizes seating)) := by
  have result := canonicalMass_unique product unitBreak
    (exhausts_pitmanYor product (nn_explicit nonnegative)
      (by simpa only [Probability.Real.Grind.lt_eq, Probability.Real.Grind.one_eq] using below) above)
    (pitmanYorCandidate_solves nonnegative below above)
    (pitmanYorCandidate_empty theta discount)
    (fun start _ positive => pitmanYorCandidate_bounded nonnegative below above start positive) valid
  have zero : theta + ((0 : Nat) : C) * discount = theta := by grind
  simpa only [pitmanYorCandidate, zero] using result


private theorem count_sum_cons {keys : List Nat} (distinct : keys.Nodup) {head : Nat}
    (member : head ∈ keys) (seating : List Nat) :
    (keys.map (head :: seating).count).sum = (keys.map seating.count).sum + 1 := by
  induction keys with
  | nil => cases member
  | cons key keys induction =>
      obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
      by_cases same : head = key
      · subst key
        have unchanged : keys.map (head :: seating).count = keys.map seating.count := by
          apply List.map_congr_left
          intro key inside
          have different : head ≠ key := fun equal => absent (equal ▸ inside)
          simp only [List.count_cons, beq_iff_eq, different, ↓reduceIte, Nat.add_zero]
        simp only [List.map_cons, List.sum_cons, List.count_cons_self, unchanged]
        omega
      · have held : head ∈ keys := (List.mem_cons.mp member).resolve_left same
        change (head :: seating).count key + (keys.map (head :: seating).count).sum =
          seating.count key + (keys.map seating.count).sum + 1
        rw [induction nodup held]
        simp only [List.count_cons, beq_iff_eq, same, ↓reduceIte, Nat.add_zero]
        omega

private theorem count_sum_cover (keys : List Nat) (distinct : keys.Nodup) (seating : List Nat)
    (covered : ∀ label ∈ seating, label ∈ keys) : (keys.map seating.count).sum = seating.length := by
  induction seating with
  | nil =>
      have zero : ∀ keys : List Nat, (keys.map ([] : List Nat).count).sum = 0 := by
        intro keys
        induction keys with
        | nil => rfl
        | cons key keys induction => simpa only [List.map_cons, List.sum_cons, List.count_nil, Nat.zero_add] using induction
      exact zero keys
  | cons head seating induction =>
      rw [count_sum_cons distinct (covered head (List.mem_cons_self ..)),
        induction (fun label held => covered label (List.mem_cons_of_mem _ held))]
      rfl

theorem blockSizes_sum {seating : List Nat} (valid : Valid seating) :
    (blockSizes seating).sum = seating.length :=
  count_sum_cover _ List.nodup_range seating
    fun label held => List.mem_range.mpr (valid.label_lt label held)

private theorem blocks_map (d : C) (keys seating : List Nat) :
    blocks d (keys.map seating.count) = product keys (fun key => blockFactor d (seating.count key)) := by
  induction keys with
  | nil => rfl
  | cons key keys induction =>
      simp only [List.map_cons, blocks, product, List.foldr_cons] at induction ⊢
      rw [induction]

theorem sizeEppf_blockSizes (theta discount : C) {seating : List Nat} (valid : Valid seating) :
    sizeEppf theta discount (blockSizes seating) = eppf theta discount seating := by
  have blockEq : blocks discount (blockSizes seating) = blockProduct discount seating := by
    rw [blockSizes, blocks_map, blockProduct, firstUse_valid valid]
  have total := blockSizes_sum valid
  have lengthEq : (blockSizes seating).length = (firstUse seating).length := by
    simp only [blockSizes, List.length_map, List.length_range, firstUse_valid valid]
  by_cases empty : seating = []
  · subst seating
    show sizeEppf theta discount [] = eppf theta discount []
    simp only [sizeEppf, eppf, ↓reduceIte]
  · have nonempty : blockSizes seating ≠ [] := by
      intro nil
      rw [nil, List.sum_nil] at total
      exact empty (List.length_eq_zero_iff.mp total.symm)
    obtain ⟨size, sizes, shape⟩ := List.exists_cons_of_ne_nil nonempty
    rw [shape, List.length_cons] at lengthEq
    rw [shape, List.sum_cons] at total
    rw [shape] at blockEq
    simp only [shape, sizeEppf, eppf, empty, ↓reduceIte, ← lengthEq, Nat.add_sub_cancel,
      total, blockEq, rising_one]

theorem canonicalMass_pitmanYor_eppf {theta discount : C}
    {table : Probability.Measure.Measure (Probability.Measure.Space.pi fun _ : Nat => Probability.Measure.Real.borel)}
    (product : Probability.Measure.Pi.IsProduct table (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1) (above : -discount < theta)
    {seating : List Nat} (valid : Valid seating) :
    canonicalMass unitBreak table seating.length seating = ENNReal.ofReal (eppf theta discount seating) := by
  rw [canonicalMass_pitmanYor product nonnegative below above valid, sizeEppf_blockSizes _ _ valid]


theorem canonicalMass_pitmanYor_seatingMass {theta discount : C}
    {table : Probability.Measure.Measure (Probability.Measure.Space.pi fun _ : Nat => Probability.Measure.Real.borel)}
    (product : Probability.Measure.Pi.IsProduct table (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1) (above : -discount < theta)
    {seating : List Nat} (valid : Valid seating) :
    canonicalMass unitBreak table seating.length seating =
      ENNReal.ofReal (seatingMass theta discount seating) := by
  rw [seating_mass_eq_eppf (Or.inl ⟨nonnegative, below, above⟩) valid]
  exact canonicalMass_pitmanYor_eppf product nonnegative below above valid

end Probability.Measure.Stick
