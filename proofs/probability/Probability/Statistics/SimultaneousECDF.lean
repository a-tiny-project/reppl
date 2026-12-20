module

meta import Trust.Claim
public import Probability.Analysis.Count.Binomial
public import Probability.Measure.Configuration.Power
public import Probability.Measure.Kernel.Pi.Law
public import Probability.Discrete.NNRat.Real

set_option autoImplicit false

namespace Probability.Statistics.SimultaneousECDF

open Probability.Real Probability.Measure Probability.Discrete
open Probability.Analysis.Count.Binomial (choose choose_zero_right choose_succ_succ choose_of_lt choose_self)

public section

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
@[expose] def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumNat m f + f m

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Rat`. -/
@[expose] def sumRat (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | m + 1 => sumRat m f + f m

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `ENNReal`. -/
@[expose] noncomputable def sumENNReal (n : Nat) (f : Nat → ENNReal) : ENNReal :=
  match n with
  | 0 => ENNReal.zero
  | m + 1 => ENNReal.add (sumENNReal m f) (f m)

theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl

theorem sumNat_succ (n : Nat) (f : Nat → Nat) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h m (Nat.lt_succ_self m)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
      omega

theorem sumNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih, Nat.add_mul]

theorem sumNat_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih, Nat.mul_add]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
      rw [sumNat_succ, ih, Nat.succ_mul]

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ m ih =>
      rw [← Nat.add_assoc, sumNat_succ, sumNat_succ, ih, Nat.add_assoc]

theorem sumNat_split_le {n a : Nat} (h : a ≤ n) (f : Nat → Nat) :
    sumNat n f = sumNat a f + sumNat (n - a) (fun i => f (a + i)) := by
  have heq : a + (n - a) = n := by omega
  rw [← sumNat_split, heq]

theorem sumNat_zero_fn (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  rw [sumNat_const, Nat.mul_zero]

theorem sumNat_single {n idx : Nat} (h : idx < n) (val : Nat) :
    sumNat n (fun i => if i = idx then val else 0) = val := by
  induction n with
  | zero => omega
  | succ m ih =>
      rw [sumNat_succ]
      by_cases hm : m = idx
      · subst hm
        have restZero : sumNat m (fun i => if i = m then val else 0) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun i hi => by
            have hne : i ≠ m := Nat.ne_of_lt hi
            simp [hne]), sumNat_zero_fn]
        simp [restZero]
      · have hlt : idx < m := by omega
        simp [hm, ih hlt]

theorem sumRat_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumRat n f = sumRat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRat_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumRat n (fun i => f i * c) = sumRat n f * c := by
  induction n with
  | zero => simp [sumRat]
  | succ m ih =>
      simp only [sumRat]
      rw [ih, Rat.add_mul]

theorem sumRat_natCast (n : Nat) (f : Nat → Nat) :
    sumRat n (fun i => (f i : Rat)) = (sumNat n f : Rat) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumRat, sumNat]
      rw [ih, Rat.natCast_add]

theorem sumRat_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRat n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
      simp only [sumRat]
      exact Rat.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_nonneg (rat_pow_nonneg hx n) hx

theorem rat_pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_pos (rat_pow_pos hx n) hx

theorem rat_natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]

theorem rat_div_pow (a b : Rat) : ∀ n : Nat, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by
      rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
  | n + 1 => by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_div_pow a b n]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      grind

theorem rat_pow_add (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by
      rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, rat_pow_add a m n, Rat.mul_assoc]

/-- Exact rational binomial probability mass `C(n, k) p^k (1 - p)^(n - k)`. -/
@[expose] def binomPMF (n k : Nat) (p : Rat) : Rat :=
  if k ≤ n then
    (choose n k : Rat) * p ^ k * (1 - p) ^ (n - k)
  else 0

theorem binomPMF_nonneg (n k : Nat) {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomPMF n k p := by
  unfold binomPMF
  split
  · exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (rat_pow_nonneg hp0 k))
      (rat_pow_nonneg (by grind) (n - k))
  · exact Rat.le_refl

/-- Advance one row of Pascal's triangle. -/
@[expose] def nextPascalRow (row : Array Nat) : Array Nat :=
  (Array.range (row.size + 1)).map fun k =>
    if k == 0 then 1 else row.getD (k - 1) 0 + row.getD k 0

/-- Build Pascal's triangle rows `0` through `M`. -/
@[expose] def pascalTable (M : Nat) : Array (Array Nat) := Id.run do
  let mut table : Array (Array Nat) := Array.mkEmpty (M + 1)
  let mut row : Array Nat := #[1]
  table := table.push row
  for _ in [:M] do
    row := nextPascalRow row
    table := table.push row
  return table

/-- Pure recursive Pascal row matching `nextPascalRow`. -/
@[expose] def pascalRow : Nat → Array Nat
  | 0 => #[1]
  | n + 1 => nextPascalRow (pascalRow n)

theorem nextPascalRow_size (row : Array Nat) : (nextPascalRow row).size = row.size + 1 := by
  simp [nextPascalRow]

theorem pascalRow_size : ∀ n : Nat, (pascalRow n).size = n + 1
  | 0 => rfl
  | n + 1 => by
      simp [pascalRow, nextPascalRow_size, pascalRow_size n]

theorem array_getD_eq_if {α : Type} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = if h : i < a.size then a[i] else d := by
  simp [Array.getD]

theorem pascalRow_getD : ∀ (n k : Nat), (pascalRow n).getD k 0 = choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      simp [pascalRow, Array.getD, choose]
  | n + 1, k => by
      have hsize : (pascalRow n).size = n + 1 := pascalRow_size n
      rw [pascalRow, nextPascalRow, array_getD_eq_if]
      simp only [Array.size_map, Array.size_range, hsize]
      by_cases hk : k < n + 1 + 1
      · rw [dite_eq_left hk]
        simp only [Array.getElem_map, Array.getElem_range]
        cases k with
        | zero => simp [choose_zero_right]
        | succ k' =>
            simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
            rw [pascalRow_getD n k', pascalRow_getD n (k' + 1), choose_succ_succ]
      · rw [dite_eq_right hk]
        have hgt : n + 1 < k := by omega
        exact (choose_of_lt hgt).symm

/-- Exact rational binomial quantile `min { k ≤ M | CDF(M, i / K, k) ≥ q }` at
grid probability `i / K`, computed with exact `Nat` integer sums. -/
@[expose] def binomQuantileOnGrid (M i K : Nat) (q : Rat) : Nat := Id.run do
  if K == 0 then return 0
  if q ≤ 0 then return 0
  if 1 ≤ q then return M
  let row := pascalRow M
  let denom : Nat := K ^ M
  let targetNum : Nat := q.num.toNat
  let targetDen : Nat := q.den
  let rhs : Nat := targetNum * denom
  let mut running : Nat := 0
  for k in [:M + 1] do
    let term := row.getD k 0 * (i ^ k) * ((K - i) ^ (M - k))
    running := running + term
    if rhs ≤ running * targetDen then
      return k
  return M

/-- Exact rational binomial quantile `min { k ≤ M | CDF(M, p, k) ≥ q }` for
arbitrary rational `p ∈ [0, 1]`. -/
@[expose] def binomQuantile (M : Nat) (p q : Rat) : Nat := Id.run do
  if q ≤ 0 then return 0
  if 1 ≤ q then return M
  let row := pascalRow M
  let mut cdf : Rat := 0
  for k in [:M + 1] do
    let c := row.getD k 0
    cdf := cdf + (c : Rat) * p ^ k * (1 - p) ^ (M - k)
    if q ≤ cdf then
      return k
  return M

/-- Pointwise binomial bands `(lo_i, hi_i)` at level `gamma` across the `K - 1`
interior evaluation points `z_i = i / K` for `i = 1, ..., K - 1`
(Säilynoja et al. 2022). -/
@[expose] def pointwiseBands (gamma : Rat) (M K : Nat) : Array (Nat × Nat) :=
  if K ≤ 1 then #[]
  else
    let half := gamma / 2
    let upper := 1 - half
    (Array.range (K - 1)).map fun idx =>
      let i := idx + 1
      let lo := if gamma ≤ 0 then 0 else binomQuantileOnGrid M i K half
      let hi := if gamma ≤ 0 then M else binomQuantileOnGrid M i K upper
      (lo, hi)

/-- One exact rational Markov transition of the Säilynoja et al. (2022) Eqs. 20-23
simultaneous ECDF DP, moving from step `t` to `t + 1` with conditional success
probability `1 / (K - t)` and clipping to `[lo t, hi t]`. -/
@[expose] def stepMass (lo hi : Nat → Nat) (M K t : Nat) (prev : Nat → Rat) (s : Nat) : Rat :=
  if lo t ≤ s ∧ s ≤ hi t then
    let p : Rat := 1 / ((K - t : Nat) : Rat)
    sumRat (s + 1) fun j => prev j * binomPMF (M - j) (s - j) p
  else 0

/-- Exact rational DP mass vector `dpMass lo hi M K t j`, giving the probability
that the empirical cumulative counts stay inside `[lo i, hi i]` for all `i < t`
and equal `j` at step `t`. -/
@[expose] def dpMass (lo hi : Nat → Nat) (M K : Nat) : Nat → Nat → Rat
  | 0 => fun j => if j = 0 then 1 else 0
  | t + 1 => stepMass lo hi M K t (dpMass lo hi M K t)

/-- Exact probability that an empirical cumulative distribution of `M` uniform
ranks stays inside every calibration band `[lo_i, hi_i]` simultaneously across
all `K - 1` interior rank thresholds.

Computed in exact rational arithmetic via the Säilynoja et al. (2022) Eqs. 20-23
dynamic program (`dpMass`), avoiding floating-point and asymptotic
approximations. -/
@[expose] def coverage (lo hi : Nat → Nat) (M K : Nat) : Rat :=
  sumRat (M + 1) (dpMass lo hi M K (K - 1))

/-- Exact integer count DP corresponding to `dpMass` scaled by `K^M / (K - t)^(M - j)`. -/
@[expose] def countDP (lo hi : Nat → Nat) (M : Nat) : Nat → Nat → Nat
  | 0 => fun j => if j = 0 then 1 else 0
  | t + 1 => fun s =>
      if lo t ≤ s ∧ s ≤ hi t then
        sumNat (s + 1) fun j => countDP lo hi M t j * choose (M - j) (s - j)
      else 0

/-- Total number of rank tuples in `(Fin K)^M` staying inside every band. -/
@[expose] def validCount (lo hi : Nat → Nat) (M K : Nat) : Nat :=
  sumNat (M + 1) (countDP lo hi M (K - 1))

/-- Array-backed step of the integer count DP using precomputed Pascal rows. -/
@[expose] def countStepArray (pascal : Array (Array Nat)) (M lo hi : Nat)
    (prev : Array Nat) : Array Nat :=
  (Array.range (M + 1)).map fun s =>
    if lo ≤ s ∧ s ≤ hi then
      sumNat (s + 1) fun j => prev.getD j 0 * (pascal.getD (M - j) #[]).getD (s - j) 0
    else 0

/-- Pure recursive Pascal table matching `pascalRow`. -/
@[expose] def pascalArray (M : Nat) : Array (Array Nat) :=
  (Array.range (M + 1)).map pascalRow

/-- Lower band threshold read from an array of `(lo, hi)` pairs. -/
@[expose] def bandLower (bands : Array (Nat × Nat)) (t : Nat) : Nat :=
  (bands.getD t (0, 0)).1

/-- Upper band threshold read from an array of `(lo, hi)` pairs. -/
@[expose] def bandUpper (bands : Array (Nat × Nat)) (t : Nat) : Nat :=
  (bands.getD t (0, 0)).2

/-- Recursive array DP state for `t` steps, matching `countDP`. -/
@[expose] def countArrayDP (pascal : Array (Array Nat)) (bands : Array (Nat × Nat)) (M : Nat) :
    Nat → Array Nat
  | 0 => (Array.range (M + 1)).map fun j => if j == 0 then 1 else 0
  | t + 1 =>
      countStepArray pascal M (bandLower bands t) (bandUpper bands t)
        (countArrayDP pascal bands M t)

/-- Fast exact count of tuples inside `bands`, using precomputed Pascal rows and
exact `Nat` arithmetic with no intermediate rational GCDs. -/
@[expose] def validCountBands (bands : Array (Nat × Nat)) (M K : Nat) : Nat :=
  let final := countArrayDP (pascalArray M) bands M (K - 1)
  sumNat (M + 1) fun j => final.getD j 0

/-- Fast exact rational simultaneous coverage for an explicit band array. -/
@[expose] def coverageBands (bands : Array (Nat × Nat)) (M K : Nat) : Rat :=
  if K == 0 then 0
  else (validCountBands bands M K : Rat) / ((K : Rat) ^ M)

theorem countArrayDP_size (pascal : Array (Array Nat)) (bands : Array (Nat × Nat)) (M : Nat) :
    ∀ t : Nat, (countArrayDP pascal bands M t).size = M + 1
  | 0 => by simp [countArrayDP]
  | t + 1 => by simp [countArrayDP, countStepArray]

theorem pascalArray_getD (M n k : Nat) (hn : n ≤ M) :
    ((pascalArray M).getD n #[]).getD k 0 = choose n k := by
  have hlt : n < (pascalArray M).size := by
    simp [pascalArray]
    omega
  have hrow : (pascalArray M).getD n #[] = pascalRow n := by
    rw [array_getD_eq_if, dite_eq_left hlt]
    simp [pascalArray]
  rw [hrow]
  exact pascalRow_getD n k

theorem countArrayDP_getD (bands : Array (Nat × Nat)) (M : Nat) :
    ∀ (t s : Nat), s ≤ M →
      (countArrayDP (pascalArray M) bands M t).getD s 0 =
        countDP (bandLower bands) (bandUpper bands) M t s
  | 0, s, hs => by
      have hlt : s < (countArrayDP (pascalArray M) bands M 0).size := by
        rw [countArrayDP_size]; omega
      rw [array_getD_eq_if, dite_eq_left hlt]
      simp only [countArrayDP, Array.getElem_map, Array.getElem_range, countDP]
      by_cases h0 : s = 0 <;> simp [h0]
  | t + 1, s, hs => by
      have hlt : s < (countArrayDP (pascalArray M) bands M (t + 1)).size := by
        rw [countArrayDP_size]; omega
      rw [array_getD_eq_if, dite_eq_left hlt]
      simp only [countArrayDP, countStepArray, Array.getElem_map, Array.getElem_range, countDP]
      split
      · apply sumNat_congr
        intro j hj
        have hjM : j ≤ M := by omega
        rw [countArrayDP_getD bands M t j hjM, pascalArray_getD M (M - j) (s - j) (by omega)]
      · rfl

theorem validCountBands_eq_validCount (bands : Array (Nat × Nat)) (M K : Nat) :
    validCountBands bands M K = validCount (bandLower bands) (bandUpper bands) M K := by
  unfold validCountBands validCount
  apply sumNat_congr
  intro j hj
  exact countArrayDP_getD bands M (K - 1) j (by omega)

/-- Exact identity relating Säilynoja's rational binomial-transition DP to the
integer count DP scaled by `(K - t)^(M - j) / K^M`. -/
theorem dpMass_eq_countDP (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K) :
    ∀ (t : Nat), t < K → ∀ (j : Nat), j ≤ M →
      dpMass lo hi M K t j =
        (countDP lo hi M t j : Rat) * (((K - t : Nat) : Rat) ^ (M - j)) / ((K : Rat) ^ M)
  | 0, _, j, hj => by
      simp only [dpMass, countDP, Nat.sub_zero]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte, Nat.sub_zero]
        have hpos : (0 : Rat) < (K : Rat) ^ M := rat_pow_pos (Rat.natCast_pos.mpr hK) M
        have hne : ((K : Rat) ^ M) ≠ 0 := Rat.ne_of_gt hpos
        rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.div_def,
          Rat.mul_inv_cancel _ hne]
      · simp only [hj0, ↓reduceIte]
        rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.div_def, Rat.zero_mul]
  | t + 1, ht, s, hs => by
      simp only [dpMass, stepMass, countDP]
      split
      · have hKt_pos : (0 : Rat) < ((K - t : Nat) : Rat) :=
          Rat.natCast_pos.mpr (by omega)
        have hKt_ne : ((K - t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hKt_pos
        have hone_sub : (1 : Rat) - 1 / ((K - t : Nat) : Rat) =
            ((K - (t + 1) : Nat) : Rat) / ((K - t : Nat) : Rat) := by
          have hcast : ((K - t : Nat) : Rat) = ((K - (t + 1) : Nat) : Rat) + 1 := by
            have hnat : K - t = (K - (t + 1)) + 1 := by omega
            rw [hnat, Rat.natCast_add]
            rfl
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
          calc
            (1 : Rat) - ((K - t : Nat) : Rat)⁻¹
                = ((K - t : Nat) : Rat) * ((K - t : Nat) : Rat)⁻¹ - ((K - t : Nat) : Rat)⁻¹ := by
                    rw [Rat.mul_inv_cancel _ hKt_ne]
            _ = (((K - t : Nat) : Rat) - 1) * ((K - t : Nat) : Rat)⁻¹ := by grind
            _ = ((K - (t + 1) : Nat) : Rat) * ((K - t : Nat) : Rat)⁻¹ := by
                    rw [hcast]; grind
        have hterm : ∀ j, j < s + 1 →
            dpMass lo hi M K t j * binomPMF (M - j) (s - j) (1 / ((K - t : Nat) : Rat)) =
              ((countDP lo hi M t j * choose (M - j) (s - j) : Nat) : Rat) *
                ((((K - (t + 1) : Nat) : Rat) ^ (M - s)) / ((K : Rat) ^ M)) := by
          intro j hj
          have hjM : j ≤ M := by omega
          have hsub : s - j ≤ M - j := by omega
          have hrem : M - j - (s - j) = M - s := by omega
          have hexp : s - j + (M - s) = M - j := by omega
          rw [dpMass_eq_countDP lo hi M K hK t (by omega) j hjM]
          unfold binomPMF
          rw [ite_eq_left hsub, hrem, hone_sub, rat_div_pow, rat_div_pow]
          have hone_pow : (1 : Rat) ^ (s - j) = 1 := by
            induction (s - j) with
            | zero => rfl
            | succ k ih => rw [Rat.pow_succ, ih, Rat.mul_one]
          rw [hone_pow, Rat.natCast_mul]
          have hpow_split : ((K - t : Nat) : Rat) ^ (M - j) =
              ((K - t : Nat) : Rat) ^ (s - j) * ((K - t : Nat) : Rat) ^ (M - s) := by
            rw [← rat_pow_add, hexp]
          have hne1 : ((K - t : Nat) : Rat) ^ (s - j) ≠ 0 :=
            Rat.ne_of_gt (rat_pow_pos hKt_pos (s - j))
          have hne2 : ((K - t : Nat) : Rat) ^ (M - s) ≠ 0 :=
            Rat.ne_of_gt (rat_pow_pos hKt_pos (M - s))
          rw [hpow_split]
          have hinv1 := Rat.mul_inv_cancel _ hne1
          have hinv2 := Rat.mul_inv_cancel _ hne2
          have hcancel :
              (((K - t : Nat) : Rat) ^ (s - j) * ((K - t : Nat) : Rat) ^ (M - s)) *
                ((1 / (((K - t : Nat) : Rat) ^ (s - j))) *
                  ((((K - (t + 1) : Nat) : Rat) ^ (M - s)) / (((K - t : Nat) : Rat) ^ (M - s)))) =
              ((K - (t + 1) : Nat) : Rat) ^ (M - s) := by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]
            have hstep :
                (((K - t : Nat) : Rat) ^ (s - j) * ((K - t : Nat) : Rat) ^ (M - s)) *
                  ((((K - t : Nat) : Rat) ^ (s - j))⁻¹ *
                    (((K - (t + 1) : Nat) : Rat) ^ (M - s) * (((K - t : Nat) : Rat) ^ (M - s))⁻¹)) =
                ((((K - t : Nat) : Rat) ^ (s - j) * (((K - t : Nat) : Rat) ^ (s - j))⁻¹) *
                  (((K - t : Nat) : Rat) ^ (M - s) * (((K - t : Nat) : Rat) ^ (M - s))⁻¹)) *
                  ((K - (t + 1) : Nat) : Rat) ^ (M - s) := by
              grind
            rw [hstep, hinv1, hinv2, Rat.one_mul, Rat.one_mul]
          calc
            (countDP lo hi M t j : Rat) *
                (((K - t : Nat) : Rat) ^ (s - j) * ((K - t : Nat) : Rat) ^ (M - s)) /
                ((K : Rat) ^ M) *
                ((choose (M - j) (s - j) : Rat) * (1 / ((K - t : Nat) : Rat) ^ (s - j)) *
                  (((K - (t + 1) : Nat) : Rat) ^ (M - s) / ((K - t : Nat) : Rat) ^ (M - s)))
                = ((countDP lo hi M t j : Rat) * (choose (M - j) (s - j) : Rat)) *
                  ((((K - t : Nat) : Rat) ^ (s - j) * ((K - t : Nat) : Rat) ^ (M - s)) *
                    ((1 / ((K - t : Nat) : Rat) ^ (s - j)) *
                      (((K - (t + 1) : Nat) : Rat) ^ (M - s) / ((K - t : Nat) : Rat) ^ (M - s)))) /
                  ((K : Rat) ^ M) := by
                    rw [Rat.div_def, Rat.div_def]
                    grind
            _ = ((countDP lo hi M t j : Rat) * (choose (M - j) (s - j) : Rat)) *
                  ((((K - (t + 1) : Nat) : Rat) ^ (M - s)) / ((K : Rat) ^ M)) := by
                    rw [hcancel, Rat.div_def, Rat.div_def, Rat.mul_assoc]
        rw [sumRat_congr hterm, sumRat_mul_right, sumRat_natCast, Rat.div_def, Rat.div_def,
          Rat.mul_assoc]
      · rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.div_def, Rat.zero_mul]

/-- Exact rational DP coverage equals `validCount / K^M`. -/
@[trust_claim]
theorem coverage_eq_validCount (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K) :
    coverage lo hi M K = (validCount lo hi M K : Rat) / ((K : Rat) ^ M) := by
  unfold coverage validCount
  have hterm : ∀ j, j < M + 1 →
      dpMass lo hi M K (K - 1) j = (countDP lo hi M (K - 1) j : Rat) * (1 / ((K : Rat) ^ M)) := by
    intro j hj
    rw [dpMass_eq_countDP lo hi M K hK (K - 1) (by omega) j (by omega)]
    have hrem : K - (K - 1) = 1 := by omega
    rw [hrem]
    have hone : (((1 : Nat) : Rat) ^ (M - j)) = 1 := by
      change (1 : Rat) ^ (M - j) = 1
      induction (M - j) with
      | zero => rfl
      | succ k ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [hone, Rat.mul_one, Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [sumRat_congr hterm, sumRat_mul_right, sumRat_natCast, Rat.div_def, Rat.div_def, Rat.one_mul]

/-- The fast array-backed DP agrees exactly with the specification DP. -/
@[trust_claim]
theorem coverageBands_eq_coverage (bands : Array (Nat × Nat)) (M K : Nat) (hK : 0 < K) :
    coverageBands bands M K = coverage (bandLower bands) (bandUpper bands) M K := by
  unfold coverageBands
  have hne : (K == 0) = false := by
    simp [Nat.ne_of_gt hK]
  rw [hne, ite_eq_right (by decide), validCountBands_eq_validCount, coverage_eq_validCount _ _ M K hK]

theorem coverage_nonneg (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K) :
    0 ≤ coverage lo hi M K := by
  rw [coverage_eq_validCount lo hi M K hK]
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M)))

theorem coverageBands_nonneg (bands : Array (Nat × Nat)) (M K : Nat) :
    0 ≤ coverageBands bands M K := by
  by_cases hK : 0 < K
  · rw [coverageBands_eq_coverage bands M K hK]
    exact coverage_nonneg _ _ M K hK
  · have h0 : K = 0 := by omega
    subst h0
    simp [coverageBands]

/-- Packaged output of calibrating a simultaneous ECDF uniformity envelope for
Simulation-Based Calibration (SBC) at target false-alarm rate `alpha`, holding
the adjusted pointwise level `gamma`, the integer count bands, their exact
simultaneous coverage probability, and a boolean certification flag. -/
structure CalibrationResult where
  alpha : Rat
  gamma : Rat
  bands : Array (Nat × Nat)
  coverage : Rat
  certified : Bool
  deriving Repr, DecidableEq

/-- Finds the tightest simultaneous binomial envelope around a uniform ECDF so
that a well-calibrated posterior sampler stays inside all `K - 1` bands at once
with probability at least `1 - alpha` (controlling the global false-positive
rate of an SBC rank-ECDF plot).

Calibrates the pointwise binomial quantile level `gamma ≤ alpha` by exact
rational bisection over `M` independent replications and `K` rank bins
(Säilynoja et al. 2022). -/
@[expose] def calibrateGamma (alpha : Rat) (M K : Nat) (steps : Nat := 20) : CalibrationResult := Id.run do
  if K ≤ 1 then
    return { alpha, gamma := alpha, bands := #[], coverage := 1, certified := 0 ≤ alpha }
  let target : Rat := 1 - alpha
  let mut low : Rat := 0
  let mut high : Rat := alpha
  for _ in [:steps] do
    let mid := (low + high) / 2
    let b := pointwiseBands mid M K
    if target ≤ coverageBands b M K then
      low := mid
    else
      high := mid
  let finalBands := pointwiseBands low M K
  let cov := coverageBands finalBands M K
  return { alpha, gamma := low, bands := finalBands, coverage := cov, certified := decide (target ≤ cov) }

/-- Cumulative counts `C_i = #{r ∈ ranks | r < i}` at the `K - 1` interior
evaluation points `i = 1, ..., K - 1`. -/
@[expose] def empiricalCounts (ranks : Array Nat) (K : Nat) : Array Nat := Id.run do
  if K ≤ 1 then return #[]
  let mut cellCounts : Array Nat := Array.replicate K 0
  for r in ranks do
    if r < K then
      cellCounts := cellCounts.modify r (· + 1)
  let mut cumulative : Array Nat := Array.mkEmpty (K - 1)
  let mut running : Nat := 0
  for i in [:K - 1] do
    running := running + cellCounts.getD i 0
    cumulative := cumulative.push running
  return cumulative

/-- Tests whether an empirical rank distribution passes a simultaneous ECDF
calibration check, returning `true` when the cumulative rank count stays inside
`[lo_i, hi_i]` at every interior threshold. -/
@[expose] def insideBands (ranks : Array Nat) (K : Nat) (bands : Array (Nat × Nat)) : Bool := Id.run do
  let counts := empiricalCounts ranks K
  for idx in [:counts.size] do
    let c := counts.getD idx 0
    let (lo, hi) := bands.getD idx (0, ranks.size)
    if c < lo || hi < c then
      return false
  return true

/-- Number of elements in `xs` strictly below `c`. -/
@[expose] def countLt {K : Nat} (c : Nat) (xs : List (Fin K)) : Nat :=
  (xs.filter fun x => decide (x.val < c)).length

/-- Number of elements in `xs` equal to `c`. -/
@[expose] def countEq {K : Nat} (c : Nat) (xs : List (Fin K)) : Nat :=
  (xs.filter fun x => decide (x.val = c)).length

/-- Cell count vector `[countEq 0 xs, ..., countEq (t - 1) xs]`. -/
@[expose] def cellCounts {K : Nat} (t : Nat) (xs : List (Fin K)) : List Nat :=
  (List.range t).map fun c => countEq c xs

/-- Whether `xs` stays inside `[lo i, hi i]` for every interior step `i < t`. -/
@[expose] def inBandPrefix {K : Nat} (lo hi : Nat → Nat) : Nat → List (Fin K) → Bool
  | 0, _ => true
  | t + 1, xs =>
      inBandPrefix lo hi t xs && decide (lo t ≤ countLt (t + 1) xs ∧ countLt (t + 1) xs ≤ hi t)

/-- Whether `xs` stays inside every interior band `[lo i, hi i]` for `i < K - 1`. -/
@[expose] def inBand {K : Nat} (lo hi : Nat → Nat) (xs : List (Fin K)) : Bool :=
  inBandPrefix lo hi (K - 1) xs

/-- Multinomial coefficient `M! / (n_0! ... n_{t-1}! (M - ∑ n_i)!)`, zero if `∑ n_i > M`. -/
@[expose] def multiCoeff : Nat → List Nat → Nat
  | _, [] => 1
  | M, n :: ns => choose M n * multiCoeff (M - n) ns

/-- Decrement entry `idx` of a natural-number list by one. -/
@[expose] def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | n :: ns, 0 => (n - 1) :: ns
  | n :: ns, idx + 1 => n :: decAt ns idx

/-- Sum of entries in a list of natural numbers. -/
@[expose] def listSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + listSum ns

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem multiCoeff_of_gt : ∀ {M : Nat} {ns : List Nat}, M < listSum ns → multiCoeff M ns = 0
  | _, [], h => by simp [listSum] at h
  | M, n :: ns, h => by
      simp only [multiCoeff, listSum] at h ⊢
      by_cases hle : n ≤ M
      · have hrest : M - n < listSum ns := by omega
        rw [multiCoeff_of_gt hrest, Nat.mul_zero]
      · have hlt : M < n := by omega
        rw [choose_of_lt hlt, Nat.zero_mul]

theorem multiCoeff_zero_of_sum_zero : ∀ {ns : List Nat}, listSum ns = 0 → multiCoeff 0 ns = 1
  | [], _ => rfl
  | n :: ns, h => by
      simp only [listSum] at h
      have hn : n = 0 := by omega
      have hns : listSum ns = 0 := by omega
      subst hn
      simp [multiCoeff, choose_zero_right, multiCoeff_zero_of_sum_zero hns]

theorem multiCoeff_append_singleton : ∀ (M : Nat) (ns : List Nat) (k : Nat),
    multiCoeff M (ns ++ [k]) = multiCoeff M ns * choose (M - listSum ns) k
  | M, [], k => by
      simp [multiCoeff, listSum]
  | M, n :: ns, k => by
      simp only [List.cons_append, multiCoeff, listSum]
      rw [multiCoeff_append_singleton (M - n) ns k, Nat.sub_sub, Nat.mul_assoc]

theorem listSum_decAt : ∀ (ns : List Nat) (idx : Nat),
    idx < ns.length → 0 < ns.getD idx 0 → listSum (decAt ns idx) + 1 = listSum ns
  | [], _, h, _ => by simp at h
  | n :: ns, 0, _, hpos => by
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hpos
      simp only [decAt, listSum]
      omega
  | n :: ns, idx + 1, h, hpos => by
      simp only [List.length_cons] at h
      simp only [List.getD, List.getElem?_cons_succ] at hpos
      have ih := listSum_decAt ns idx (by omega) hpos
      simp only [decAt, listSum]
      omega

theorem decAt_length : ∀ (ns : List Nat) (idx : Nat), (decAt ns idx).length = ns.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ns, idx + 1 => by simp [decAt, decAt_length ns idx]

/-- Pascal's identity for multinomial coefficients. -/
theorem multiCoeff_succ : ∀ (M : Nat) (ns : List Nat),
    multiCoeff (M + 1) ns =
      multiCoeff M ns +
        sumNat ns.length fun idx =>
          if 0 < ns.getD idx 0 then multiCoeff M (decAt ns idx) else 0
  | M, [] => by simp [multiCoeff, sumNat]
  | M, 0 :: ns => by
      simp only [multiCoeff, choose_zero_right, Nat.sub_zero, Nat.one_mul, List.length_cons]
      have hsplit :
          sumNat (ns.length + 1) (fun idx =>
            if 0 < (0 :: ns).getD idx 0 then multiCoeff M (decAt (0 :: ns) idx) else 0) =
          sumNat ns.length (fun idx =>
            if 0 < ns.getD idx 0 then multiCoeff M (decAt ns idx) else 0) := by
        rw [show ns.length + 1 = 1 + ns.length by omega, sumNat_split]
        simp only [sumNat, List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.lt_irrefl,
          ↓reduceIte, Nat.zero_add]
        apply sumNat_congr
        intro idx _
        rw [show 1 + idx = idx + 1 by omega]
        by_cases h0 : 0 < ns[idx]?.getD 0 <;> simp [h0, decAt, multiCoeff, choose_zero_right]
      rw [hsplit, multiCoeff_succ M ns]
  | M, (n + 1) :: ns => by
      simp only [multiCoeff, choose_succ_succ, Nat.succ_sub_succ, List.length_cons]
      have hsplit :
          sumNat (ns.length + 1) (fun idx =>
            if 0 < ((n + 1) :: ns).getD idx 0 then
              multiCoeff M (decAt ((n + 1) :: ns) idx) else 0) =
          choose M n * multiCoeff (M - n) ns +
          sumNat ns.length (fun idx =>
            if 0 < ns.getD idx 0 then
              choose M (n + 1) * multiCoeff (M - (n + 1)) (decAt ns idx) else 0) := by
        rw [show ns.length + 1 = 1 + ns.length by omega, sumNat_split]
        simp only [sumNat, List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.succ_pos,
          ↓reduceIte, Nat.zero_add, decAt, Nat.add_sub_cancel, multiCoeff]
        congr 1
        apply sumNat_congr
        intro idx _
        rw [show 1 + idx = idx + 1 by omega]
        by_cases h0 : 0 < ns[idx]?.getD 0 <;> simp [h0, decAt, multiCoeff]
      rw [hsplit]
      by_cases hle : n + 1 ≤ M
      · have hstep : M - n = (M - (n + 1)) + 1 := by omega
        have hcongr :
            choose M (n + 1) * (sumNat ns.length fun idx =>
              if 0 < ns.getD idx 0 then multiCoeff (M - (n + 1)) (decAt ns idx) else 0) =
            sumNat ns.length fun idx =>
              if 0 < ns.getD idx 0 then
                choose M (n + 1) * multiCoeff (M - (n + 1)) (decAt ns idx) else 0 := by
          rw [← sumNat_mul_left]
          apply sumNat_congr
          intro idx _
          split <;> simp
        calc
          (choose M n + choose M (n + 1)) * multiCoeff (M - n) ns
              = choose M n * multiCoeff (M - n) ns +
                choose M (n + 1) * multiCoeff ((M - (n + 1)) + 1) ns := by
                  rw [Nat.add_mul, hstep]
          _ = choose M n * multiCoeff (M - n) ns +
                (choose M (n + 1) * multiCoeff (M - (n + 1)) ns +
                  choose M (n + 1) * (sumNat ns.length fun idx =>
                    if 0 < ns.getD idx 0 then multiCoeff (M - (n + 1)) (decAt ns idx) else 0)) := by
                  rw [multiCoeff_succ (M - (n + 1)) ns, Nat.mul_add]
          _ = choose M (n + 1) * multiCoeff (M - (n + 1)) ns +
                (choose M n * multiCoeff (M - n) ns +
                  sumNat ns.length fun idx =>
                    if 0 < ns.getD idx 0 then
                      choose M (n + 1) * multiCoeff (M - (n + 1)) (decAt ns idx) else 0) := by
                  rw [hcongr]
                  omega
      · have hlt : M < n + 1 := by omega
        rw [choose_of_lt hlt, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        have hzero :
            sumNat ns.length (fun idx =>
              if 0 < ns.getD idx 0 then 0 * multiCoeff (M - (n + 1)) (decAt ns idx) else 0) = 0 := by
          rw [sumNat_congr (g := fun _ => 0) (fun idx _ => by split <;> simp), sumNat_zero_fn]
        rw [hzero, Nat.add_zero]

/-- Exact count of length-`M` tuples in `(Fin K)^M` satisfying `pred`. -/
@[expose] def countTuples : (M K : Nat) → (List (Fin K) → Bool) → Nat
  | 0, _, pred => if pred [] then 1 else 0
  | M + 1, K, pred =>
      sumNat K fun c =>
        if h : c < K then countTuples M K (fun xs => pred (⟨c, h⟩ :: xs)) else 0

theorem countTuples_congr {M K : Nat} {p q : List (Fin K) → Bool}
    (h : ∀ xs : List (Fin K), xs.length = M → p xs = q xs) :
    countTuples M K p = countTuples M K q := by
  induction M generalizing p q with
  | zero =>
      simp only [countTuples, h [] rfl]
  | succ M ih =>
      simp only [countTuples]
      apply sumNat_congr
      intro c hc
      rw [dite_eq_left hc, dite_eq_left hc]
      exact ih (fun xs hlen => h _ (by simp [hlen]))

theorem countTuples_false (M K : Nat) : countTuples M K (fun _ => false) = 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
      simp only [countTuples]
      rw [sumNat_congr (g := fun _ => 0) (fun c hc => by rw [dite_eq_left hc]; exact ih),
        sumNat_zero_fn]

theorem countTuples_add_disjoint {M K : Nat} (p q : List (Fin K) → Bool)
    (hdisj : ∀ xs : List (Fin K), xs.length = M → ¬(p xs = true ∧ q xs = true)) :
    countTuples M K (fun xs => p xs || q xs) = countTuples M K p + countTuples M K q := by
  induction M generalizing p q with
  | zero =>
      have hd := hdisj [] rfl
      cases hp : p [] <;> cases hq : q [] <;> simp_all [countTuples]
  | succ M ih =>
      simp only [countTuples]
      rw [← sumNat_add]
      apply sumNat_congr
      intro c hc
      rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc]
      exact ih _ _ (fun xs hlen => hdisj _ (by simp [hlen]))

/-- Whether `xs` has exact cell counts `ns` on cells `0, ..., ns.length - 1`. -/
@[expose] def hasCellCounts {K : Nat} (ns : List Nat) (xs : List (Fin K)) : Bool :=
  decide (cellCounts ns.length xs = ns)

theorem countEq_cons {K : Nat} (c : Nat) (x : Fin K) (xs : List (Fin K)) :
    countEq c (x :: xs) = countEq c xs + if x.val = c then 1 else 0 := by
  unfold countEq
  by_cases h : x.val = c <;> simp [h]

theorem cellCounts_nil {K : Nat} : ∀ t : Nat, cellCounts t ([] : List (Fin K)) = List.replicate t 0
  | 0 => rfl
  | t + 1 => by
      have htail : cellCounts t ([] : List (Fin K)) = List.replicate t 0 := cellCounts_nil t
      unfold cellCounts at htail ⊢
      rw [List.range_succ, List.map_append, htail, List.map_cons, List.map_nil, List.replicate_succ']
      rfl

theorem listSum_replicate_zero : ∀ t : Nat, listSum (List.replicate t 0) = 0
  | 0 => rfl
  | t + 1 => by simp [List.replicate_succ, listSum, listSum_replicate_zero t]

theorem eq_replicate_zero_of_listSum_zero :
    ∀ (ns : List Nat), listSum ns = 0 → ns = List.replicate ns.length 0
  | [], _ => rfl
  | n :: ns, h => by
      simp only [listSum] at h
      have hn : n = 0 := by omega
      have hns : listSum ns = 0 := by omega
      subst hn
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (0 :: ·) (eq_replicate_zero_of_listSum_zero ns hns)

theorem cellCounts_length {K : Nat} (t : Nat) (xs : List (Fin K)) :
    (cellCounts t xs).length = t := by
  simp [cellCounts]

theorem list_eq_iff_getElem? {α : Type} (xs ys : List α) :
    xs = ys ↔ xs.length = ys.length ∧ ∀ i, i < xs.length → xs[i]? = ys[i]? := by
  constructor
  · intro h; subst h; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hlen, hget⟩
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons x xs ih =>
        cases ys with
        | nil => simp at hlen
        | cons y ys =>
            have h0 := hget 0 (by simp)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
            subst h0
            congr 1
            apply ih ys (by simpa using hlen)
            intro i hi
            exact hget (i + 1) (by simp; omega)

theorem decAt_getElem? : ∀ (ns : List Nat) (idx i : Nat),
    (decAt ns idx)[i]? =
      if i = idx then ns[i]?.map (· - 1) else ns[i]?
  | [], _, _ => by simp [decAt]
  | n :: ns, 0, 0 => by simp [decAt]
  | n :: ns, 0, i + 1 => by simp [decAt]
  | n :: ns, idx + 1, 0 => by simp [decAt]
  | n :: ns, idx + 1, i + 1 => by
      simp only [decAt, List.getElem?_cons_succ, decAt_getElem? ns idx i]
      by_cases h : i = idx <;> simp [h]

theorem cellCounts_cons_eq_iff_ge {K : Nat} {t : Nat} {x : Fin K} {xs : List (Fin K)}
    {ns : List Nat} (hge : t ≤ x.val) (hlen : ns.length = t) :
    cellCounts t (x :: xs) = ns ↔ cellCounts t xs = ns := by
  have heq : cellCounts t (x :: xs) = cellCounts t xs := by
    unfold cellCounts
    apply List.map_congr_left
    intro c hc
    have hlt : c < t := List.mem_range.mp hc
    rw [countEq_cons]
    have hne : x.val ≠ c := by omega
    simp [hne]
  rw [heq]

theorem cellCounts_cons_eq_iff_lt {K : Nat} {t : Nat} {x : Fin K} {xs : List (Fin K)}
    {ns : List Nat} (hlt : x.val < t) (hlen : ns.length = t) :
    cellCounts t (x :: xs) = ns ↔ 0 < ns.getD x.val 0 ∧ cellCounts t xs = decAt ns x.val := by
  have hlen1 : (cellCounts t (x :: xs)).length = ns.length := by rw [cellCounts_length, hlen]
  have hlen2 : (cellCounts t xs).length = (decAt ns x.val).length := by
    rw [cellCounts_length, decAt_length, hlen]
  constructor
  · intro heq
    have hgetx : (cellCounts t (x :: xs))[x.val]? = ns[x.val]? := congrArg (·[x.val]?) heq
    have hcx : (cellCounts t (x :: xs))[x.val]? = some (countEq x.val xs + 1) := by
      simp [cellCounts, hlt, countEq_cons]
    rw [hcx] at hgetx
    have hpos : 0 < ns.getD x.val 0 := by
      rw [List.getD, ← hgetx]
      simp
    refine ⟨hpos, (list_eq_iff_getElem? _ _).mpr ⟨hlen2, fun i hi => ?_⟩⟩
    have hit : i < t := by rw [cellCounts_length] at hi; exact hi
    have hgi := congrArg (·[i]?) heq
    rw [decAt_getElem?, ← hgi]
    simp only [cellCounts, List.getElem?_map, List.getElem?_range hit, Option.map_some,
      countEq_cons]
    by_cases hix : i = x.val
    · subst hix; simp
    · have hne : x.val ≠ i := fun e => hix e.symm
      simp [hix, hne]
  · rintro ⟨hpos, hdec⟩
    refine (list_eq_iff_getElem? _ _).mpr ⟨hlen1, fun i hi => ?_⟩
    have hit : i < t := by rw [cellCounts_length] at hi; exact hi
    have hgi := congrArg (·[i]?) hdec
    rw [decAt_getElem?] at hgi
    simp only [cellCounts, List.getElem?_map, List.getElem?_range hit, Option.map_some,
      countEq_cons] at hgi ⊢
    by_cases hix : i = x.val
    · subst hix
      simp only [↓reduceIte] at hgi ⊢
      have hne_none : ns[x.val]? ≠ none := by
        intro hnone
        have : ns.getD x.val 0 = 0 := by simp [List.getD, hnone]
        omega
      cases hns : ns[x.val]? with
      | none => exact absurd hns hne_none
      | some v =>
          rw [hns] at hgi
          simp only [Option.map_some, Option.some.injEq] at hgi
          have hv : 0 < v := by simpa [List.getD, hns] using hpos
          congr 1
          omega
    · have hne : x.val ≠ i := fun e => hix e.symm
      simp only [hix, ↓reduceIte] at hgi
      simp only [hne, ↓reduceIte, Nat.add_zero]
      exact hgi

/-- Exact multinomial counting formula: the number of length-`M` tuples in
`(Fin K)^M` having cell counts `ns` on cells `0, ..., ns.length - 1` is
`multiCoeff M ns * (K - ns.length)^(M - listSum ns)`. -/
theorem countTuples_hasCellCounts (K : Nat) :
    ∀ (M : Nat) (ns : List Nat), ns.length ≤ K →
      countTuples M K (hasCellCounts ns) =
        multiCoeff M ns * (K - ns.length) ^ (M - listSum ns)
  | 0, ns, _ => by
      simp only [countTuples, hasCellCounts, cellCounts_nil, Nat.zero_sub, Nat.pow_zero,
        Nat.mul_one]
      by_cases hsum : listSum ns = 0
      · have heq := eq_replicate_zero_of_listSum_zero ns hsum
        rw [multiCoeff_zero_of_sum_zero hsum]
        simp [heq.symm]
      · have hgt : 0 < listSum ns := by omega
        rw [multiCoeff_of_gt hgt]
        have hne : List.replicate ns.length 0 ≠ ns := by
          intro h
          have := congrArg listSum h
          rw [listSum_replicate_zero] at this
          exact hsum this.symm
        simp [hne]
  | M + 1, ns, hlenK => by
      simp only [countTuples]
      rw [sumNat_split_le hlenK]
      have hleft :
          sumNat ns.length (fun c =>
            if h : c < K then
              countTuples M K (fun xs => hasCellCounts ns (⟨c, h⟩ :: xs))
            else 0) =
          (sumNat ns.length fun c =>
            if 0 < ns.getD c 0 then multiCoeff M (decAt ns c) else 0) *
            (K - ns.length) ^ (M + 1 - listSum ns) := by
        rw [← sumNat_mul_right]
        apply sumNat_congr
        intro c hc
        have hcK : c < K := by omega
        rw [dite_eq_left hcK]
        by_cases hpos : 0 < ns.getD c 0
        · rw [ite_eq_left hpos]
          have hcongr :
              countTuples M K (fun xs => hasCellCounts ns (⟨c, hcK⟩ :: xs)) =
              countTuples M K (hasCellCounts (decAt ns c)) := by
            apply countTuples_congr
            intro xs _
            unfold hasCellCounts
            rw [decAt_length]
            have hiff := cellCounts_cons_eq_iff_lt (K := K)
              (x := ⟨c, hcK⟩) (xs := xs) (ns := ns) hc rfl
            by_cases h : cellCounts ns.length xs = decAt ns c
            · have : cellCounts ns.length (⟨c, hcK⟩ :: xs) = ns := hiff.mpr ⟨hpos, h⟩
              simp [h, this]
            · have : cellCounts ns.length (⟨c, hcK⟩ :: xs) ≠ ns := fun e => h (hiff.mp e).2
              simp [h, this]
          rw [hcongr, countTuples_hasCellCounts K M (decAt ns c) (by rw [decAt_length]; omega)]
          rw [decAt_length]
          have hsub : M - listSum (decAt ns c) = M + 1 - listSum ns := by
            have hd := listSum_decAt ns c hc hpos
            omega
          rw [hsub]
        · rw [ite_eq_right hpos, Nat.zero_mul]
          have hcongr :
              countTuples M K (fun xs => hasCellCounts ns (⟨c, hcK⟩ :: xs)) =
              countTuples M K (fun _ => false) := by
            apply countTuples_congr
            intro xs _
            unfold hasCellCounts
            have hiff := cellCounts_cons_eq_iff_lt (K := K)
              (x := ⟨c, hcK⟩) (xs := xs) (ns := ns) hc rfl
            have hne : cellCounts ns.length (⟨c, hcK⟩ :: xs) ≠ ns :=
              fun e => hpos (hiff.mp e).1
            simp [hne]
          rw [hcongr, countTuples_false]
      have hright :
          sumNat (K - ns.length) (fun i =>
            if h : ns.length + i < K then
              countTuples M K (fun xs => hasCellCounts ns (⟨ns.length + i, h⟩ :: xs))
            else 0) =
          multiCoeff M ns * (K - ns.length) ^ (M + 1 - listSum ns) := by
        have hconst : ∀ i, i < K - ns.length →
            (if h : ns.length + i < K then
              countTuples M K (fun xs => hasCellCounts ns (⟨ns.length + i, h⟩ :: xs))
            else 0) = multiCoeff M ns * (K - ns.length) ^ (M - listSum ns) := by
          intro i hi
          have hiK : ns.length + i < K := by omega
          rw [dite_eq_left hiK]
          have hcongr :
              countTuples M K (fun xs => hasCellCounts ns (⟨ns.length + i, hiK⟩ :: xs)) =
              countTuples M K (hasCellCounts ns) := by
            apply countTuples_congr
            intro xs _
            unfold hasCellCounts
            have hiff := cellCounts_cons_eq_iff_ge (K := K)
              (x := ⟨ns.length + i, hiK⟩) (xs := xs) (ns := ns) (by dsimp only; omega) rfl
            by_cases h : cellCounts ns.length xs = ns
            · simp [h, hiff.mpr h]
            · simp [h, show cellCounts ns.length (⟨ns.length + i, hiK⟩ :: xs) ≠ ns from
                fun e => h (hiff.mp e)]
          rw [hcongr]
          exact countTuples_hasCellCounts K M ns hlenK
        rw [sumNat_congr hconst, sumNat_const]
        by_cases hsum : listSum ns ≤ M
        · have hexp : M + 1 - listSum ns = (M - listSum ns) + 1 := by omega
          rw [hexp, Nat.pow_succ]
          rw [Nat.mul_comm (K - ns.length), Nat.mul_assoc]
        · have hgt : M < listSum ns := by omega
          rw [multiCoeff_of_gt hgt]
          simp
      rw [hleft, hright, multiCoeff_succ, Nat.add_mul, Nat.add_comm]

/-- Whether a count profile `ns` stays within `[lo i, hi i]` at every prefix `i < ns.length`. -/
@[expose] def validProfile (lo hi : Nat → Nat) (ns : List Nat) : Prop :=
  ∀ i, i < ns.length →
    lo i ≤ listSum (ns.take (i + 1)) ∧ listSum (ns.take (i + 1)) ≤ hi i

private theorem list_exists_snoc {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
      let ⟨ys, z, hz⟩ := list_exists_snoc (y :: rest) (by simp)
      ⟨x :: ys, z, by rw [hz]; rfl⟩

theorem validProfile_append_singleton (lo hi : Nat → Nat) (ns : List Nat) (k : Nat) :
    validProfile lo hi (ns ++ [k]) ↔
      validProfile lo hi ns ∧ lo ns.length ≤ listSum ns + k ∧ listSum ns + k ≤ hi ns.length := by
  have hlen : (ns ++ [k]).length = ns.length + 1 := by simp
  have hsumAll : listSum ((ns ++ [k]).take (ns.length + 1)) = listSum ns + k := by
    rw [← hlen, List.take_length, listSum_append, listSum, listSum, Nat.add_zero]
  unfold validProfile
  rw [hlen]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have h' := h i (by omega)
      rw [List.take_append_of_le_length (by omega)] at h'
      exact h'
    · have hlast := h ns.length (by omega)
      rw [hsumAll] at hlast
      exact hlast.1
    · have hlast := h ns.length (by omega)
      rw [hsumAll] at hlast
      exact hlast.2
  · rintro ⟨hprev, hlo, hhi⟩ i hi
    by_cases hilt : i < ns.length
    · rw [List.take_append_of_le_length (by omega)]
      exact hprev i hilt
    · have hieq : i = ns.length := by omega
      subst hieq
      rw [hsumAll]
      exact ⟨hlo, hhi⟩

/-- All valid cell count profiles of length `t` with total sum `s`. -/
@[expose] def validProfiles (lo hi : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | t + 1, s =>
      if lo t ≤ s ∧ s ≤ hi t then
        (List.range (s + 1)).flatMap fun j =>
          (validProfiles lo hi t j).map fun ns => ns ++ [s - j]
      else []

theorem mem_validProfiles (lo hi : Nat → Nat) :
    ∀ (t s : Nat) (ns : List Nat),
      ns ∈ validProfiles lo hi t s ↔
        ns.length = t ∧ listSum ns = s ∧ validProfile lo hi ns
  | 0, 0, ns => by
      cases ns with
      | nil => simp [validProfiles, listSum, validProfile]
      | cons a as => simp [validProfiles]
  | 0, s + 1, ns => by
      cases ns with
      | nil => simp [validProfiles, listSum]
      | cons a as => simp [validProfiles]
  | t + 1, s, ns => by
      unfold validProfiles
      split
      · rename_i hband
        constructor
        · intro hmem
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨j, hj, hmap⟩
          have hjle : j ≤ s := by
            have := List.mem_range.mp hj
            omega
          rw [List.mem_map] at hmap
          rcases hmap with ⟨prev, hprev, rfl⟩
          rcases (mem_validProfiles lo hi t j prev).mp hprev with ⟨hlen, hsum, hval⟩
          refine ⟨by simp [hlen], by rw [listSum_append, hsum, listSum, listSum]; omega, ?_⟩
          rw [validProfile_append_singleton, hlen, hsum]
          refine ⟨hval, ?_, ?_⟩ <;> omega
        · rintro ⟨hlen, hsum, hval⟩
          have hne : ns ≠ [] := by intro h; subst h; simp at hlen
          obtain ⟨prev, last, rfl⟩ := list_exists_snoc ns hne
          have hprevLen : prev.length = t := by simp at hlen; omega
          have hsumEq : listSum prev + last = s := by
            rw [listSum_append, listSum, listSum, Nat.add_zero] at hsum
            exact hsum
          have hv := (validProfile_append_singleton lo hi prev last).mp hval
          rw [List.mem_flatMap]
          refine ⟨listSum prev, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_map]
          refine ⟨prev, (mem_validProfiles lo hi t (listSum prev) prev).mpr
            ⟨hprevLen, rfl, hv.1⟩, ?_⟩
          have : s - listSum prev = last := by omega
          rw [this]
      · rename_i hnot
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨hlen, hsum, hval⟩
        have hne : ns ≠ [] := by intro h; subst h; simp at hlen
        obtain ⟨prev, last, rfl⟩ := list_exists_snoc ns hne
        have hprevLen : prev.length = t := by simp at hlen; omega
        have hsumEq : listSum prev + last = s := by
          rw [listSum_append, listSum, listSum, Nat.add_zero] at hsum
          exact hsum
        have hv := (validProfile_append_singleton lo hi prev last).mp hval
        rw [hprevLen, hsumEq] at hv
        exact hnot ⟨hv.2.1, hv.2.2⟩

private theorem nodup_map_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    {xs : List α} (hxs : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hxs.2⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hab⟩
      exact hxs.1 ((hf hab) ▸ hb)

private theorem nodup_flatMap_of_disjoint {α β : Type} (xs : List α) (f : α → List β)
    (hxs : xs.Nodup)
    (heach : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨heach a List.mem_cons_self,
        ih hxs.2 (fun b hb => heach b (List.mem_cons_of_mem a hb))
          (fun x hx y hy hne z hz =>
            hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne z hz),
        fun y hy z hz heq => ?_⟩
      subst heq
      rw [List.mem_flatMap] at hz
      rcases hz with ⟨b, hb, hyb⟩
      have hne : a ≠ b := fun e => hxs.1 (e ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne y hy hyb

theorem nodup_validProfiles (lo hi : Nat → Nat) :
    ∀ (t s : Nat), (validProfiles lo hi t s).Nodup
  | 0, 0 => by simp [validProfiles]
  | 0, _ + 1 => by simp [validProfiles]
  | t + 1, s => by
      unfold validProfiles
      split
      · refine nodup_flatMap_of_disjoint (List.range (s + 1)) _ List.nodup_range ?_ ?_
        · intro j _
          exact nodup_map_of_injective (fun _ _ heq => List.append_cancel_right heq)
            (nodup_validProfiles lo hi t j)
        · intro j₁ hj₁ j₂ hj₂ hne ns hmem₁ hmem₂
          have hj₁le : j₁ ≤ s := by have := List.mem_range.mp hj₁; omega
          have hj₂le : j₂ ≤ s := by have := List.mem_range.mp hj₂; omega
          rw [List.mem_map] at hmem₁ hmem₂
          rcases hmem₁ with ⟨p₁, hp₁, rfl⟩
          rcases hmem₂ with ⟨p₂, hp₂, heq⟩
          have h1 := (mem_validProfiles lo hi t j₁ p₁).mp hp₁
          have h2 := (mem_validProfiles lo hi t j₂ p₂).mp hp₂
          have hlen : p₂.length = p₁.length := h2.1.trans h1.1.symm
          have hlast := (List.append_inj heq hlen).2
          simp only [List.cons.injEq, and_true] at hlast
          omega
      · exact List.nodup_nil

theorem listSum_map_flatMap {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    listSum ((xs.flatMap f).map w) = listSum (xs.map fun a => listSum ((f a).map w)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

theorem listSum_map_range (n : Nat) (f : Nat → Nat) :
    listSum ((List.range n).map f) = sumNat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.map_append, listSum_append, ih, List.map_cons, List.map_nil,
        listSum, listSum, Nat.add_zero, sumNat_succ]

theorem listSum_map_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    listSum (xs.map fun a => f a * c) = listSum (xs.map f) * c := by
  induction xs with
  | nil => simp [listSum]
  | cons a xs ih =>
      simp only [List.map_cons, listSum, ih, Nat.add_mul]

/-- The sum of multinomial coefficients over all valid profiles of length `t`
summing to `s` equals the integer count DP `countDP lo hi M t s`. -/
theorem sum_multiCoeff_validProfiles (lo hi : Nat → Nat) (M : Nat) :
    ∀ (t s : Nat),
      listSum ((validProfiles lo hi t s).map (multiCoeff M)) = countDP lo hi M t s
  | 0, 0 => by simp [validProfiles, listSum, multiCoeff, countDP]
  | 0, s + 1 => by simp [validProfiles, listSum, countDP]
  | t + 1, s => by
      simp only [validProfiles, countDP]
      split
      · rw [listSum_map_flatMap, listSum_map_range]
        apply sumNat_congr
        intro j hj
        have hmap :
            (((validProfiles lo hi t j).map fun ns => ns ++ [s - j]).map (multiCoeff M)) =
            (validProfiles lo hi t j).map (fun ns => multiCoeff M ns * choose (M - j) (s - j)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro ns hns
          have hsum := ((mem_validProfiles lo hi t j ns).mp hns).2.1
          simp only [Function.comp_apply, multiCoeff_append_singleton, hsum]
        rw [hmap, listSum_map_mul_right, sum_multiCoeff_validProfiles lo hi M t j]
      · simp [listSum]

theorem countLt_eq_listSum_cellCounts {K : Nat} (xs : List (Fin K)) :
    ∀ t : Nat, countLt t xs = listSum (cellCounts t xs)
  | 0 => by
      unfold countLt cellCounts
      have : xs.filter (fun x : Fin K => decide (x.val < 0)) = [] := by
        induction xs with
        | nil => rfl
        | cons x xs _ => simp
      simp [listSum]
  | t + 1 => by
      have hcat : cellCounts (t + 1) xs = cellCounts t xs ++ [countEq t xs] := by
        simp [cellCounts, List.range_succ]
      rw [hcat, listSum_append, listSum, listSum, Nat.add_zero,
        ← countLt_eq_listSum_cellCounts xs t]
      clear hcat
      unfold countLt countEq
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          by_cases hlt : x.val < t
          · have hlt1 : x.val < t + 1 := by omega
            have hne : x.val ≠ t := by omega
            simp only [List.filter_cons, decide_eq_true_eq, hlt, hlt1, hne, ↓reduceIte,
              List.length_cons]
            omega
          · by_cases heq : x.val = t
            · simp only [List.filter_cons, decide_eq_true_eq, heq, Nat.lt_irrefl, Nat.lt_succ_self,
                ↓reduceIte, List.length_cons]
              omega
            · have hnot : ¬ x.val < t + 1 := by omega
              simp only [List.filter_cons, decide_eq_true_eq, hlt, hnot, heq, ↓reduceIte]
              exact ih

theorem inBandPrefix_iff_validProfile {K : Nat} (lo hi : Nat → Nat) (xs : List (Fin K)) :
    ∀ t : Nat, inBandPrefix lo hi t xs = true ↔ validProfile lo hi (cellCounts t xs)
  | 0 => by simp [inBandPrefix, cellCounts, validProfile]
  | t + 1 => by
      have hcat : cellCounts (t + 1) xs = cellCounts t xs ++ [countEq t xs] := by
        simp [cellCounts, List.range_succ]
      rw [hcat, validProfile_append_singleton, cellCounts_length,
        ← countLt_eq_listSum_cellCounts xs t]
      have hsumStep : countLt t xs + countEq t xs = countLt (t + 1) xs := by
        rw [countLt_eq_listSum_cellCounts xs (t + 1), hcat, listSum_append,
          ← countLt_eq_listSum_cellCounts xs t, listSum, listSum, Nat.add_zero]
      rw [hsumStep]
      simp only [inBandPrefix, Bool.and_eq_true, decide_eq_true_eq]
      rw [inBandPrefix_iff_validProfile lo hi xs t]

theorem countTuples_any {M K : Nat} {α : Type} (items : List α)
    (pred : α → List (Fin K) → Bool)
    (hdisj : ∀ a b, a ∈ items → b ∈ items → a ≠ b →
      ∀ xs : List (Fin K), xs.length = M → ¬(pred a xs = true ∧ pred b xs = true))
    (hnodup : items.Nodup) :
    countTuples M K (fun xs => items.any fun a => pred a xs) =
      listSum (items.map fun a => countTuples M K (pred a)) := by
  induction items with
  | nil =>
      simp [listSum, countTuples_false]
  | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      have hcongr :
          countTuples M K (fun xs => (a :: rest).any fun b => pred b xs) =
          countTuples M K (fun xs => pred a xs || rest.any fun b => pred b xs) := by
        apply countTuples_congr
        intro xs _
        simp
      rw [hcongr, countTuples_add_disjoint]
      · rw [List.map_cons, listSum, ih (fun x y hx hy hne xs hlen =>
          hdisj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hne xs hlen) hnodup.2]
      · intro xs hlen ⟨ha, hrest⟩
        rw [List.any_eq_true] at hrest
        rcases hrest with ⟨b, hb, hpb⟩
        have hne : a ≠ b := fun e => hnodup.1 (e ▸ hb)
        exact hdisj a b List.mem_cons_self (List.mem_cons_of_mem a hb) hne xs hlen ⟨ha, hpb⟩

theorem countLt_le_length {K : Nat} (c : Nat) (xs : List (Fin K)) :
    countLt c xs ≤ xs.length :=
  List.length_filter_le _ _

/-- Exact count of tuples staying inside `[lo i, hi i]` for all `i < t` and
having cumulative count `j` at step `t`. -/
theorem countTuples_inState (lo hi : Nat → Nat) (M K t j : Nat) (htK : t ≤ K) :
    countTuples M K (fun xs => inBandPrefix lo hi t xs && decide (countLt t xs = j)) =
      countDP lo hi M t j * (K - t) ^ (M - j) := by
  have hcongr :
      countTuples M K (fun xs => inBandPrefix lo hi t xs && decide (countLt t xs = j)) =
      countTuples M K (fun xs => (validProfiles lo hi t j).any fun ns => hasCellCounts ns xs) := by
    apply countTuples_congr
    intro xs _
    by_cases h : (inBandPrefix lo hi t xs && decide (countLt t xs = j)) = true
    · rw [h]
      symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.any_eq_true]
      refine ⟨cellCounts t xs, (mem_validProfiles lo hi t j _).mpr ?_, ?_⟩
      · refine ⟨cellCounts_length t xs, ?_, (inBandPrefix_iff_validProfile lo hi xs t).mp h.1⟩
        rw [← countLt_eq_listSum_cellCounts xs t]
        exact h.2
      · simp [hasCellCounts, cellCounts_length]
    · simp only [Bool.not_eq_true] at h
      rw [h]
      symm
      rw [Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨ns, hmem, hhas⟩
      rcases (mem_validProfiles lo hi t j ns).mp hmem with ⟨hlen, hsum, hval⟩
      simp only [hasCellCounts, decide_eq_true_eq, hlen] at hhas
      have hband : inBandPrefix lo hi t xs = true :=
        (inBandPrefix_iff_validProfile lo hi xs t).mpr (hhas.symm ▸ hval)
      have hcnt : countLt t xs = j := by
        rw [countLt_eq_listSum_cellCounts xs t, hhas, hsum]
      have htrue : (inBandPrefix lo hi t xs && decide (countLt t xs = j)) = true := by
        simp [hband, hcnt]
      rw [h] at htrue
      cases htrue
  rw [hcongr, countTuples_any (validProfiles lo hi t j) hasCellCounts]
  · have hmap :
        (validProfiles lo hi t j).map (fun ns => countTuples M K (hasCellCounts ns)) =
        (validProfiles lo hi t j).map (fun ns => multiCoeff M ns * (K - t) ^ (M - j)) := by
      apply List.map_congr_left
      intro ns hns
      rcases (mem_validProfiles lo hi t j ns).mp hns with ⟨hlen, hsum, _⟩
      rw [countTuples_hasCellCounts K M ns (by omega), hlen, hsum]
    rw [hmap, listSum_map_mul_right, sum_multiCoeff_validProfiles]
  · intro a b ha hb hne xs _ ⟨h1, h2⟩
    have hlenA := ((mem_validProfiles lo hi t j a).mp ha).1
    have hlenB := ((mem_validProfiles lo hi t j b).mp hb).1
    simp only [hasCellCounts, decide_eq_true_eq, hlenA, hlenB] at h1 h2
    exact hne (h1.symm.trans h2)
  · exact nodup_validProfiles lo hi t j

/-- The number of length-`M` tuples in `(Fin K)^M` staying inside every band
equals `validCount lo hi M K`. -/
theorem countTuples_inBand (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K) :
    countTuples M K (inBand lo hi) = validCount lo hi M K := by
  have hcongr :
      countTuples M K (inBand lo hi) =
      countTuples M K (fun xs => (List.range (M + 1)).any fun j =>
        inBandPrefix lo hi (K - 1) xs && decide (countLt (K - 1) xs = j)) := by
    apply countTuples_congr
    intro xs hlen
    unfold inBand
    by_cases hb : inBandPrefix lo hi (K - 1) xs = true
    · rw [hb]
      symm
      rw [List.any_eq_true]
      refine ⟨countLt (K - 1) xs, List.mem_range.mpr ?_, by simp⟩
      have := countLt_le_length (K - 1) xs
      omega
    · simp only [Bool.not_eq_true] at hb
      rw [hb]
      symm
      rw [Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨j, _, hj⟩
      simp at hj
  rw [hcongr, countTuples_any (List.range (M + 1))]
  · rw [listSum_map_range]
    unfold validCount
    apply sumNat_congr
    intro j _
    rw [countTuples_inState lo hi M K (K - 1) j (by omega)]
    have h1 : K - (K - 1) = 1 := by omega
    rw [h1, Nat.one_pow, Nat.mul_one]
  · intro a b _ _ hne xs _ ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  · exact List.nodup_range

/-- Uniform measure on `Fin K` with equal mass `1 / K` at each cell. -/
@[expose] noncomputable def uniformFin (K : Nat) : Measure (Space.discrete (Fin K)) :=
  Measure.smul (Measure.uniformWeight K)
    (Measure.sum fun index =>
      if h : index < K then Measure.dirac (Space.discrete (Fin K)) ⟨index, h⟩
      else Measure.zero _)

/-- S-finiteness certificate for `uniformFin K`. -/
noncomputable def uniformFin_sFinite (K : Nat) : Measure.SFinite (uniformFin K) := by
  let components : Nat → Measure (Space.discrete (Fin K)) := fun index =>
    if h : index < K then Measure.dirac (Space.discrete (Fin K)) ⟨index, h⟩
    else Measure.zero _
  have hfin : ∀ index, Measure.SFinite (components index) := fun index => by
    dsimp [components]
    split
    · exact Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ _)
    · exact Measure.SFinite.zero _
  exact (Measure.SFinite.sum components hfin).smul _ (by trivial)

theorem partialSum_eq_sumENNReal (f : Nat → ENNReal) :
    ∀ n : Nat, ENNReal.partialSum f n = sumENNReal n f
  | 0 => rfl
  | n + 1 => by
      rw [ENNReal.partialSum, sumENNReal, partialSum_eq_sumENNReal f n]

theorem sumENNReal_congr {n : Nat} {f g : Nat → ENNReal} (h : ∀ i, i < n → f i = g i) :
    sumENNReal n f = sumENNReal n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [sumENNReal, sumENNReal, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h m (Nat.lt_succ_self m)]

theorem sumENNReal_mul_left (n : Nat) (c : ENNReal) (f : Nat → ENNReal) :
    sumENNReal n (fun i => ENNReal.mul c (f i)) = ENNReal.mul c (sumENNReal n f) := by
  induction n with
  | zero => rw [sumENNReal, sumENNReal, ENNReal.mul_zero]
  | succ m ih =>
      rw [sumENNReal, sumENNReal, ih, ENNReal.mul_add]

theorem sumENNReal_ofRat (n : Nat) (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i) :
    sumENNReal n (fun i => ENNReal.ofRat (f i) (hf i)) =
      ENNReal.ofRat (sumRat n f) (sumRat_nonneg fun i _ => hf i) := by
  induction n with
  | zero => exact ENNReal.ofRat_zero.symm
  | succ m ih =>
      rw [sumENNReal, ih, ← ENNReal.ofRat_add]
      rfl

theorem sumENNReal_natCast (n : Nat) (f : Nat → Nat) :
    sumENNReal n (fun i => ENNReal.ofRat (f i : Rat) Rat.natCast_nonneg) =
      ENNReal.ofRat (sumNat n f : Rat) Rat.natCast_nonneg := by
  rw [sumENNReal_ofRat]
  congr 1
  exact sumRat_natCast n f

/-- Integration against `uniformFin K` averages over the `K` cells. -/
theorem uniformFin_lintegral (K : Nat) (f : Fin K → ENNReal) :
    lintegral (uniformFin K) f =
      ENNReal.mul (Measure.uniformWeight K)
        (sumENNReal K fun index => if h : index < K then f ⟨index, h⟩ else ENNReal.zero) := by
  rw [uniformFin, lintegral_smul_measure, lintegral_sum]
  congr 1
  let values : Nat → ENNReal := fun index =>
    lintegral (if h : index < K then Measure.dirac (Space.discrete (Fin K)) ⟨index, h⟩
      else Measure.zero _) f
  change ENNReal.tsum values = _
  rw [← ENNReal.partialSum_add_tail values K]
  have tailZero : ENNReal.tsum (fun index => values (K + index)) = ENNReal.zero := by
    rw [ENNReal.tsum_eq_zero_iff]
    intro index
    have hout : ¬ K + index < K := by omega
    simp only [values, dite_eq_right hout]
    exact lintegral_zero_measure _
  rw [tailZero, ENNReal.add_zero, partialSum_eq_sumENNReal]
  apply sumENNReal_congr
  intro index hlt
  simp only [values, dite_eq_left hlt]
  exact lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap
    (MeasurableMap.from_discrete ennrealBorel f))

/-- For `K > 0`, `uniformFin K` is a probability measure. -/
theorem uniformFin_probability {K : Nat} (hK : 0 < K) : Measure.IsProbability (uniformFin K) := by
  constructor
  rw [Measure.apply_eq_lintegral_indicator _ (Space.discrete (Fin K)).univ]
  have hind : ennrealIndicator (Set.univ : Set (Fin K)) (fun _ => ENNReal.one) = fun _ => ENNReal.one := by
    funext _; exact ennrealIndicator_of_mem trivial
  rw [hind, uniformFin_lintegral]
  have hsum :
      sumENNReal K (fun index => if _ : index < K then ENNReal.one else ENNReal.zero) =
        ENNReal.ofRat (K : Rat) Rat.natCast_nonneg := by
    rw [sumENNReal_congr (g := fun _ => ENNReal.ofRat ((1 : Nat) : Rat) Rat.natCast_nonneg)
      (fun index hlt => by rw [dite_eq_left hlt]; exact ENNReal.ofRat_one.symm)]
    rw [sumENNReal_natCast, sumNat_const, Nat.mul_one]
  rw [hsum]
  exact Measure.uniformWeight_mul_bound hK

/-- The uniform weight `1 / K` as `ENNReal.ofRat`. -/
theorem uniformWeight_eq_ofRat {K : Nat} (hK : 0 < K) :
    Measure.uniformWeight K =
      ENNReal.ofRat (1 / (K : Rat))
        (Rat.le_of_lt (by
          rw [Rat.div_def, Rat.one_mul]
          exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr hK))) := by
  have hKpos : (0 : Rat) < (K : Rat) := Rat.natCast_pos.mpr hK
  have hKne : (K : Rat) ≠ 0 := Rat.ne_of_gt hKpos
  have h1 := Measure.uniformWeight_mul_bound hK
  have h2 : ENNReal.mul
      (ENNReal.ofRat (1 / (K : Rat)) (Rat.le_of_lt (by
        rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hKpos)))
      (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg) = ENNReal.one := by
    rw [← ENNReal.ofRat_mul]
    have hcancel : (1 / (K : Rat)) * (K : Rat) = 1 := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ hKne]
    simp [hcancel, ENNReal.ofRat_one]
  have hpos : ENNReal.lt ENNReal.zero (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg) := by
    rw [← ENNReal.ofRat_zero]
    exact (ENNReal.ofRat_lt_iff 0 (K : Rat) (by decide) Rat.natCast_nonneg).mpr hKpos
  have heq : ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg) (Measure.uniformWeight K) =
      ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg)
        (ENNReal.ofRat (1 / (K : Rat)) (Rat.le_of_lt (by
          rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hKpos))) := by
    rw [ENNReal.mul_comm, h1, ENNReal.mul_comm, h2]
  have hinvKnonneg : 0 ≤ 1 / (K : Rat) :=
    Rat.le_of_lt (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hKpos)
  have h1le : ENNReal.le
      (ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg) (Measure.uniformWeight K))
      (ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg)
        (ENNReal.ofRat (1 / (K : Rat)) hinvKnonneg)) := by
    rw [heq]
    exact ENNReal.le_refl _
  have h2le : ENNReal.le
      (ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg)
        (ENNReal.ofRat (1 / (K : Rat)) hinvKnonneg))
      (ENNReal.mul (ENNReal.ofRat (K : Rat) Rat.natCast_nonneg) (Measure.uniformWeight K)) := by
    rw [heq]
    exact ENNReal.le_refl _
  have hle1 := (ENNReal.mul_le_mul_left_iff (by trivial) hpos).mp h1le
  have hle2 := (ENNReal.mul_le_mul_left_iff (by trivial) hpos).mp h2le
  exact ENNReal.le_antisymm hle1 hle2

/-- Product measure `Uniform(Fin K)^⊗M` on length-`M` lists of ranks in `Fin K`. -/
@[expose] noncomputable def uniformFinPower (M K : Nat) :
    Measure (Space.list (Space.discrete (Fin K))) :=
  Measure.listPower (uniformFin K) (uniformFin_sFinite K) M

/-- For `K > 0`, `uniformFinPower M K` is a probability measure. -/
theorem uniformFinPower_probability (M : Nat) {K : Nat} (hK : 0 < K) :
    Measure.IsProbability (uniformFinPower M K) :=
  Measure.IsProbability.listPower (uniformFin_probability hK) (uniformFin_sFinite K) M

/-- Injectively encode `List (Fin K)` into `Nat`. -/
private def finListCode {K : Nat} : List (Fin K) → Nat
  | [] => 0
  | x :: xs => Nat.succ (Countable.Pair.encode (x.val, finListCode xs))

private theorem finListCode_injective {K : Nat} : Function.Injective (finListCode (K := K)) := by
  intro left
  induction left with
  | nil =>
      intro right h
      cases right with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      intro right h
      cases right with
      | nil => cases h
      | cons y ys =>
          have hpair := Countable.Pair.encode_injective (Nat.succ.inj h)
          have hxy : x = y := Fin.ext (congrArg Prod.fst hpair)
          have hxs : xs = ys := ih (congrArg Prod.snd hpair)
          rw [hxy, hxs]

private theorem finList_singleton_measurable {K : Nat} (target : List (Fin K)) :
    (Space.list (Space.discrete (Fin K))).Measurable (fun xs => xs = target) := by
  induction target with
  | nil =>
      have h := ListSpace.length_measurable (Space.discrete (Fin K)) (set := fun n => n = 0) trivial
      have heq : Set.preimage List.length (fun n => n = 0) = (fun xs : List (Fin K) => xs = []) := by
        funext xs; cases xs <;> simp [Set.preimage]
      rwa [heq] at h
  | cons x xs ih =>
      let elem := Space.discrete (Fin K)
      let lists := Space.list elem
      have hsel : (Space.sum (Space.discrete Unit) (Space.product elem lists)).Measurable
          (fun choice => match choice with
            | .inl _ => False
            | .inr (y, ys) => y = x ∧ ys = xs) := by
        refine ⟨(Space.discrete Unit).empty, ?_⟩
        have hm := Space.product_set_measurable elem lists (leftSet := fun y => y = x) trivial ih
        have heq : Set.product (fun y : Fin K => y = x) (fun ys : List (Fin K) => ys = xs) =
            Set.preimage Sum.inr (fun choice : Sum Unit (Fin K × List (Fin K)) =>
              match choice with
              | .inl _ => False
              | .inr (y, ys) => y = x ∧ ys = xs) := by
          funext pair; cases pair; rfl
        rwa [heq] at hm
      have hview := ListSpace.view_measurable elem hsel
      have heq : Set.preimage ListSpace.view (fun choice : Sum Unit (Fin K × List (Fin K)) =>
          match choice with
          | .inl _ => False
          | .inr (y, ys) => y = x ∧ ys = xs) = (fun ys : List (Fin K) => ys = x :: xs) := by
        funext ys; cases ys <;> simp [Set.preimage, ListSpace.view]
      rwa [heq] at hview

/-- Every subset of `List (Fin K)` is measurable in `Space.list (Space.discrete (Fin K))`. -/
theorem finList_measurable {K : Nat} (E : Set (List (Fin K))) :
    (Space.list (Space.discrete (Fin K))).Measurable E := by
  classical
  have hpieces : ∀ target : List (Fin K),
      (Space.list (Space.discrete (Fin K))).Measurable (fun xs => xs = target ∧ E target) := by
    intro target
    by_cases ht : E target
    · have heq : (fun xs : List (Fin K) => xs = target ∧ E target) = (fun xs => xs = target) := by
        funext xs; simp [ht]
      rw [heq]
      exact finList_singleton_measurable target
    · have heq : (fun xs : List (Fin K) => xs = target ∧ E target) = Set.empty := by
        funext xs; simp [ht, Set.empty]
      rw [heq]
      exact (Space.list (Space.discrete (Fin K))).empty
  have hunion := Space.i_union_of_nat_injection (Space.list (Space.discrete (Fin K)))
    finListCode finListCode_injective (fun target xs => xs = target ∧ E target) hpieces
  have heq : E = (fun xs => ∃ target, xs = target ∧ E target) := by
    funext xs
    exact propext ⟨fun hx => ⟨xs, rfl, hx⟩, fun ⟨_, he, ht⟩ => he ▸ ht⟩
  rwa [← heq] at hunion

/-- Under `uniformFinPower M K`, the measure of any Boolean predicate on rank
lists is exactly `countTuples M K pred / K^M`. -/
theorem uniformFinPower_apply_bool (M K : Nat) (hK : 0 < K) (pred : List (Fin K) → Bool) :
    uniformFinPower M K (fun xs => pred xs = true) =
      ENNReal.ofRat ((countTuples M K pred : Rat) / ((K : Rat) ^ M))
        (by
          rw [Rat.div_def]
          exact Rat.mul_nonneg Rat.natCast_nonneg
            (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M)))) := by
  induction M generalizing pred with
  | zero =>
      unfold uniformFinPower
      rw [Measure.listPower_zero, Measure.dirac_apply _ _ (finList_measurable _)]
      by_cases hp : pred [] = true
      · rw [ite_eq_left hp]
        have hq : ((countTuples 0 K pred : Rat) / ((K : Rat) ^ 0)) = 1 := by
          simp only [countTuples, hp, ↓reduceIte, Rat.pow_zero, Rat.div_def]
          exact Rat.mul_inv_cancel 1 (by decide)
        have hr : ENNReal.ofRat ((countTuples 0 K pred : Rat) / ((K : Rat) ^ 0))
            (by rw [hq]; decide) = ENNReal.ofRat 1 (by decide) := by congr 1
        exact ENNReal.ofRat_one.symm.trans hr.symm
      · rw [ite_eq_right hp]
        have hpf : pred [] = false := Bool.eq_false_iff.mpr hp
        have hq : ((countTuples 0 K pred : Rat) / ((K : Rat) ^ 0)) = 0 := by
          simp only [countTuples, hpf, Bool.false_eq_true, ↓reduceIte, Rat.pow_zero, Rat.div_def]
          exact Rat.zero_mul _
        have hr : ENNReal.ofRat ((countTuples 0 K pred : Rat) / ((K : Rat) ^ 0))
            (by rw [hq]; decide) = ENNReal.ofRat 0 (by decide) := by congr 1
        exact ENNReal.ofRat_zero.symm.trans hr.symm
  | succ M ih =>
      unfold uniformFinPower
      rw [Measure.listPower_succ, Measure.map_apply _ _ _ (finList_measurable _),
        Measure.prod_apply _ _ _ (ListSpace.cons_measurable _ (finList_measurable _))]
      have hinner : ∀ x : Fin K,
          Measure.listPower (uniformFin K) (uniformFin_sFinite K) M
            (Set.preimage (fun ys => (x, ys))
              (Set.preimage (fun pair => pair.1 :: pair.2) (fun xs => pred xs = true))) =
          ENNReal.ofRat ((countTuples M K (fun ys => pred (x :: ys)) : Rat) / ((K : Rat) ^ M))
            (by
              rw [Rat.div_def]
              exact Rat.mul_nonneg Rat.natCast_nonneg
                (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M)))) := by
        intro x
        exact ih (fun ys => pred (x :: ys))
      rw [lintegral_congr _ hinner, uniformFin_lintegral]
      have hsum :
          sumENNReal K (fun c =>
            if h : c < K then
              ENNReal.ofRat ((countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) : Rat) / ((K : Rat) ^ M))
                (by
                  rw [Rat.div_def]
                  exact Rat.mul_nonneg Rat.natCast_nonneg
                    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M))))
            else ENNReal.zero) =
          ENNReal.ofRat
            (((sumNat K fun c =>
                if h : c < K then countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) else 0) : Rat) /
              ((K : Rat) ^ M))
            (by
              rw [Rat.div_def]
              exact Rat.mul_nonneg Rat.natCast_nonneg
                (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M)))) := by
        have hf : ∀ c : Nat,
            (if h : c < K then
              ENNReal.ofRat ((countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) : Rat) / ((K : Rat) ^ M))
                (by
                  rw [Rat.div_def]
                  exact Rat.mul_nonneg Rat.natCast_nonneg
                    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M))))
            else ENNReal.zero) =
            ENNReal.ofRat
              (((if h : c < K then countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) else 0 : Nat) : Rat) /
                ((K : Rat) ^ M))
              (by
                rw [Rat.div_def]
                exact Rat.mul_nonneg Rat.natCast_nonneg
                  (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M)))) := by
          intro c
          by_cases hc : c < K
          · simp only [dite_eq_left hc]
          · simp only [dite_eq_right hc]
            have hz : (((0 : Nat) : Rat) / ((K : Rat) ^ M)) = 0 := by
              rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul]
            have hr : ENNReal.ofRat (((0 : Nat) : Rat) / ((K : Rat) ^ M)) (by rw [hz]; decide) =
                ENNReal.ofRat 0 (by decide) := by congr 1
            exact ENNReal.ofRat_zero.symm.trans hr.symm
        rw [sumENNReal_congr (fun c _ => hf c), sumENNReal_ofRat]
        congr 1
        have hr :
            sumRat K (fun c =>
              ((if h : c < K then countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) else 0 : Nat) : Rat) /
                ((K : Rat) ^ M)) =
            sumRat K (fun c =>
              ((if h : c < K then countTuples M K (fun ys => pred (⟨c, h⟩ :: ys)) else 0 : Nat) : Rat) *
                (1 / ((K : Rat) ^ M))) := by
          apply sumRat_congr
          intro c _
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rw [hr, sumRat_mul_right, sumRat_natCast, Rat.div_def, Rat.div_def, Rat.one_mul]
      rw [hsum, uniformWeight_eq_ofRat hK, ← ENNReal.ofRat_mul]
      congr 1
      simp only [countTuples]
      rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
      grind

/-- Under `Uniform(Fin K)^⊗M`, the exact probability that the empirical rank
counts stay inside `[lo i, hi i]` at every interior evaluation point equals
`coverage lo hi M K`. -/
@[trust_claim]
theorem uniformFinPower_inside_eq_coverage (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K) :
    uniformFinPower M K (fun xs => inBand lo hi xs = true) =
      ENNReal.ofRat (coverage lo hi M K) (coverage_nonneg lo hi M K hK) := by
  rw [uniformFinPower_apply_bool M K hK (inBand lo hi)]
  congr 1
  rw [countTuples_inBand lo hi M K hK, coverage_eq_validCount lo hi M K hK]

/-- False-alarm guarantee for simultaneous ECDF calibration plots: when a sampler
is genuinely calibrated (producing `M` independent uniform ranks on `Fin K`),
the probability that its empirical CDF ever crosses outside certified bands
`(lo, hi)` at any point is at most `α`.

Exact finite-sample Type-I error bound (Säilynoja et al. 2022) proved directly
against the product measure `uniformFinPower M K` whenever `0 < K`, `0 ≤ α`,
and `1 - α ≤ coverage lo hi M K`. -/
@[trust_claim]
theorem simultaneous_ecdf_typeI_error_le (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K)
    {α : Rat} (hα : 0 ≤ α) (hcal : 1 - α ≤ coverage lo hi M K) :
    ENNReal.le (uniformFinPower M K (fun xs => inBand lo hi xs = false))
      (ENNReal.ofRat α hα) := by
  have hcomp : (fun xs : List (Fin K) => inBand lo hi xs = false) =
      Set.complement (fun xs : List (Fin K) => inBand lo hi xs = true) := by
    funext xs
    exact propext ⟨fun hf ht => (by dsimp only at ht; rw [hf] at ht; cases ht),
      fun hnt => Bool.eq_false_iff.mpr hnt⟩
  rw [hcomp, (uniformFinPower_probability M hK).apply_complement (finList_measurable _),
    uniformFinPower_inside_eq_coverage lo hi M K hK]
  rw [ENNReal.sub_le_iff_le_add]
  have hsum : (1 : Rat) ≤ α + coverage lo hi M K := by grind
  rw [← ENNReal.ofRat_add, ← ENNReal.ofRat_one]
  exact (ENNReal.ofRat_le_iff _ _ _ _).mpr hsum

/-- Exact finite-sample Type-I error bound for an explicit `Array (Nat × Nat)`
band table certified by `coverageBands`. -/
@[trust_claim]
theorem simultaneous_ecdf_bands_typeI_error_le (bands : Array (Nat × Nat)) (M K : Nat) (hK : 0 < K)
    {α : Rat} (hα : 0 ≤ α) (hcal : 1 - α ≤ coverageBands bands M K) :
    ENNReal.le (uniformFinPower M K (fun xs => inBand (bandLower bands) (bandUpper bands) xs = false))
      (ENNReal.ofRat α hα) := by
  rw [coverageBands_eq_coverage bands M K hK] at hcal
  exact simultaneous_ecdf_typeI_error_le (bandLower bands) (bandUpper bands) M K hK hα hcal

/-- Convert an indexed tuple `Fin M → Fin K` to a rank list of length `M`. -/
@[expose] def toRankList {M K : Nat} (f : Fin M → Fin K) : List (Fin K) :=
  (List.finRange M).map f

private theorem getElem?_finRange_val {M i : Nat} (hi : i < M) :
    (List.finRange M)[i]? = some ⟨i, hi⟩ := by
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi)]
  simp

private theorem toRankList_getElem? {M K : Nat} (f : Fin M → Fin K) (i : Nat) (hi : i < M) :
    (toRankList f)[i]? = some (f ⟨i, hi⟩) := by
  rw [toRankList, List.getElem?_map, getElem?_finRange_val hi]
  rfl

theorem toRankList_measurable (M K : Nat) :
    MeasurableMap (Space.pi fun _ : Fin M => Space.discrete (Fin K))
      (Space.list (Space.discrete (Fin K))) (toRankList (M := M) (K := K)) := by
  intro E _
  have hsing : ∀ f : Fin M → Fin K,
      (Space.pi fun _ : Fin M => Space.discrete (Fin K)).Measurable (Set.singleton f) := by
    intro f
    have hcyl : Set.singleton f =
        Pi.cylinder (List.finRange M) (fun m => Set.singleton (f m)) := by
      apply Set.ext
      intro g
      constructor
      · intro h
        subst h
        intro m _
        rfl
      · intro h
        funext m
        exact h m (List.mem_finRange m)
    rw [hcyl]
    exact Pi.cylinder_measurable (fun _ _ => Space.discrete_measurable _)
  have hcode : Function.Injective (fun f : Fin M → Fin K => finListCode (toRankList f)) := by
    intro f g heq
    have hlist : toRankList f = toRankList g := finListCode_injective heq
    funext m
    have hi := congrArg (·[m.val]?) hlist
    rw [toRankList_getElem? f m.val m.isLt, toRankList_getElem? g m.val m.isLt] at hi
    exact Option.some.inj hi
  classical
  have hpieces : ∀ f : Fin M → Fin K,
      (Space.pi fun _ : Fin M => Space.discrete (Fin K)).Measurable
        (fun g => g = f ∧ E (toRankList f)) := by
    intro f
    by_cases hf : E (toRankList f)
    · have heq : (fun g : Fin M → Fin K => g = f ∧ E (toRankList f)) = Set.singleton f := by
        funext g; simp [hf, Set.singleton]
      rw [heq]
      exact hsing f
    · have heq : (fun g : Fin M → Fin K => g = f ∧ E (toRankList f)) = Set.empty := by
        funext g; simp [hf, Set.empty]
      rw [heq]
      exact (Space.pi fun _ : Fin M => Space.discrete (Fin K)).empty
  have hunion := Space.i_union_of_nat_injection
    (Space.pi fun _ : Fin M => Space.discrete (Fin K))
    (fun f => finListCode (toRankList f)) hcode
    (fun f g => g = f ∧ E (toRankList f)) hpieces
  have heq : Set.preimage (toRankList (M := M) (K := K)) E =
      (fun g : Fin M → Fin K => ∃ f : Fin M → Fin K, g = f ∧ E (toRankList f)) := by
    funext g
    exact propext ⟨fun hg => ⟨g, rfl, hg⟩, fun ⟨_, hgf, hf⟩ => hgf ▸ hf⟩
  rwa [← heq] at hunion

theorem uniformFin_singleton (K : Nat) (x : Fin K) :
    uniformFin K (Set.singleton x) = Measure.uniformWeight K := by
  rw [Measure.apply_eq_lintegral_indicator _ (Space.discrete_measurable _)]
  have hind : ennrealIndicator (Set.singleton x) (fun _ => ENNReal.one) =
      fun y => if y = x then ENNReal.one else ENNReal.zero := by
    funext y
    by_cases h : y = x
    · subst h; rw [ennrealIndicator_of_mem (show Set.singleton y y from rfl), ite_eq_left rfl]
    · rw [ennrealIndicator_of_not_mem (show ¬ Set.singleton x y from h), ite_eq_right h]
  rw [hind, uniformFin_lintegral]
  have hsum :
      sumENNReal K (fun index => if h : index < K then
          (if (⟨index, h⟩ : Fin K) = x then ENNReal.one else ENNReal.zero) else ENNReal.zero) =
      ENNReal.one := by
    have hcongr :
        sumENNReal K (fun index => if h : index < K then
            (if (⟨index, h⟩ : Fin K) = x then ENNReal.one else ENNReal.zero) else ENNReal.zero) =
        sumENNReal K (fun index =>
            ENNReal.ofRat ((if index = x.val then 1 else 0 : Nat) : Rat) Rat.natCast_nonneg) := by
      apply sumENNReal_congr
      intro index hlt
      rw [dite_eq_left hlt]
      by_cases he : index = x.val
      · simp [he, ENNReal.ofRat_one]
      · have hne : (⟨index, hlt⟩ : Fin K) ≠ x := fun h => he (congrArg Fin.val h)
        simp [he, hne, ENNReal.ofRat_zero]
    rw [hcongr, sumENNReal_natCast, sumNat_single x.isLt 1]
    exact ENNReal.ofRat_one
  rw [hsum, ENNReal.mul_one]

theorem massProduct_uniformFin (M K : Nat) (hK : 0 < K) (f : Fin M → Fin K) :
    Pi.massProduct (List.finRange M) (fun m => uniformFin K (Set.singleton (f m))) =
      ENNReal.ofRat (1 / ((K : Rat) ^ M))
        (Rat.le_of_lt (by
          rw [Rat.div_def, Rat.one_mul]
          exact Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) M))) := by
  have hlen : (List.finRange M).length = M := List.length_finRange
  have hgen : ∀ (keys : List (Fin M)),
      Pi.massProduct keys (fun m => uniformFin K (Set.singleton (f m))) =
        ENNReal.ofRat (1 / ((K : Rat) ^ keys.length))
          (Rat.le_of_lt (by
            rw [Rat.div_def, Rat.one_mul]
            exact Rat.inv_pos.mpr (rat_pow_pos (Rat.natCast_pos.mpr hK) keys.length))) := by
    intro keys
    induction keys with
    | nil =>
        simp only [Pi.massProduct, List.foldr_nil, List.length_nil, Rat.pow_zero]
        have h1 : (1 : Rat) / 1 = 1 := by rw [Rat.div_def]; exact Rat.mul_inv_cancel 1 (by decide)
        have hr : ENNReal.ofRat ((1 : Rat) / 1) (by rw [h1]; decide) =
            ENNReal.ofRat 1 (by decide) := by congr 1
        exact ENNReal.ofRat_one.symm.trans hr.symm
    | cons m rest ih =>
        rw [Pi.massProduct_cons, uniformFin_singleton, uniformWeight_eq_ofRat hK, ih,
          ← ENNReal.ofRat_mul]
        congr 1
        simp only [List.length_cons]
        rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
          Rat.one_mul, Rat.inv_mul_rev, Rat.mul_comm]
  rw [hgen (List.finRange M), hlen]

/-- Any product measure `μ` on `Fin M → Fin K` with `Uniform(Fin K)` marginals
pushes forward along `toRankList` to `uniformFinPower M K`. -/
theorem pi_map_toRankList_eq_uniformFinPower {M K : Nat} (hK : 0 < K)
    {μ : Measure (Space.pi fun _ : Fin M => Space.discrete (Fin K))}
    (hprod : Pi.IsProduct μ (fun _ : Fin M => uniformFin K)) :
    μ.map toRankList (toRankList_measurable M K) = uniformFinPower M K := by
  have hsing : ∀ xs : List (Fin K),
      μ.map toRankList (toRankList_measurable M K) (fun ys => ys = xs) =
        uniformFinPower M K (fun ys => ys = xs) := by
    intro xs
    by_cases hlen : xs.length = M
    · let f : Fin M → Fin K := fun m => xs[m.val]'(by omega)
      have hf : toRankList f = xs := by
        refine (list_eq_iff_getElem? _ _).mpr ⟨by simp [toRankList, hlen], fun i hi => ?_⟩
        have him : i < M := by simp [toRankList] at hi; exact hi
        rw [toRankList_getElem? f i him, List.getElem?_eq_getElem (by omega : i < xs.length)]
      have hpre : Set.preimage toRankList (fun ys => ys = xs) =
          Pi.cylinder (List.finRange M) (fun m => Set.singleton (f m)) := by
        apply Set.ext
        intro g
        constructor
        · intro h
          have hg : g = f := by
            funext m
            have hi := congrArg (·[m.val]?) (h.trans hf.symm)
            rw [toRankList_getElem? g m.val m.isLt, toRankList_getElem? f m.val m.isLt] at hi
            exact Option.some.inj hi
          subst hg
          intro m _
          rfl
        · intro h
          have hg : g = f := by
            funext m
            exact h m (List.mem_finRange m)
          subst hg
          exact hf
      rw [Measure.map_apply _ _ _ (finList_measurable _), hpre,
        hprod (List.finRange M) (List.nodup_finRange M) _ (fun _ _ => Space.discrete_measurable _),
        massProduct_uniformFin M K hK f]
      have hpred : (fun ys : List (Fin K) => ys = xs) =
          (fun ys => decide (ys = xs) = true) := by
        funext ys; simp
      rw [hpred, uniformFinPower_apply_bool M K hK (fun ys => decide (ys = xs))]
      congr 1
      have hcount : countTuples M K (fun ys => decide (ys = xs)) = 1 := by
        have hgen : ∀ (n : Nat) (ts : List (Fin K)), ts.length = n →
            countTuples n K (fun ys => decide (ys = ts)) = 1 := by
          intro n
          induction n with
          | zero =>
              intro ts hts
              cases ts with
              | nil => simp [countTuples]
              | cons _ _ => simp at hts
          | succ n ihn =>
              intro ts hts
              cases ts with
              | nil => simp at hts
              | cons t ts =>
                  simp only [countTuples]
                  have htslen : ts.length = n := by simpa using hts
                  rw [sumNat_congr (g := fun c => if c = t.val then 1 else 0) (fun c hc => by
                    rw [dite_eq_left hc]
                    by_cases hct : c = t.val
                    · have hfe : (⟨c, hc⟩ : Fin K) = t := Fin.ext hct
                      rw [ite_eq_left hct, hfe]
                      have hc2 : countTuples n K (fun ys => decide (t :: ys = t :: ts)) =
                          countTuples n K (fun ys => decide (ys = ts)) := by
                        apply countTuples_congr
                        intro ys _; simp
                      rw [hc2, ihn ts htslen]
                    · have hne : (⟨c, hc⟩ : Fin K) ≠ t := fun e => hct (congrArg Fin.val e)
                      rw [ite_eq_right hct]
                      have hc2 : countTuples n K (fun ys => decide (⟨c, hc⟩ :: ys = t :: ts)) =
                          countTuples n K (fun _ => false) := by
                        apply countTuples_congr
                        intro ys _; simp [hne]
                      rw [hc2, countTuples_false])]
                  exact sumNat_single t.isLt 1
        exact hgen M xs hlen
      rw [hcount]
      rfl
    · have hleft : μ.map toRankList (toRankList_measurable M K) (fun ys => ys = xs) = ENNReal.zero := by
        rw [Measure.map_apply _ _ _ (finList_measurable _)]
        have hempty : Set.preimage (toRankList (M := M) (K := K)) (fun ys => ys = xs) =
            (Set.empty : Set (Fin M → Fin K)) := by
          apply Set.ext
          intro g
          constructor
          · intro h
            have : (toRankList g).length = xs.length := congrArg List.length h
            simp [toRankList] at this
            exact hlen this.symm
          · exact False.elim
        rw [hempty, Measure.empty_apply]
      have hright : uniformFinPower M K (fun ys => ys = xs) = ENNReal.zero := by
        apply ENNReal.eq_zero_of_le_zero
        have hsub : Set.Subset (fun ys : List (Fin K) => ys = xs) (fun ys => ys.length ≠ M) := by
          intro ys hy
          subst hy
          exact hlen
        have hmono := (uniformFinPower M K).mono hsub
        rwa [uniformFinPower, Measure.listPower_length_null] at hmono
      rw [hleft, hright]
  exact Measure.ext_of_atoms finListCode finListCode_injective
    (fun _ => finList_measurable _) hsing

/-- Exact finite-sample Type-I error bound under any product measure `μ` on
`Fin M → Fin K` satisfying `Pi.IsProduct μ (fun _ => uniformFin K)`. -/
@[trust_claim]
theorem pi_simultaneous_ecdf_typeI_error_le (lo hi : Nat → Nat) (M K : Nat) (hK : 0 < K)
    {μ : Measure (Space.pi fun _ : Fin M => Space.discrete (Fin K))}
    (hprod : Pi.IsProduct μ (fun _ : Fin M => uniformFin K))
    {α : Rat} (hα : 0 ≤ α) (hcal : 1 - α ≤ coverage lo hi M K) :
    ENNReal.le (μ (fun f => inBand lo hi (toRankList f) = false)) (ENNReal.ofRat α hα) := by
  have hmap := pi_map_toRankList_eq_uniformFinPower hK hprod
  have hpre : μ (fun f => inBand lo hi (toRankList f) = false) =
      (μ.map toRankList (toRankList_measurable M K)) (fun xs => inBand lo hi xs = false) := by
    rw [Measure.map_apply _ _ _ (finList_measurable _)]
    rfl
  rw [hpre, hmap]
  exact simultaneous_ecdf_typeI_error_le lo hi M K hK hα hcal

/-- Finite union bound over `n` events indexed by `Nat` below `n`. -/
theorem measure_exists_lt_le {Ω : Type} {space : Space Ω} (P : Measure space) :
    ∀ (n : Nat) (events : Nat → Set Ω),
      ENNReal.le (P (fun ω => ∃ i, i < n ∧ events i ω))
        (sumENNReal n fun i => P (events i))
  | 0, events => by
      have hempty : (fun ω : Ω => ∃ i, i < 0 ∧ events i ω) = Set.empty := by
        apply Set.ext
        intro ω
        exact ⟨fun ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim, False.elim⟩
      rw [hempty, Measure.empty_apply, sumENNReal]
      exact ENNReal.le_refl _
  | n + 1, events => by
      have hsub : Set.Subset (fun ω : Ω => ∃ i, i < n + 1 ∧ events i ω)
          (Set.union (fun ω => ∃ i, i < n ∧ events i ω) (events n)) := by
        intro ω ⟨i, hi, hev⟩
        by_cases hlt : i < n
        · exact Or.inl ⟨i, hlt, hev⟩
        · have heq : i = n := by omega
          subst heq
          exact Or.inr hev
      refine ENNReal.le_trans (P.mono hsub) (ENNReal.le_trans (P.union_le _ _) ?_)
      rw [sumENNReal]
      exact ENNReal.add_le_add (measure_exists_lt_le P n events) (ENNReal.le_refl _)

theorem dite_rat_nonneg {P : Prop} [Decidable P] {a : P → Rat} {b : Rat}
    (ha : ∀ h : P, 0 ≤ a h) (hb : 0 ≤ b) : 0 ≤ if h : P then a h else b := by
  split
  · exact ha ‹_›
  · exact hb

/-- Bonferroni familywise error bound across `S` arbitrarily dependent events. -/
@[trust_claim]
theorem bonferroni_union_le {Ω : Type} {space : Space Ω} (P : Measure space)
    {S : Nat} (events : Fin S → Set Ω) (alphas : Fin S → Rat)
    (hnonneg : ∀ s : Fin S, 0 ≤ alphas s)
    (hbound : ∀ s : Fin S, ENNReal.le (P (events s)) (ENNReal.ofRat (alphas s) (hnonneg s))) :
    ENNReal.le (P (fun ω => ∃ s : Fin S, events s ω))
      (ENNReal.ofRat (sumRat S fun i => if h : i < S then alphas ⟨i, h⟩ else 0)
        (sumRat_nonneg fun i _ => dite_rat_nonneg (fun h => hnonneg ⟨i, h⟩) Rat.le_refl)) := by
  let evNat : Nat → Set Ω := fun i => if h : i < S then events ⟨i, h⟩ else Set.empty
  have hsub : Set.Subset (fun ω : Ω => ∃ s : Fin S, events s ω)
      (fun ω => ∃ i, i < S ∧ evNat i ω) := by
    intro ω ⟨s, hs⟩
    exact ⟨s.val, s.isLt, by simp [evNat, s.isLt, hs]⟩
  refine ENNReal.le_trans (P.mono hsub) (ENNReal.le_trans (measure_exists_lt_le P S evNat) ?_)
  rw [← sumENNReal_ofRat S (fun i => if h : i < S then alphas ⟨i, h⟩ else 0)
    (fun i => dite_rat_nonneg (fun h => hnonneg ⟨i, h⟩) Rat.le_refl)]
  have hsumLe : ∀ n : Nat,
      ENNReal.le (sumENNReal n fun i => P (evNat i))
        (sumENNReal n fun i => ENNReal.ofRat (if h : i < S then alphas ⟨i, h⟩ else 0)
          (dite_rat_nonneg (fun h => hnonneg ⟨i, h⟩) Rat.le_refl)) := by
    intro n
    induction n with
    | zero => exact ENNReal.le_refl _
    | succ m ih =>
        rw [sumENNReal, sumENNReal]
        refine ENNReal.add_le_add ih ?_
        dsimp [evNat]
        split
        · exact hbound _
        · rw [Measure.empty_apply, ENNReal.ofRat_zero]
          exact ENNReal.le_refl _
  exact hsumLe S

/-- Bonferroni familywise simultaneous ECDF Type-I error bound across `S > 0`
test quantities (arbitrarily dependent on shared posterior draws): if each test
quantity's marginal rank law is `Uniform(Fin K)^⊗M` and each band is certified
at level `α / S`, then the probability that ANY of the `S` test quantities
leaves its simultaneous ECDF band is at most `α`. -/
@[trust_claim]
theorem simultaneous_ecdf_bonferroni_typeI_error_le
    {Ω : Type} {space : Space Ω} (P : Measure space)
    {S M K : Nat} (hS : 0 < S) (hK : 0 < K)
    (ranksOf : Fin S → Ω → List (Fin K))
    (hmeas : ∀ s : Fin S, MeasurableMap space (Space.list (Space.discrete (Fin K))) (ranksOf s))
    (hunif : ∀ s : Fin S, P.map (ranksOf s) (hmeas s) = uniformFinPower M K)
    (lo hi : Fin S → Nat → Nat)
    {α : Rat} (hα : 0 ≤ α)
    (hcal : ∀ s : Fin S, 1 - α / (S : Rat) ≤ coverage (lo s) (hi s) M K) :
    ENNReal.le (P (fun ω => ∃ s : Fin S, inBand (lo s) (hi s) (ranksOf s ω) = false))
      (ENNReal.ofRat α hα) := by
  have hSpos : (0 : Rat) < (S : Rat) := Rat.natCast_pos.mpr hS
  have hαS : 0 ≤ α / (S : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hα (Rat.le_of_lt (Rat.inv_pos.mpr hSpos))
  have hEach : ∀ s : Fin S,
      ENNReal.le (P (fun ω => inBand (lo s) (hi s) (ranksOf s ω) = false))
        (ENNReal.ofRat (α / (S : Rat)) hαS) := by
    intro s
    have hpre : P (fun ω => inBand (lo s) (hi s) (ranksOf s ω) = false) =
        (P.map (ranksOf s) (hmeas s)) (fun xs => inBand (lo s) (hi s) xs = false) := by
      rw [Measure.map_apply _ _ _ (finList_measurable _)]
      rfl
    rw [hpre, hunif s]
    exact simultaneous_ecdf_typeI_error_le (lo s) (hi s) M K hK hαS (hcal s)
  have hbonf := bonferroni_union_le P
    (fun s ω => inBand (lo s) (hi s) (ranksOf s ω) = false)
    (fun _ => α / (S : Rat)) (fun _ => hαS) hEach
  have hsum : sumRat S (fun i => if _ : i < S then α / (S : Rat) else 0) = α := by
    have hcongr : sumRat S (fun i => if _ : i < S then α / (S : Rat) else 0) =
        sumRat S (fun _ => ((1 : Nat) : Rat) * (α / (S : Rat))) := by
      apply sumRat_congr
      intro i hi
      rw [dite_eq_left hi, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    rw [hcongr, sumRat_mul_right, sumRat_natCast, sumNat_const, Nat.mul_one,
      Rat.div_def, Rat.mul_comm α, ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hSpos), Rat.one_mul]
  have hEq : ENNReal.ofRat (sumRat S (fun i => if _ : i < S then α / (S : Rat) else 0))
      (sumRat_nonneg fun i _ => dite_rat_nonneg (fun _ => hαS) Rat.le_refl) =
      ENNReal.ofRat α hα := by
    congr 1
  exact hEq ▸ hbonf

/-- Concrete kernel-checked witness: `M = 2`, `K = 3`, bands `[0, 1]` and `[1, 2]`
give exact coverage `7 / 9`. -/
@[trust_claim]
theorem witness_M2_K3_coverage :
    coverage (fun t => if t = 0 then 0 else 1) (fun t => if t = 0 then 1 else 2) 2 3 = 7 / 9 := by
  rw [coverage_eq_validCount _ _ 2 3 (by decide +kernel)]
  decide +kernel

/-- Concrete kernel-checked Type-I error witness at `M = 2, K = 3, α = 2 / 9`. -/
@[trust_claim]
theorem witness_M2_K3_typeI_error :
    ENNReal.le
      (uniformFinPower 2 3 (fun xs =>
        inBand (fun t => if t = 0 then 0 else 1) (fun t => if t = 0 then 1 else 2) xs = false))
      (ENNReal.ofRat (2 / 9) (by decide +kernel)) := by
  refine simultaneous_ecdf_typeI_error_le _ _ 2 3 (by decide +kernel) (by decide +kernel) ?_
  rw [witness_M2_K3_coverage]
  decide +kernel

end

end Probability.Statistics.SimultaneousECDF
