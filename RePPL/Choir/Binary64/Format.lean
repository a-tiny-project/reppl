module

public import Probability.Analysis.Real.Absolute
public import Probability.Analysis.Enclosure.Interval
meta import Trust.Claim

@[expose] public section

/-! Parameterized radix-2 floating-point formats and ULP rounding models.

A `FloatSpec` fixes precision `prec`, quantum exponent bounds `[emin, emax]`,
and a subnormal handling policy (`gradual` or `flushPermitted`). Finite
representable values have the form `m * 2 ^ e` with `|m| < 2 ^ prec` and
`emin <= e <= emax`, matching IEEE-754 formats (`binary64`, `binary32`,
`binary16`, `tf32`, `bfloat16`) and recovering `Binary64.Polar.FiniteValue`
as an exact specialization.

All proofs are mathlib-free over `Rat` and the sealed Dedekind real carrier.
-/

set_option autoImplicit false

namespace RePPL.Choir.Binary64.Format

open Probability.Real.Construction.Dedekind

abbrev Real := selection.Carrier

theorem le_of_not_lt {a b : Real} (h : ¬ lt a b) : le b a := by
  by_cases ba : le b a
  · exact ba
  · exact False.elim (h (lt_of_not_le ba))

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_le_abs (a : Rat) : a ≤ a.abs := by
  by_cases h : 0 ≤ a
  · rw [Rat.abs_of_nonneg h]; exact Rat.le_refl
  · have nonpos : 0 ≤ -a := by grind
    rw [← Rat.abs_neg, Rat.abs_of_nonneg nonpos]
    grind

/-- The exact rational value of a signed binary exponent. -/
def power (exponent : Int) : Rat :=
  if 0 ≤ exponent then 2 ^ exponent.toNat else 1 / 2 ^ exponent.natAbs

@[trust_claim] theorem power_positive (exponent : Int) : (0 : Rat) < power exponent := by
  unfold power
  split
  · exact Rat.pow_pos (by decide +kernel)
  · apply (Rat.lt_div_iff (Rat.pow_pos (by decide +kernel : (0 : Rat) < 2))).mpr
    simp only [Rat.zero_mul]
    decide +kernel

theorem power_nonneg (exponent : Int) : (0 : Rat) ≤ power exponent :=
  Rat.le_of_lt (power_positive exponent)

theorem power_ne_zero (exponent : Int) : power exponent ≠ 0 :=
  Rat.ne_of_gt (power_positive exponent)

theorem power_zero : power 0 = 1 := by
  decide +kernel

theorem power_ofNat (n : Nat) : power (n : Int) = (2 : Rat) ^ n := by
  have nonneg : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  simp only [power, nonneg, ↓reduceIte, Int.toNat_natCast]

theorem power_neg_ofNat (n : Nat) : power (-(n : Int)) = 1 / (2 : Rat) ^ n := by
  cases n with
  | zero => decide +kernel
  | succ k =>
      have neg : ¬ (0 : Int) ≤ -((k + 1 : Nat) : Int) := by omega
      simp only [power, neg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

@[trust_claim] theorem power_neg (exponent : Int) : power (-exponent) = (power exponent)⁻¹ := by
  by_cases h : exponent = 0
  · subst h; decide +kernel
  · by_cases nonneg : 0 ≤ exponent
    · have neg : ¬ (0 : Int) ≤ -exponent := by omega
      have absEq : (-exponent).natAbs = exponent.toNat := by omega
      simp only [power, nonneg, neg, ↓reduceIte, absEq, Rat.div_def, Rat.one_mul]
    · have pos : 0 ≤ -exponent := by omega
      have toNatEq : (-exponent).toNat = exponent.natAbs := by omega
      simp only [power, nonneg, pos, ↓reduceIte, toNatEq, Rat.div_def, Rat.one_mul, Rat.inv_inv]

private theorem two_pow_add (a b : Nat) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b := by
  induction b with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
      rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem two_pow_sub {a b : Nat} (h : b ≤ a) :
    (2 : Rat) ^ (a - b) = (2 : Rat) ^ a / (2 : Rat) ^ b := by
  have pos : (0 : Rat) < (2 : Rat) ^ b := Rat.pow_pos (by decide : (0 : Rat) < 2)
  have eq : (2 : Rat) ^ (a - b) * (2 : Rat) ^ b = (2 : Rat) ^ a := by
    rw [← two_pow_add, Nat.sub_add_cancel h]
  rw [Rat.div_def, ← eq, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt pos), Rat.mul_one]

@[trust_claim] theorem power_add (first second : Int) :
    power (first + second) = power first * power second := by
  have aux : ∀ (a b : Nat), power ((a : Int) - (b : Int)) = (2 : Rat) ^ a / (2 : Rat) ^ b := by
    intro a b
    by_cases h : b ≤ a
    · have nonneg : (0 : Int) ≤ (a : Int) - (b : Int) := by omega
      have toNatEq : ((a : Int) - (b : Int)).toNat = a - b := by omega
      simp only [power, nonneg, ↓reduceIte, toNatEq]
      exact two_pow_sub h
    · have neg : ¬ (0 : Int) ≤ (a : Int) - (b : Int) := by omega
      have absEq : ((a : Int) - (b : Int)).natAbs = b - a := by omega
      simp only [power, neg, ↓reduceIte, absEq]
      have ba : a ≤ b := by omega
      have eq : (2 : Rat) ^ (b - a) * (2 : Rat) ^ a = (2 : Rat) ^ b := by
        rw [← two_pow_add, Nat.sub_add_cancel ba]
      have posA : (0 : Rat) < (2 : Rat) ^ a := Rat.pow_pos (by decide : (0 : Rat) < 2)
      have posB : (0 : Rat) < (2 : Rat) ^ b := Rat.pow_pos (by decide : (0 : Rat) < 2)
      have posBA : (0 : Rat) < (2 : Rat) ^ (b - a) := Rat.pow_pos (by decide : (0 : Rat) < 2)
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      have mulEq : ((2 : Rat) ^ (b - a))⁻¹ * (2 : Rat) ^ b = (2 : Rat) ^ a := by
        rw [← eq, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt posBA), Rat.one_mul]
      calc
        ((2 : Rat) ^ (b - a))⁻¹ = ((2 : Rat) ^ (b - a))⁻¹ * ((2 : Rat) ^ b * ((2 : Rat) ^ b)⁻¹) := by
          rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt posB), Rat.mul_one]
        _ = ((2 : Rat) ^ (b - a))⁻¹ * (2 : Rat) ^ b * ((2 : Rat) ^ b)⁻¹ := (Rat.mul_assoc _ _ _).symm
        _ = (2 : Rat) ^ a * ((2 : Rat) ^ b)⁻¹ := by rw [mulEq]
  have decomp : ∀ (x : Int), ∃ (p q : Nat), x = (p : Int) - (q : Int) := by
    intro x
    by_cases h : 0 ≤ x
    · exact ⟨x.toNat, 0, by omega⟩
    · exact ⟨0, x.natAbs, by omega⟩
  obtain ⟨p1, q1, rfl⟩ := decomp first
  obtain ⟨p2, q2, rfl⟩ := decomp second
  have sumEq : ((p1 : Int) - (q1 : Int)) + ((p2 : Int) - (q2 : Int)) =
      ((p1 + p2 : Nat) : Int) - ((q1 + q2 : Nat) : Int) := by omega
  rw [sumEq, aux, aux, aux, two_pow_add, two_pow_add]
  have posQ1 : (2 : Rat) ^ q1 ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide : (0 : Rat) < 2))
  have posQ2 : (2 : Rat) ^ q2 ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide : (0 : Rat) < 2))
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem power_sub (first second : Int) : power (first - second) = power first / power second := by
  rw [Int.sub_eq_add_neg, power_add, power_neg, Rat.div_def]

theorem power_succ (exponent : Int) : power (exponent + 1) = power exponent * 2 := by
  rw [power_add, show power 1 = 2 by decide +kernel]

theorem power_pred (exponent : Int) : power (exponent - 1) = power exponent / 2 := by
  rw [power_sub, show power 1 = 2 by decide +kernel]

@[trust_claim] theorem power_mono {first second : Int} (ordered : first ≤ second) :
    power first ≤ power second := by
  have diffNonneg : 0 ≤ second - first := by omega
  have split : second = first + (second - first) := by omega
  rw [split, power_add]
  have factorGeOne : (1 : Rat) ≤ power (second - first) := by
    simp only [power, diffNonneg, ↓reduceIte]
    exact_mod_cast Nat.one_le_pow (second - first).toNat 2 (by decide)
  have scaled := Rat.mul_le_mul_of_nonneg_left factorGeOne (power_nonneg first)
  simpa only [Rat.mul_one] using scaled

@[trust_claim] theorem power_strict_mono {first second : Int} (ordered : first < second) :
    power first < power second := by
  have nextLe : first + 1 ≤ second := by omega
  have step : power first < power (first + 1) := by
    rw [power_succ]
    have pos := power_positive first
    grind
  exact Rat.not_le.mp fun rev => Rat.not_le.mpr step (Rat.le_trans (power_mono nextLe) rev)

/-- Policy for subnormal magnitudes below `minNormal`.
`gradual` follows IEEE-754 gradual underflow on the grid `2 ^ emin`.
`flushPermitted` additionally allows hardware FTZ flushing subnormals to `0`. -/
inductive SubnormalPolicy where
  | gradual
  | flushPermitted
  deriving DecidableEq, Repr

/-- Radix-2 floating-point format specification in Flocq/VCFloat2 style.
Finite numbers have the form `significand * 2 ^ exponent` with
`|significand| < 2 ^ prec` and `emin <= exponent <= emax`. -/
structure FloatSpec where
  prec : Nat
  emin : Int
  emax : Int
  subnormals : SubnormalPolicy := .gradual
  prec_pos : 0 < prec
  exp_ordered : emin ≤ emax
  deriving DecidableEq, Repr

namespace FloatSpec

/-- Standard IEEE-754 binary64 (`f64`). -/
def binary64 : FloatSpec where
  prec := 53
  emin := -1074
  emax := 971
  subnormals := .gradual
  prec_pos := by decide
  exp_ordered := by decide

/-- Standard IEEE-754 binary32 (`f32`) with gradual underflow. -/
def binary32 : FloatSpec where
  prec := 24
  emin := -149
  emax := 104
  subnormals := .gradual
  prec_pos := by decide
  exp_ordered := by decide

/-- IEEE-754 binary32 (`f32`) with flush-to-zero permitted for subnormals. -/
def binary32Flush : FloatSpec where
  prec := 24
  emin := -149
  emax := 104
  subnormals := .flushPermitted
  prec_pos := by decide
  exp_ordered := by decide

/-- Standard IEEE-754 binary16 (`f16`) with gradual underflow. -/
def binary16 : FloatSpec where
  prec := 11
  emin := -24
  emax := 5
  subnormals := .gradual
  prec_pos := by decide
  exp_ordered := by decide

/-- IEEE-754 binary16 (`f16`) with flush-to-zero permitted for subnormals. -/
def binary16Flush : FloatSpec where
  prec := 11
  emin := -24
  emax := 5
  subnormals := .flushPermitted
  prec_pos := by decide
  exp_ordered := by decide

/-- TensorFloat-32 (`tf32`): 11-bit precision with binary32 exponent range. -/
def tf32 : FloatSpec where
  prec := 11
  emin := -136
  emax := 117
  subnormals := .gradual
  prec_pos := by decide
  exp_ordered := by decide

/-- TensorFloat-32 (`tf32`) with flush-to-zero permitted for subnormals. -/
def tf32Flush : FloatSpec where
  prec := 11
  emin := -136
  emax := 117
  subnormals := .flushPermitted
  prec_pos := by decide
  exp_ordered := by decide

/-- Brain floating-point (`bf16`): 8-bit precision with binary32 exponent range. -/
def bfloat16 : FloatSpec where
  prec := 8
  emin := -133
  emax := 120
  subnormals := .gradual
  prec_pos := by decide
  exp_ordered := by decide

/-- Replace the subnormal policy while preserving precision and exponent bounds. -/
def withSubnormals (spec : FloatSpec) (policy : SubnormalPolicy) : FloatSpec :=
  { spec with subnormals := policy }

/-- Unit roundoff `u = 2 ^ (-prec) = 1/2 * ulp(1)`. -/
def unitRoundoff (spec : FloatSpec) : Rat := power (-(spec.prec : Int))

/-- Machine epsilon `eps = 2 ^ (1 - prec) = ulp(1) = 2 * u`. -/
def machineEpsilon (spec : FloatSpec) : Rat := power (1 - (spec.prec : Int))

/-- Smallest positive subnormal `2 ^ emin`. -/
def minSubnormal (spec : FloatSpec) : Rat := power spec.emin

/-- Binary exponent of the smallest positive normal number `emin + prec - 1`. -/
def minNormalExponent (spec : FloatSpec) : Int := spec.emin + (spec.prec : Int) - 1

/-- Smallest positive normal number `2 ^ (emin + prec - 1)`. -/
def minNormal (spec : FloatSpec) : Rat := power spec.minNormalExponent

/-- Largest finite representable magnitude `(2 ^ prec - 1) * 2 ^ emax`. -/
def maxFinite (spec : FloatSpec) : Rat := ((2 : Rat) ^ spec.prec - 1) * power spec.emax

/-- Strict overflow threshold `2 ^ (emax + prec)`. -/
def overflowThreshold (spec : FloatSpec) : Rat := power (spec.emax + (spec.prec : Int))

/-- Absolute underflow error term `eta` for a `k`-ULP operation under the format's
subnormal policy. -/
def underflowFloor (spec : FloatSpec) (ulpBound : Rat) : Rat :=
  match spec.subnormals with
  | .gradual => ulpBound * spec.minSubnormal
  | .flushPermitted => max (ulpBound * spec.minSubnormal) spec.minNormal

theorem unitRoundoff_pos (spec : FloatSpec) : (0 : Rat) < spec.unitRoundoff :=
  power_positive _

theorem machineEpsilon_pos (spec : FloatSpec) : (0 : Rat) < spec.machineEpsilon :=
  power_positive _

theorem machineEpsilon_eq_two_mul_unitRoundoff (spec : FloatSpec) :
    spec.machineEpsilon = 2 * spec.unitRoundoff := by
  unfold machineEpsilon unitRoundoff
  have eq : (1 : Int) - (spec.prec : Int) = (-(spec.prec : Int)) + 1 := by omega
  rw [eq, power_succ, Rat.mul_comm]

theorem minSubnormal_pos (spec : FloatSpec) : (0 : Rat) < spec.minSubnormal :=
  power_positive _

theorem minNormal_pos (spec : FloatSpec) : (0 : Rat) < spec.minNormal :=
  power_positive _

theorem minSubnormal_le_minNormal (spec : FloatSpec) : spec.minSubnormal ≤ spec.minNormal := by
  unfold minSubnormal minNormal minNormalExponent
  apply power_mono
  have := spec.prec_pos
  omega

theorem minNormal_eq_half_pow_mul_minSubnormal (spec : FloatSpec) :
    spec.minNormal = ((2 : Rat) ^ (spec.prec - 1)) * spec.minSubnormal := by
  unfold minNormal minNormalExponent minSubnormal
  have eq : spec.emin + (spec.prec : Int) - 1 = ((spec.prec - 1 : Nat) : Int) + spec.emin := by
    have := spec.prec_pos
    omega
  rw [eq, power_add, power_ofNat]

theorem maxFinite_pos (spec : FloatSpec) : (0 : Rat) < spec.maxFinite := by
  unfold maxFinite
  have twoPow : (2 : Nat) ≤ 2 ^ spec.prec := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) spec.prec_pos
    simpa using this
  have coeffPos : (0 : Rat) < (2 : Rat) ^ spec.prec - 1 := by
    have cast : (2 : Rat) ≤ (2 : Rat) ^ spec.prec := by exact_mod_cast twoPow
    grind
  exact Rat.mul_pos coeffPos (power_positive spec.emax)

theorem maxFinite_lt_overflowThreshold (spec : FloatSpec) :
    spec.maxFinite < spec.overflowThreshold := by
  unfold maxFinite overflowThreshold
  rw [power_add, power_ofNat, Rat.mul_comm (power spec.emax)]
  have pos := power_positive spec.emax
  have ltCoeff : (2 : Rat) ^ spec.prec - 1 < (2 : Rat) ^ spec.prec := by grind
  exact Rat.mul_lt_mul_of_pos_right ltCoeff pos

theorem minNormal_le_maxFinite (spec : FloatSpec) : spec.minNormal ≤ spec.maxFinite := by
  rw [minNormal_eq_half_pow_mul_minSubnormal]
  unfold maxFinite minSubnormal
  have powLe : (2 : Nat) ^ (spec.prec - 1) ≤ 2 ^ spec.prec - 1 := by
    have h := spec.prec_pos
    have split : 2 ^ spec.prec = 2 * 2 ^ (spec.prec - 1) := by
      cases hp : spec.prec with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have ge1 : 1 ≤ 2 ^ (spec.prec - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have coeffLe : ((2 : Rat) ^ (spec.prec - 1)) ≤ (2 : Rat) ^ spec.prec - 1 := by
    have h : ((2 ^ (spec.prec - 1) : Nat) : Rat) ≤ ((2 ^ spec.prec - 1 : Nat) : Rat) := by
      exact_mod_cast powLe
    have oneLe : 1 ≤ 2 ^ spec.prec := Nat.one_le_pow _ 2 (by decide)
    have subCast : ((2 ^ spec.prec - 1 : Nat) : Rat) = (2 : Rat) ^ spec.prec - 1 := by
      have : ((2 ^ spec.prec - 1 : Nat) : Rat) + 1 = (2 : Rat) ^ spec.prec := by
        exact_mod_cast Nat.sub_add_cancel oneLe
      grind
    rw [subCast] at h
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using h
  have expLe : power spec.emin ≤ power spec.emax := power_mono spec.exp_ordered
  have nonnegCoeff : (0 : Rat) ≤ (2 : Rat) ^ (spec.prec - 1) :=
    Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 2))
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right coeffLe (power_nonneg spec.emin))
    (Rat.mul_le_mul_of_nonneg_left expLe (Rat.le_trans nonnegCoeff coeffLe))

theorem underflowFloor_nonneg (spec : FloatSpec) {ulpBound : Rat} (nonneg : 0 ≤ ulpBound) :
    0 ≤ spec.underflowFloor ulpBound := by
  unfold underflowFloor
  cases spec.subnormals with
  | gradual => exact Rat.mul_nonneg nonneg (Rat.le_of_lt spec.minSubnormal_pos)
  | flushPermitted =>
      exact Rat.le_trans (Rat.le_of_lt spec.minNormal_pos) (rat_le_max_right _ _)

/-- Finite values representable in `spec`: `significand * 2 ^ exponent` with
`|significand| < 2 ^ prec` and `emin <= exponent <= emax`. -/
def FiniteValue (spec : FloatSpec) (value : Rat) : Prop :=
  ∃ (significand exponent : Int),
    significand.natAbs < 2 ^ spec.prec ∧
      spec.emin ≤ exponent ∧
      exponent ≤ spec.emax ∧
      value = significand * power exponent

@[trust_claim] theorem finite_power (spec : FloatSpec) (exponent : Int)
    (lower : spec.emin ≤ exponent) (upper : exponent ≤ spec.emax) :
    spec.FiniteValue (power exponent) := by
  have oneLt : (1 : Nat) < 2 ^ spec.prec := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) spec.prec_pos
    omega
  refine ⟨1, exponent, oneLt, lower, upper, ?_⟩
  simp

@[trust_claim] theorem finite_zero (spec : FloatSpec) : spec.FiniteValue 0 := by
  have zeroLt : (0 : Nat) < 2 ^ spec.prec := Nat.pow_pos (by decide : 0 < 2)
  refine ⟨0, spec.emin, zeroLt, Int.le_refl _, spec.exp_ordered, ?_⟩
  simp

@[trust_claim] theorem finite_neg {spec : FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value) : spec.FiniteValue (-value) := by
  obtain ⟨significand, exponent, small, lower, upper, rfl⟩ := finite
  refine ⟨-significand, exponent, by simpa using small, lower, upper, ?_⟩
  simp [Rat.neg_mul]

@[trust_claim] theorem finite_maximum (spec : FloatSpec) : spec.FiniteValue spec.maxFinite := by
  have small : ((2 : Int) ^ spec.prec - 1).natAbs < 2 ^ spec.prec := by
    have pos : (1 : Int) ≤ (2 : Int) ^ spec.prec := by
      exact_mod_cast Nat.one_le_pow spec.prec 2 (by decide)
    have nonneg : 0 ≤ (2 : Int) ^ spec.prec - 1 := by omega
    have eq : (((2 : Int) ^ spec.prec - 1).natAbs : Int) = (2 : Int) ^ spec.prec - 1 :=
      Int.natAbs_of_nonneg nonneg
    have cast : ((2 ^ spec.prec : Nat) : Int) = (2 : Int) ^ spec.prec := by
      exact_mod_cast rfl
    omega
  refine ⟨(2 : Int) ^ spec.prec - 1, spec.emax, small, spec.exp_ordered, Int.le_refl _, ?_⟩
  unfold maxFinite
  simp only [Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat]

@[trust_claim] theorem finite_abs_le_maxFinite {spec : FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value) : value.abs ≤ spec.maxFinite := by
  obtain ⟨significand, exponent, small, _lower, upper, rfl⟩ := finite
  have absVal : ((significand : Rat) * power exponent).abs =
      (significand.natAbs : Rat) * power exponent := by
    by_cases h : 0 ≤ significand
    · have prodNonneg : (0 : Rat) ≤ (significand : Rat) * power exponent :=
        Rat.mul_nonneg (Rat.intCast_nonneg.mpr h) (power_nonneg exponent)
      rw [Rat.abs_of_nonneg prodNonneg, ← Rat.intCast_natCast, Int.natAbs_of_nonneg h]
    · have negNonneg : 0 ≤ -significand := by omega
      have prodNonneg : (0 : Rat) ≤ ((-significand : Int) : Rat) * power exponent :=
        Rat.mul_nonneg (Rat.intCast_nonneg.mpr negNonneg) (power_nonneg exponent)
      have negEq : -((significand : Rat) * power exponent) =
          ((-significand : Int) : Rat) * power exponent := by
        rw [Rat.intCast_neg, Rat.neg_mul]
      rw [← Rat.abs_neg, negEq, Rat.abs_of_nonneg prodNonneg, ← Rat.intCast_natCast]
      congr 2
      omega
  rw [absVal]
  have coeffLe : (significand.natAbs : Rat) ≤ (2 : Rat) ^ spec.prec - 1 := by
    have natLe : significand.natAbs ≤ 2 ^ spec.prec - 1 := by omega
    have oneLe : 1 ≤ 2 ^ spec.prec := Nat.one_le_pow _ 2 (by decide)
    have cast : (significand.natAbs : Rat) ≤ ((2 ^ spec.prec - 1 : Nat) : Rat) := by
      exact_mod_cast natLe
    have subCast : ((2 ^ spec.prec - 1 : Nat) : Rat) = (2 : Rat) ^ spec.prec - 1 := by
      have : ((2 ^ spec.prec - 1 : Nat) : Rat) + 1 = (2 : Rat) ^ spec.prec := by
        exact_mod_cast Nat.sub_add_cancel oneLe
      grind
    rwa [subCast] at cast
  have expLe : power exponent ≤ power spec.emax := power_mono upper
  unfold maxFinite
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right coeffLe (power_nonneg exponent))
    (Rat.mul_le_mul_of_nonneg_left expLe (Rat.le_trans Rat.natCast_nonneg coeffLe))

@[trust_claim] theorem finite_below_overflow {spec : FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value) : value < spec.overflowThreshold := by
  have absLe := finite_abs_le_maxFinite finite
  have valLe : value ≤ value.abs := rat_le_abs value
  have ltMax := maxFinite_lt_overflowThreshold spec
  exact Rat.not_le.mp fun rev => Rat.not_le.mpr ltMax (Rat.le_trans rev (Rat.le_trans valLe absLe))

@[trust_claim] theorem finite_abs_below_overflow {spec : FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value) : value.abs < spec.overflowThreshold := by
  have absLe := finite_abs_le_maxFinite finite
  have ltMax := maxFinite_lt_overflowThreshold spec
  exact Rat.not_le.mp fun rev => Rat.not_le.mpr ltMax (Rat.le_trans rev absLe)

/-- A positive finite value strictly below one has at least a `2 ^ emin` gap to one. -/
@[trust_claim] theorem FiniteValue.below_one {spec : FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value)
    (positive : 0 < value) (below : value < 1) : value ≤ 1 - power spec.emin := by
  obtain ⟨significand, exponent, _small, lower, _upper, rfl⟩ := finite
  by_cases nonnegative : 0 ≤ exponent
  · simp only [power, nonnegative, ↓reduceIte] at positive below ⊢
    have powerPositive : (0 : Rat) < 2 ^ exponent.toNat :=
      Rat.pow_pos (by decide : (0 : Rat) < 2)
    have powerAbove : (1 : Rat) ≤ 2 ^ exponent.toNat := by
      exact_mod_cast Nat.one_le_pow exponent.toNat 2 (by decide)
    have significandPositive : 0 < significand := by
      have asRat : (0 : Rat) < significand := by
        apply Classical.byContradiction
        intro nonpositive
        have : (significand : Rat) ≤ 0 := Rat.not_lt.mp nonpositive
        have : (significand : Rat) * 2 ^ exponent.toNat ≤ 0 := by
          simpa using Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt powerPositive)
        exact (Rat.not_le.mpr positive) this
      exact_mod_cast asRat
    have significandAbove : (1 : Rat) ≤ significand := by
      exact_mod_cast (show 1 ≤ significand by omega)
    have multiplied := Rat.mul_le_mul_of_nonneg_right significandAbove (Rat.le_of_lt powerPositive)
    have resultAbove : (1 : Rat) ≤ significand * 2 ^ exponent.toNat :=
      Rat.le_trans powerAbove (by simpa using multiplied)
    exact False.elim ((Rat.not_le.mpr below) resultAbove)
  · have denominatorPositive : (0 : Rat) < 2 ^ exponent.natAbs :=
      Rat.pow_pos (by decide : (0 : Rat) < 2)
    have valueForm : (significand : Rat) * power exponent = significand / 2 ^ exponent.natAbs := by
      simp only [power, nonnegative, ↓reduceIte]
      grind
    rw [valueForm] at positive below ⊢
    have numeratorBelow : (significand : Rat) < ((2 ^ exponent.natAbs : Nat) : Rat) := by
      simpa only [Rat.natCast_pow, Rat.natCast_ofNat, Rat.one_mul] using
        (Rat.div_lt_iff denominatorPositive).mp below
    have integralBelow : significand < (2 ^ exponent.natAbs : Nat) := by
      exact_mod_cast numeratorBelow
    have integralGap : significand ≤ ((2 ^ exponent.natAbs : Nat) : Int) - 1 := by omega
    have oneBelow : (significand : Rat) ≤ (2 ^ exponent.natAbs : Rat) - 1 := by
      have converted := Rat.intCast_le_intCast.mpr integralGap
      simpa only [Rat.intCast_sub, Rat.intCast_natCast, Rat.natCast_pow, Rat.natCast_ofNat,
        Rat.intCast_one] using converted
    have inversePositive : (0 : Rat) < (2 ^ exponent.natAbs : Rat)⁻¹ :=
      Rat.inv_pos.mpr denominatorPositive
    have initialUpper := Rat.mul_le_mul_of_nonneg_right oneBelow (Rat.le_of_lt inversePositive)
    have firstBound : (significand : Rat) / 2 ^ exponent.natAbs ≤ 1 - 1 / 2 ^ exponent.natAbs := by
      grind
    have stepBound : power spec.emin ≤ 1 / 2 ^ exponent.natAbs := by
      have eqPow : (1 : Rat) / 2 ^ exponent.natAbs = power exponent := by
        simp only [power, nonnegative, ↓reduceIte]
      rw [eqPow]
      exact power_mono lower
    grind

/-- Distance-minimal rounding among the finite value set of `spec`. -/
def Nearest (spec : FloatSpec) (exact : Real) (rounded : Rat) : Prop :=
  spec.FiniteValue rounded ∧
    ∀ candidate,
      spec.FiniteValue candidate →
        le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
          (Probability.Analysis.Real.abs (sub (selection.ofRat candidate) exact))

@[trust_claim] theorem Nearest.lower {spec : FloatSpec} {exact : Real} {rounded boundary : Rat}
    (nearest : spec.Nearest exact rounded) (finite : spec.FiniteValue boundary)
    (bounded : le (selection.ofRat boundary) exact) :
    le (selection.ofRat boundary) (selection.ofRat rounded) := by
  apply Classical.byContradiction
  intro outside
  have below := lt_of_not_le outside
  have roundedBelow : le (selection.ofRat rounded) exact := le_trans below.1 bounded
  have compared := nearest.2 boundary finite
  rw [Probability.Analysis.Real.abs_sub_comm,
    Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative roundedBelow),
    Probability.Analysis.Real.abs_sub_comm,
    Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative bounded), sub_eq_add_neg,
    sub_eq_add_neg, add_le_add_left_iff, neg_le_neg_iff] at compared
  exact outside compared

@[trust_claim] theorem Nearest.upper {spec : FloatSpec} {exact : Real} {rounded boundary : Rat}
    (nearest : spec.Nearest exact rounded) (finite : spec.FiniteValue boundary)
    (bounded : le exact (selection.ofRat boundary)) :
    le (selection.ofRat rounded) (selection.ofRat boundary) := by
  apply Classical.byContradiction
  intro outside
  have above := lt_of_not_le outside
  have roundedAbove : le exact (selection.ofRat rounded) := le_trans bounded above.1
  have compared := nearest.2 boundary finite
  rw [Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative roundedAbove),
    Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative bounded), sub_eq_add_neg,
    sub_eq_add_neg, add_le_add_right_iff] at compared
  exact outside compared

@[trust_claim] theorem Nearest.exact {spec : FloatSpec} {value rounded : Rat}
    (nearest : spec.Nearest (selection.ofRat value) rounded) (finite : spec.FiniteValue value) :
    rounded = value := by
  apply ofRat_injective
  exact le_antisymm (nearest.upper finite (le_refl _)) (nearest.lower finite (le_refl _))

theorem nearest_self {spec : FloatSpec} {value : Rat} (finite : spec.FiniteValue value) :
    spec.Nearest (selection.ofRat value) value := by
  refine ⟨finite, ?_⟩
  intro candidate _
  rw [sub_self, Probability.Analysis.Real.abs_zero]
  exact Probability.Analysis.Real.abs_nonnegative _

private noncomputable def finiteCandidates (spec : FloatSpec) : List Rat :=
  let expCount : Nat := (spec.emax - spec.emin + 1).toNat
  let sigCount : Nat := 2 ^ (spec.prec + 1) - 1
  let maxSig : Int := (2 : Int) ^ spec.prec - 1
  (List.range expCount).flatMap fun (exponent : Nat) =>
    (List.range sigCount).map fun (significand : Nat) =>
      (((significand : Int) - maxSig : Int) : Rat) * power ((exponent : Int) + spec.emin)

private theorem mem_finiteCandidates (spec : FloatSpec) {value : Rat} :
    value ∈ finiteCandidates spec ↔ spec.FiniteValue value := by
  have expOrdered := spec.exp_ordered
  have precPos := spec.prec_pos
  have twoPowPos : (1 : Nat) ≤ 2 ^ spec.prec := Nat.one_le_pow _ 2 (by decide)
  have twoPowSucc : 2 ^ (spec.prec + 1) = 2 * 2 ^ spec.prec := by
    rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro member
    obtain ⟨exponent, exponentMember, significand, significandMember, rfl⟩ :
        ∃ exponent ∈ List.range (spec.emax - spec.emin + 1).toNat,
          ∃ significand ∈ List.range (2 ^ (spec.prec + 1) - 1),
            (((significand : Int) - ((2 : Int) ^ spec.prec - 1) : Int) : Rat) *
              power ((exponent : Int) + spec.emin) = value := by
      simpa only [finiteCandidates, List.mem_flatMap, List.mem_map] using member
    have exponentBound := List.mem_range.mp exponentMember
    have significandBound := List.mem_range.mp significandMember
    have castPow : ((2 ^ spec.prec : Nat) : Int) = (2 : Int) ^ spec.prec := by
      exact_mod_cast rfl
    refine ⟨(significand : Int) - ((2 : Int) ^ spec.prec - 1), (exponent : Int) + spec.emin,
      ?_, by omega, by omega, rfl⟩
    omega
  · rintro ⟨significand, exponent, small, lower, upper, form⟩
    let maxSig : Int := (2 : Int) ^ spec.prec - 1
    let exponentIndex := (exponent - spec.emin).toNat
    let significandIndex := (significand + maxSig).toNat
    have castPow : ((2 ^ spec.prec : Nat) : Int) = (2 : Int) ^ spec.prec := by
      exact_mod_cast rfl
    have exponentForm : (exponentIndex : Int) + spec.emin = exponent := by
      have := Int.toNat_of_nonneg (show 0 ≤ exponent - spec.emin by omega)
      dsimp [exponentIndex]
      omega
    have significandForm : (significandIndex : Int) - maxSig = significand := by
      have nonneg : 0 ≤ significand + maxSig := by
        dsimp [maxSig]
        omega
      have := Int.toNat_of_nonneg nonneg
      dsimp [significandIndex]
      omega
    have sigBound : significandIndex < 2 ^ (spec.prec + 1) - 1 := by
      dsimp [significandIndex, maxSig]
      omega
    apply List.mem_flatMap.mpr
    refine ⟨exponentIndex, List.mem_range.mpr (by dsimp [exponentIndex]; omega),
      List.mem_map.mpr ?_⟩
    refine ⟨significandIndex, List.mem_range.mpr sigBound, ?_⟩
    dsimp only [maxSig] at significandForm ⊢
    rw [significandForm, exponentForm]
    exact form.symm

private theorem finite_list_minimum (cost : Rat → Real) (values : List Rat)
    (nonempty : ∃ value, value ∈ values) :
    ∃ selected, selected ∈ values ∧ ∀ value, value ∈ values → le (cost selected) (cost value) := by
  induction values with
  | nil => obtain ⟨value, member⟩ := nonempty; cases member
  | cons head tail induction =>
      by_cases empty : tail = []
      · subst tail
        refine ⟨head, by simp, ?_⟩
        intro value member
        have same : value = head := by simpa only [List.mem_singleton] using member
        subst value
        exact le_refl _
      · obtain ⟨selected, member, minimum⟩ := induction (List.exists_mem_of_ne_nil tail empty)
        rcases le_total (cost head) (cost selected) with before | after
        · refine ⟨head, by simp, ?_⟩
          intro value found
          rcases List.mem_cons.mp found with same | inTail
          · subst value; exact le_refl _
          · exact le_trans before (minimum value inTail)
        · refine ⟨selected, List.mem_cons_of_mem head member, ?_⟩
          intro value found
          rcases List.mem_cons.mp found with same | inTail
          · subst value; exact after
          · exact minimum value inTail

@[trust_claim] theorem nearest_exists (spec : FloatSpec) (exact : Real) :
    ∃ rounded, spec.Nearest exact rounded := by
  obtain ⟨rounded, member, minimum⟩ := finite_list_minimum
    (fun value => Probability.Analysis.Real.abs (sub (selection.ofRat value) exact))
    (finiteCandidates spec) ⟨0, (mem_finiteCandidates spec).mpr spec.finite_zero⟩
  exact ⟨rounded, (mem_finiteCandidates spec).mp member,
    fun candidate finite => minimum candidate ((mem_finiteCandidates spec).mpr finite)⟩

private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases smaller : ∃ m, m < n ∧ P m
      · obtain ⟨m, hm, hpm⟩ := smaller
        exact ih m hm hpm
      · exact ⟨n, hn, fun m hm hpm => smaller ⟨m, hm, hpm⟩⟩

theorem exists_binade (spec : FloatSpec) {x : Real}
    (normal : le (selection.ofRat spec.minNormal) x)
    (below : lt x (selection.ofRat spec.overflowThreshold)) :
    ∃ e : Int, spec.emin ≤ e ∧ e ≤ spec.emax ∧
      le (selection.ofRat (power (e + (spec.prec : Int) - 1))) x ∧
      lt x (selection.ofRat (power (e + (spec.prec : Int)))) := by
  let count : Nat := (spec.emax - spec.emin).toNat + 1
  have existsAbove : ∃ k : Nat, k < count ∧
      lt x (selection.ofRat (power (spec.emin + (k : Int) + (spec.prec : Int)))) := by
    refine ⟨(spec.emax - spec.emin).toNat, by omega, ?_⟩
    have expEq : spec.emin + ((spec.emax - spec.emin).toNat : Int) + (spec.prec : Int) =
        spec.emax + (spec.prec : Int) := by
      have := spec.exp_ordered
      omega
    unfold overflowThreshold at below
    simpa only [expEq] using below
  obtain ⟨k, ⟨kLt, xLt⟩, kLeast⟩ := exists_least_nat existsAbove
  refine ⟨spec.emin + (k : Int), by omega, by have := spec.exp_ordered; omega, ?_, xLt⟩
  cases k with
  | zero =>
      have eq : spec.emin + ((0 : Nat) : Int) + (spec.prec : Int) - 1 = spec.minNormalExponent := by
        unfold minNormalExponent; omega
      unfold minNormal at normal
      simpa only [eq] using normal
  | succ j =>
      have notLt : ¬ lt x (selection.ofRat (power (spec.emin + (j : Int) + (spec.prec : Int)))) := by
        intro hLt
        exact kLeast j (by omega) ⟨by omega, hLt⟩
      have ge : le (selection.ofRat (power (spec.emin + (j : Int) + (spec.prec : Int)))) x :=
        le_of_not_lt notLt
      have eq : spec.emin + ((j + 1 : Nat) : Int) + (spec.prec : Int) - 1 =
          spec.emin + (j : Int) + (spec.prec : Int) := by omega
      simpa only [eq] using ge

/-- The ULP exponent of an exact real in `spec`: `emin` in the subnormal range,
the unique normal binade exponent in `[minNormal, overflowThreshold)`, and
`emax` at or above `overflowThreshold`. -/
noncomputable def ulpExponent (spec : FloatSpec) (exact : Real) : Int := by
  classical
  let mag := Probability.Analysis.Real.abs exact
  exact if hSub : lt mag (selection.ofRat spec.minNormal) then spec.emin
    else if hFin : lt mag (selection.ofRat spec.overflowThreshold) then
      Classical.choose (exists_binade spec (le_of_not_lt hSub) hFin)
    else spec.emax

/-- Unit in the last place `ulp_spec(exact) = 2 ^ ulpExponent(exact)`. -/
noncomputable def ulp (spec : FloatSpec) (exact : Real) : Rat :=
  power (spec.ulpExponent exact)

theorem ulp_pos (spec : FloatSpec) (exact : Real) : (0 : Rat) < spec.ulp exact :=
  power_positive _

theorem ulpExponent_bounds (spec : FloatSpec) (exact : Real) :
    spec.emin ≤ spec.ulpExponent exact ∧ spec.ulpExponent exact ≤ spec.emax := by
  classical
  unfold ulpExponent
  dsimp only
  split
  · exact ⟨Int.le_refl _, spec.exp_ordered⟩
  · split
    · rename_i hSub hFin
      have hSpec := Classical.choose_spec (exists_binade spec (le_of_not_lt hSub) hFin)
      exact ⟨hSpec.1, hSpec.2.1⟩
    · exact ⟨spec.exp_ordered, Int.le_refl _⟩

theorem ulp_eq_minSubnormal {spec : FloatSpec} {exact : Real}
    (subnormal : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.minNormal)) :
    spec.ulp exact = spec.minSubnormal := by
  classical
  unfold ulp ulpExponent minSubnormal
  simp only [subnormal, ↓reduceDIte]

theorem ulp_binade_spec {spec : FloatSpec} {exact : Real}
    (normal : le (selection.ofRat spec.minNormal) (Probability.Analysis.Real.abs exact))
    (below : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.overflowThreshold)) :
    le (selection.ofRat (power (spec.ulpExponent exact + (spec.prec : Int) - 1)))
        (Probability.Analysis.Real.abs exact) ∧
      lt (Probability.Analysis.Real.abs exact)
        (selection.ofRat (power (spec.ulpExponent exact + (spec.prec : Int)))) := by
  classical
  have notSub : ¬ lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.minNormal) :=
    fun h => lt_irrefl _ (lt_of_lt_of_le h normal)
  unfold ulpExponent
  simp only [notSub, ↓reduceDIte, below]
  have hSpec := Classical.choose_spec (exists_binade spec (le_of_not_lt notSub) below)
  exact ⟨hSpec.2.2.1, hSpec.2.2.2⟩

@[trust_claim] theorem ulp_le_machineEpsilon_mul {spec : FloatSpec} {exact : Real}
    (normal : le (selection.ofRat spec.minNormal) (Probability.Analysis.Real.abs exact))
    (below : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.overflowThreshold)) :
    le (selection.ofRat (spec.ulp exact))
      (mul (selection.ofRat spec.machineEpsilon) (Probability.Analysis.Real.abs exact)) := by
  have binade := spec.ulp_binade_spec normal below
  have scaleEq : spec.ulp exact =
      spec.machineEpsilon * power (spec.ulpExponent exact + (spec.prec : Int) - 1) := by
    unfold ulp machineEpsilon
    rw [← power_add]
    congr 1
    omega
  rw [scaleEq, ofRat_mul]
  exact mul_le_mul_nonnegative_left binade.1
    (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt spec.machineEpsilon_pos))

private theorem exists_nat_floor_in_grid {x : Real} {q : Rat} {bound : Nat}
    (qPos : 0 < q) (nonneg : le zero x) (below : lt x (selection.ofRat ((bound : Rat) * q))) :
    ∃ m : Nat, m < bound ∧
      le (selection.ofRat ((m : Rat) * q)) x ∧
      lt x (selection.ofRat ((((m + 1 : Nat) : Rat)) * q)) := by
  have existsAbove : ∃ n : Nat, lt x (selection.ofRat ((n : Rat) * q)) := ⟨bound, below⟩
  obtain ⟨n, nAbove, nLeast⟩ := exists_least_nat existsAbove
  cases n with
  | zero =>
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, ofRat_zero] at nAbove
      exact False.elim (lt_irrefl zero (lt_of_le_of_lt nonneg nAbove))
  | succ m =>
      have mLe : le (selection.ofRat ((m : Rat) * q)) x :=
        le_of_not_lt (nLeast m (Nat.lt_succ_self m))
      have mLt : m < bound := by
        by_cases h : m < bound
        · exact h
        · have boundLe : bound ≤ m := Nat.le_of_not_lt h
          have boundLeRat : (bound : Rat) * q ≤ (m : Rat) * q :=
            Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast boundLe) (Rat.le_of_lt qPos)
          have xLtM : lt x (selection.ofRat ((m : Rat) * q)) :=
            lt_of_lt_of_le below ((ofRat_le_iff _ _).mpr boundLeRat)
          exact False.elim (lt_irrefl x (lt_of_lt_of_le xLtM mLe))
      exact ⟨m, mLt, mLe, nAbove⟩

private theorem nearest_grid_half_step {spec : FloatSpec} {x : Real} {lo hi : Rat}
    (loFin : spec.FiniteValue lo) (hiFin : spec.FiniteValue hi)
    (loLe : le (selection.ofRat lo) x) (hiGe : le x (selection.ofRat hi))
    {rounded : Rat} (nearest : spec.Nearest x rounded) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) x))
      (selection.ofRat ((hi - lo) / 2)) := by
  let mid : Real := selection.ofRat ((lo + hi) / 2)
  have loSub : sub x (selection.ofRat lo) =
      Probability.Analysis.Real.abs (sub (selection.ofRat lo) x) := by
    rw [Probability.Analysis.Real.abs_sub_comm,
      Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative loLe)]
  have hiSub : sub (selection.ofRat hi) x =
      Probability.Analysis.Real.abs (sub (selection.ofRat hi) x) := by
    rw [Probability.Analysis.Real.abs_of_nonnegative (sub_nonnegative hiGe)]
  rcases le_total x mid with leftHalf | rightHalf
  · have dLo := nearest.2 lo loFin
    rw [← loSub] at dLo
    have bound : le (sub x (selection.ofRat lo)) (selection.ofRat ((hi - lo) / 2)) := by
      have shifted := (add_le_add_right_iff (shift := neg (selection.ofRat lo))).mpr leftHalf
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← ofRat_sub] at shifted
      have arith : (lo + hi) / 2 - lo = (hi - lo) / 2 := by grind
      rwa [arith] at shifted
    exact le_trans dLo bound
  · have dHi := nearest.2 hi hiFin
    rw [← hiSub] at dHi
    have bound : le (sub (selection.ofRat hi) x) (selection.ofRat ((hi - lo) / 2)) := by
      have shifted := (add_le_add_left_iff (shift := selection.ofRat hi)).mpr
        (neg_le_neg_iff.mpr rightHalf)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← ofRat_sub] at shifted
      have arith : hi - (lo + hi) / 2 = (hi - lo) / 2 := by grind
      rwa [arith] at shifted
    exact le_trans dHi bound

private theorem nearest_neg_symm {spec : FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded) : spec.Nearest (neg exact) (-rounded) := by
  refine ⟨finite_neg nearest.1, ?_⟩
  intro candidate candFin
  have h := nearest.2 (-candidate) (finite_neg candFin)
  have lhs : Probability.Analysis.Real.abs (sub (selection.ofRat (-rounded)) (neg exact)) =
      Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact) := by
    rw [ofRat_neg, sub_eq_add_neg, neg_neg, sub_eq_add_neg,
      ← Probability.Analysis.Real.abs_neg (add (neg (selection.ofRat rounded)) exact),
      neg_add, neg_neg]
  have rhs : Probability.Analysis.Real.abs (sub (selection.ofRat candidate) (neg exact)) =
      Probability.Analysis.Real.abs (sub (selection.ofRat (-candidate)) exact) := by
    rw [ofRat_neg, sub_eq_add_neg, sub_eq_add_neg, neg_neg,
      ← Probability.Analysis.Real.abs_neg (add (selection.ofRat candidate) exact), neg_add]
  rw [lhs, rhs]
  exact h

private theorem nearest_half_ulp_nonneg {spec : FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded) (nonneg : le zero exact)
    (bounded : le exact (selection.ofRat spec.maxFinite)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (selection.ofRat ((1 / 2) * spec.ulp exact)) := by
  have absEq : Probability.Analysis.Real.abs exact = exact :=
    Probability.Analysis.Real.abs_of_nonnegative nonneg
  by_cases subnormal : lt exact (selection.ofRat spec.minNormal)
  · have ulpEq : spec.ulp exact = spec.minSubnormal :=
      spec.ulp_eq_minSubnormal (by rwa [absEq])
    rw [ulpEq]
    have below : lt exact (selection.ofRat (((2 ^ (spec.prec - 1) : Nat) : Rat) * spec.minSubnormal)) := by
      have eq : ((2 ^ (spec.prec - 1) : Nat) : Rat) * spec.minSubnormal = spec.minNormal := by
        rw [spec.minNormal_eq_half_pow_mul_minSubnormal]
        simp only [Rat.natCast_pow, Rat.natCast_ofNat]
      rwa [eq]
    obtain ⟨m, mLt, loLe, hiGt⟩ :=
      exists_nat_floor_in_grid spec.minSubnormal_pos nonneg below
    have twoPowSplit : 2 ^ spec.prec = 2 * 2 ^ (spec.prec - 1) := by
      have := spec.prec_pos
      cases hp : spec.prec with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have oneLeHalf : 1 ≤ 2 ^ (spec.prec - 1) := Nat.one_le_pow _ 2 (by decide)
    have loFin : spec.FiniteValue ((m : Rat) * spec.minSubnormal) := by
      refine ⟨m, spec.emin, by simp only [Int.natAbs_natCast]; omega,
        Int.le_refl _, spec.exp_ordered, ?_⟩
      simp [minSubnormal, Rat.intCast_natCast]
    have hiFin : spec.FiniteValue (((m + 1 : Nat) : Rat) * spec.minSubnormal) := by
      refine ⟨(m + 1 : Nat), spec.emin, by simp only [Int.natAbs_natCast]; omega,
        Int.le_refl _, spec.exp_ordered, ?_⟩
      simp [minSubnormal, Rat.intCast_natCast]
    have step := nearest_grid_half_step loFin hiFin loLe hiGt.1 nearest
    have width : ((((m + 1 : Nat) : Rat) * spec.minSubnormal) - ((m : Rat) * spec.minSubnormal)) / 2 =
        (1 / 2) * spec.minSubnormal := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      grind
    rwa [width] at step
  · have normal : le (selection.ofRat spec.minNormal) exact := le_of_not_lt subnormal
    have belowOverflow : lt exact (selection.ofRat spec.overflowThreshold) :=
      lt_of_le_of_lt bounded ((ofRat_lt_iff _ _).mpr spec.maxFinite_lt_overflowThreshold)
    have binade := spec.ulp_binade_spec (by rwa [absEq]) (by rwa [absEq])
    have expBounds := spec.ulpExponent_bounds exact
    let e := spec.ulpExponent exact
    have belowGrid : lt exact (selection.ofRat (((2 ^ spec.prec : Nat) : Rat) * power e)) := by
      have eq : ((2 ^ spec.prec : Nat) : Rat) * power e = power (e + (spec.prec : Int)) := by
        rw [power_add, power_ofNat, Rat.mul_comm]
        simp only [Rat.natCast_pow, Rat.natCast_ofNat]
      rw [eq]
      simpa only [absEq] using binade.2
    obtain ⟨m, mLt, loLe, hiGt⟩ :=
      exists_nat_floor_in_grid (power_positive e) nonneg belowGrid
    have loFin : spec.FiniteValue ((m : Rat) * power e) := by
      refine ⟨m, e, by simpa only [Int.natAbs_natCast] using mLt,
        expBounds.1, expBounds.2, ?_⟩
      simp [Rat.intCast_natCast]
    by_cases top : m + 1 < 2 ^ spec.prec
    · have hiFin : spec.FiniteValue (((m + 1 : Nat) : Rat) * power e) := by
        refine ⟨(m + 1 : Nat), e, by simpa only [Int.natAbs_natCast] using top,
          expBounds.1, expBounds.2, ?_⟩
        simp [Rat.intCast_natCast]
      have step := nearest_grid_half_step loFin hiFin loLe hiGt.1 nearest
      have width : ((((m + 1 : Nat) : Rat) * power e) - ((m : Rat) * power e)) / 2 =
          (1 / 2) * spec.ulp exact := by
        unfold ulp
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rwa [width] at step
    · have mEq : m = 2 ^ spec.prec - 1 := by omega
      have oneLe : 1 ≤ 2 ^ spec.prec := Nat.one_le_pow _ 2 (by decide)
      by_cases maxExp : e = spec.emax
      · have loEqMax : (m : Rat) * power e = spec.maxFinite := by
          unfold maxFinite
          rw [mEq, maxExp]
          have subCast : ((2 ^ spec.prec - 1 : Nat) : Rat) = (2 : Rat) ^ spec.prec - 1 := by
            have : ((2 ^ spec.prec - 1 : Nat) : Rat) + 1 = (2 : Rat) ^ spec.prec := by
              exact_mod_cast Nat.sub_add_cancel oneLe
            grind
          rw [subCast]
        have eqMax : exact = selection.ofRat spec.maxFinite :=
          le_antisymm bounded (by rwa [← loEqMax])
        have roundedEq : rounded = spec.maxFinite := by
          rw [eqMax] at nearest
          exact nearest.exact spec.finite_maximum
        rw [eqMax, roundedEq, sub_self, Probability.Analysis.Real.abs_zero, ← ofRat_zero]
        exact (ofRat_le_iff _ _).mpr
          (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (spec.ulp_pos _)))
      · have eNextLe : e + 1 ≤ spec.emax := by omega
        have hiValEq : (((m + 1 : Nat) : Rat) * power e) =
            ((2 ^ (spec.prec - 1) : Nat) : Rat) * power (e + 1) := by
          have mSucc : m + 1 = 2 ^ spec.prec := by omega
          have twoPowSplit : 2 ^ spec.prec = 2 ^ (spec.prec - 1) * 2 := by
            have := spec.prec_pos
            cases hp : spec.prec with
            | zero => omega
            | succ k => simp [Nat.pow_succ]
          rw [mSucc, twoPowSplit, Rat.natCast_mul, power_succ]
          grind
        have hiFin : spec.FiniteValue (((m + 1 : Nat) : Rat) * power e) := by
          rw [hiValEq]
          have halfLt : 2 ^ (spec.prec - 1) < 2 ^ spec.prec := by
            have := spec.prec_pos
            have : 2 ^ spec.prec = 2 * 2 ^ (spec.prec - 1) := by
              cases hp : spec.prec with
              | zero => omega
              | succ k => simp [Nat.pow_succ, Nat.mul_comm]
            have : 1 ≤ 2 ^ (spec.prec - 1) := Nat.one_le_pow _ 2 (by decide)
            omega
          refine ⟨(2 ^ (spec.prec - 1) : Nat), e + 1, by simpa only [Int.natAbs_natCast] using halfLt,
            by omega, eNextLe, ?_⟩
          simp
        have step := nearest_grid_half_step loFin hiFin loLe hiGt.1 nearest
        have width : ((((m + 1 : Nat) : Rat) * power e) - ((m : Rat) * power e)) / 2 =
            (1 / 2) * spec.ulp exact := by
          unfold ulp
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
          grind
        rwa [width] at step

theorem ulp_neg (spec : FloatSpec) (exact : Real) : spec.ulp (neg exact) = spec.ulp exact := by
  classical
  unfold ulp ulpExponent
  simp only [Probability.Analysis.Real.abs_neg]

/-- Fundamental 0.5-ULP rounding error theorem for nearest rounding in any `FloatSpec`. -/
@[trust_claim] theorem Nearest.half_ulp_bound {spec : FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded)
    (bounded : le (Probability.Analysis.Real.abs exact) (selection.ofRat spec.maxFinite)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (selection.ofRat ((1 / 2) * spec.ulp exact)) := by
  by_cases nonneg : le zero exact
  · rw [Probability.Analysis.Real.abs_of_nonnegative nonneg] at bounded
    exact nearest_half_ulp_nonneg nearest nonneg bounded
  · have nonpos : le exact zero := le_of_lt (lt_of_not_le nonneg)
    have negNonneg : le zero (neg exact) := neg_nonnegative_iff.mpr nonpos
    rw [Probability.Analysis.Real.abs_of_nonpositive nonpos] at bounded
    have reflected := nearest_half_ulp_nonneg (nearest_neg_symm nearest) negNonneg bounded
    rw [ulp_neg] at reflected
    have eqDist :
        Probability.Analysis.Real.abs (sub (selection.ofRat (-rounded)) (neg exact)) =
          Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact) := by
      rw [ofRat_neg, sub_eq_add_neg, neg_neg, sub_eq_add_neg,
        ← Probability.Analysis.Real.abs_neg (add (neg (selection.ofRat rounded)) exact),
        neg_add, neg_neg]
    rwa [eqDist] at reflected

/-- A rounded value `rounded` satisfies a `k`-ULP error specification for `exact` in `spec`.
Under `flushPermitted`, subnormal exact magnitudes (`|exact| < minNormal`) may also flush
to `0`. -/
def WithinULP (spec : FloatSpec) (ulpBound : Rat) (exact : Real) (rounded : Rat) : Prop :=
  0 ≤ ulpBound ∧
    spec.FiniteValue rounded ∧
    (le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
        (selection.ofRat (ulpBound * spec.ulp exact)) ∨
      (spec.subnormals = .flushPermitted ∧
        lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.minNormal) ∧
        rounded = 0))

@[trust_claim] theorem WithinULP.of_nearest {spec : FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded)
    (bounded : le (Probability.Analysis.Real.abs exact) (selection.ofRat spec.maxFinite)) :
    spec.WithinULP (1 / 2) exact rounded :=
  ⟨by decide +kernel, nearest.1, Or.inl (nearest.half_ulp_bound bounded)⟩

theorem WithinULP.mono {spec : FloatSpec} {bound larger : Rat} {exact : Real} {rounded : Rat}
    (within : spec.WithinULP bound exact rounded) (increase : bound ≤ larger) :
    spec.WithinULP larger exact rounded := by
  refine ⟨Rat.le_trans within.1 increase, within.2.1, ?_⟩
  rcases within.2.2 with dist | flushed
  · left
    exact le_trans dist
      ((ofRat_le_iff _ _).mpr
        (Rat.mul_le_mul_of_nonneg_right increase (Rat.le_of_lt (spec.ulp_pos exact))))
  · exact Or.inr flushed

/-- In the normal range (`minNormal <= |exact| < overflowThreshold`), a `k`-ULP operation
has pure relative error `k * machineEpsilon` with zero additive underflow term, even under
`flushPermitted`. -/
@[trust_claim] theorem WithinULP.normal_rel_bound {spec : FloatSpec} {ulpBound : Rat}
    {exact : Real} {rounded : Rat} (within : spec.WithinULP ulpBound exact rounded)
    (normal : le (selection.ofRat spec.minNormal) (Probability.Analysis.Real.abs exact))
    (below : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.overflowThreshold)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (mul (selection.ofRat (ulpBound * spec.machineEpsilon))
        (Probability.Analysis.Real.abs exact)) := by
  rcases within.2.2 with dist | ⟨_, subnormal, _⟩
  · have ulpLe := spec.ulp_le_machineEpsilon_mul normal below
    have kNonneg : le zero (selection.ofRat ulpBound) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr within.1
    have scaled := mul_le_mul_nonnegative_left ulpLe kNonneg
    rw [ofRat_mul] at dist
    rw [ofRat_mul, mul_assoc]
    exact le_trans dist scaled
  · exact False.elim (lt_irrefl _ (lt_of_lt_of_le subnormal normal))

/-- Standard Flocq/Higham/VCFloat2 `(1 + delta) + eta` error model for any `k`-ULP operation
across both normal and subnormal ranges and both subnormal policies. -/
@[trust_claim] theorem WithinULP.relAbs_bound {spec : FloatSpec} {ulpBound : Rat}
    {exact : Real} {rounded : Rat} (within : spec.WithinULP ulpBound exact rounded)
    (below : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.overflowThreshold)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (add
        (mul (selection.ofRat (ulpBound * spec.machineEpsilon))
          (Probability.Analysis.Real.abs exact))
        (selection.ofRat (spec.underflowFloor ulpBound))) := by
  have relCoeffNonneg : le zero (selection.ofRat (ulpBound * spec.machineEpsilon)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff _ _).mpr (Rat.mul_nonneg within.1 (Rat.le_of_lt spec.machineEpsilon_pos))
  have relNonneg : le zero (mul (selection.ofRat (ulpBound * spec.machineEpsilon))
      (Probability.Analysis.Real.abs exact)) :=
    mul_nonnegative relCoeffNonneg (Probability.Analysis.Real.abs_nonnegative exact)
  have etaNonneg : le zero (selection.ofRat (spec.underflowFloor ulpBound)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff _ _).mpr (spec.underflowFloor_nonneg within.1)
  by_cases subnormal : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.minNormal)
  · have ulpEq := spec.ulp_eq_minSubnormal subnormal
    have boundEta : le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
        (selection.ofRat (spec.underflowFloor ulpBound)) := by
      rcases within.2.2 with dist | ⟨policy, _, rfl⟩
      · rw [ulpEq] at dist
        have floorGe : ulpBound * spec.minSubnormal ≤ spec.underflowFloor ulpBound := by
          unfold underflowFloor
          cases spec.subnormals with
          | gradual => exact Rat.le_refl
          | flushPermitted => exact rat_le_max_left _ _
        exact le_trans dist ((ofRat_le_iff _ _).mpr floorGe)
      · rw [ofRat_zero, zero_sub, Probability.Analysis.Real.abs_neg]
        have floorGe : spec.minNormal ≤ spec.underflowFloor ulpBound := by
          unfold underflowFloor
          rw [policy]
          exact rat_le_max_right _ _
        exact le_trans subnormal.1 ((ofRat_le_iff _ _).mpr floorGe)
    have shifted := add_le_add relNonneg boundEta
    rwa [zero_add] at shifted
  · have rel := within.normal_rel_bound (le_of_not_lt subnormal) below
    have shifted := add_le_add rel etaNonneg
    rwa [add_zero] at shifted

/-- Combined nearest-rounding `(1 + u) + 2^(emin - 1)` bound for gradual formats. -/
@[trust_claim] theorem Nearest.relAbs_bound {spec : FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded) (gradual : spec.subnormals = .gradual)
    (bounded : le (Probability.Analysis.Real.abs exact) (selection.ofRat spec.maxFinite)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (add (mul (selection.ofRat spec.unitRoundoff) (Probability.Analysis.Real.abs exact))
        (selection.ofRat (power (spec.emin - 1)))) := by
  have below : lt (Probability.Analysis.Real.abs exact) (selection.ofRat spec.overflowThreshold) :=
    lt_of_le_of_lt bounded ((ofRat_lt_iff _ _).mpr spec.maxFinite_lt_overflowThreshold)
  have bound := (WithinULP.of_nearest nearest bounded).relAbs_bound below
  have relEq : (1 / 2 : Rat) * spec.machineEpsilon = spec.unitRoundoff := by
    rw [spec.machineEpsilon_eq_two_mul_unitRoundoff]
    grind
  have etaEq : spec.underflowFloor (1 / 2) = power (spec.emin - 1) := by
    unfold underflowFloor minSubnormal
    rw [gradual, power_pred]
    grind
  rwa [relEq, etaEq] at bound

end FloatSpec

/-- Bit-level IEEE-754 interchange format parameterized by exponent and fraction widths. -/
structure IEEEFormat where
  expBits : Nat
  fracBits : Nat
  subnormals : SubnormalPolicy := .gradual
  expBits_ge_two : 2 ≤ expBits
  fracBits_pos : 0 < fracBits
  deriving DecidableEq, Repr

namespace IEEEFormat

def binary64 : IEEEFormat where
  expBits := 11
  fracBits := 52
  subnormals := .gradual
  expBits_ge_two := by decide
  fracBits_pos := by decide

def binary32 : IEEEFormat where
  expBits := 8
  fracBits := 23
  subnormals := .gradual
  expBits_ge_two := by decide
  fracBits_pos := by decide

def binary32Flush : IEEEFormat where
  expBits := 8
  fracBits := 23
  subnormals := .flushPermitted
  expBits_ge_two := by decide
  fracBits_pos := by decide

def binary16 : IEEEFormat where
  expBits := 5
  fracBits := 10
  subnormals := .gradual
  expBits_ge_two := by decide
  fracBits_pos := by decide

def tf32 : IEEEFormat where
  expBits := 8
  fracBits := 10
  subnormals := .gradual
  expBits_ge_two := by decide
  fracBits_pos := by decide

def bfloat16 : IEEEFormat where
  expBits := 8
  fracBits := 7
  subnormals := .gradual
  expBits_ge_two := by decide
  fracBits_pos := by decide

def bias (fmt : IEEEFormat) : Int := (2 : Int) ^ (fmt.expBits - 1) - 1

def maxBiasedExponent (fmt : IEEEFormat) : Nat := 2 ^ fmt.expBits - 1

def prec (fmt : IEEEFormat) : Nat := fmt.fracBits + 1

def emin (fmt : IEEEFormat) : Int := 1 - fmt.bias - (fmt.fracBits : Int)

def emax (fmt : IEEEFormat) : Int := fmt.bias - (fmt.fracBits : Int)

def toFloatSpec (fmt : IEEEFormat) : FloatSpec where
  prec := fmt.prec
  emin := fmt.emin
  emax := fmt.emax
  subnormals := fmt.subnormals
  prec_pos := by unfold prec; omega
  exp_ordered := by
    unfold emin emax bias
    have h := fmt.expBits_ge_two
    have p : (2 : Nat) ≤ 2 ^ (fmt.expBits - 1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ fmt.expBits - 1 by omega)
      simpa using this
    have pi : (2 : Int) ≤ (2 : Int) ^ (fmt.expBits - 1) := by exact_mod_cast p
    omega

theorem binary64_toFloatSpec : binary64.toFloatSpec = FloatSpec.binary64 := by
  decide +kernel

theorem binary32_toFloatSpec : binary32.toFloatSpec = FloatSpec.binary32 := by
  decide +kernel

theorem binary16_toFloatSpec : binary16.toFloatSpec = FloatSpec.binary16 := by
  decide +kernel

theorem tf32_toFloatSpec : tf32.toFloatSpec = FloatSpec.tf32 := by
  decide +kernel

theorem bfloat16_toFloatSpec : bfloat16.toFloatSpec = FloatSpec.bfloat16 := by
  decide +kernel

def fractionBits (fmt : IEEEFormat) (raw : Nat) : Nat :=
  raw % (2 ^ fmt.fracBits)

def exponentBits (fmt : IEEEFormat) (raw : Nat) : Nat :=
  (raw / (2 ^ fmt.fracBits)) % (2 ^ fmt.expBits)

def negativeBit (fmt : IEEEFormat) (raw : Nat) : Prop :=
  2 ^ (fmt.expBits + fmt.fracBits) ≤ raw % (2 ^ (1 + fmt.expBits + fmt.fracBits))

instance (fmt : IEEEFormat) (raw : Nat) : Decidable (fmt.negativeBit raw) :=
  inferInstanceAs (Decidable (_ ≤ _))

def significand (fmt : IEEEFormat) (raw : Nat) : Int :=
  let mag := if fmt.exponentBits raw = 0 then fmt.fractionBits raw
    else 2 ^ fmt.fracBits + fmt.fractionBits raw
  if fmt.negativeBit raw then -(mag : Int) else (mag : Int)

def finiteExponent (fmt : IEEEFormat) (raw : Nat) : Int :=
  if fmt.exponentBits raw = 0 then fmt.emin
  else (fmt.exponentBits raw : Int) - fmt.bias - (fmt.fracBits : Int)

theorem fractionBits_lt (fmt : IEEEFormat) (raw : Nat) :
    fmt.fractionBits raw < 2 ^ fmt.fracBits :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

theorem exponentBits_lt (fmt : IEEEFormat) (raw : Nat) :
    fmt.exponentBits raw < 2 ^ fmt.expBits :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

theorem significand_bound (fmt : IEEEFormat) (raw : Nat) :
    (fmt.significand raw).natAbs < 2 ^ fmt.prec := by
  have small := fmt.fractionBits_lt raw
  have powSucc : 2 ^ fmt.prec = 2 ^ fmt.fracBits + 2 ^ fmt.fracBits := by
    unfold prec
    rw [Nat.pow_succ]
    omega
  have absolute (magnitude : Nat) :
      (if fmt.negativeBit raw then -(magnitude : Int) else (magnitude : Int)).natAbs = magnitude := by
    by_cases sign : fmt.negativeBit raw
    · rw [ite_eq_left sign, Int.natAbs_neg]; rfl
    · rw [ite_eq_right sign]; rfl
  dsimp only [significand]
  rw [absolute]
  split <;> omega

theorem finiteExponent_bounds (fmt : IEEEFormat) (raw : Nat)
    (finite : fmt.exponentBits raw ≠ fmt.maxBiasedExponent) :
    fmt.emin ≤ fmt.finiteExponent raw ∧ fmt.finiteExponent raw ≤ fmt.emax := by
  have expLt := fmt.exponentBits_lt raw
  have expPow : 2 ^ fmt.expBits = 2 * 2 ^ (fmt.expBits - 1) := by
    have h := fmt.expBits_ge_two
    cases he : fmt.expBits with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have expGe2 : 2 ≤ 2 ^ (fmt.expBits - 1) := by
    have h := fmt.expBits_ge_two
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ fmt.expBits - 1 by omega)
    simpa using this
  have castPow : ((2 ^ (fmt.expBits - 1) : Nat) : Int) = (2 : Int) ^ (fmt.expBits - 1) := by
    exact_mod_cast rfl
  unfold finiteExponent emin emax bias maxBiasedExponent at *
  split <;> omega

/-- Decoded rational value of a finite IEEE-754 word. -/
def finiteValueRat (fmt : IEEEFormat) (raw : Nat) : Rat :=
  (fmt.significand raw : Rat) * power (fmt.finiteExponent raw)

@[trust_claim] theorem finiteValueRat_finite (fmt : IEEEFormat) (raw : Nat)
    (finite : fmt.exponentBits raw ≠ fmt.maxBiasedExponent) :
    fmt.toFloatSpec.FiniteValue (fmt.finiteValueRat raw) := by
  have bounds := fmt.finiteExponent_bounds raw finite
  exact ⟨fmt.significand raw, fmt.finiteExponent raw, fmt.significand_bound raw,
    bounds.1, bounds.2, rfl⟩

end IEEEFormat

end RePPL.Choir.Binary64.Format
