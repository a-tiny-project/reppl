module

public import RePPL.Choir.Binary64
public import RePPL.Choir.Binary64.Format
public import Probability.Analysis.Logarithm.Basic
public import Probability.Analysis.Real.Absolute
public import Probability.Analysis.Enclosure.Interval
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Conditional rounded arithmetic for the polar cast.

The existing subtraction model is unchanged. Finite values here use signed
exponents, including subnormals and large finite results. Nearest rounding is
an explicit mathematical specification. No theorem here identifies the native
engine or CORE-MATH implementation with that specification: the vendored
library's correct-rounding evidence is not a Lean implementation proof.
-/

set_option autoImplicit false

namespace RePPL.Choir.Binary64.Polar

open Probability Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

/-- The exact rational value of a signed binary exponent. -/
abbrev power (exponent : Int) : Rat := Format.power exponent

/-- Finite binary64 values, with at most 53 significant bits and a signed
exponent. This is separate from the older restricted `Representable` and
specializes `Format.FloatSpec.binary64.FiniteValue`. -/
abbrev FiniteValue (value : Rat) : Prop := Format.FloatSpec.binary64.FiniteValue value

@[trust_claim] theorem finite_power (exponent : Int) (lower : -1074 ≤ exponent)
    (upper : exponent ≤ 971) : FiniteValue (power exponent) :=
  Format.FloatSpec.finite_power .binary64 exponent lower upper

@[trust_claim] theorem finite_zero : FiniteValue 0 :=
  Format.FloatSpec.finite_zero .binary64

@[trust_claim] theorem finite_neg {value : Rat} (finite : FiniteValue value) :
    FiniteValue (-value) :=
  Format.FloatSpec.finite_neg finite

/-- A value strictly below one in the finite format has its predecessor gap. -/
@[trust_claim] theorem FiniteValue.below_one {value : Rat} (finite : FiniteValue value)
    (positive : 0 < value) (below : value < 1) : value ≤ 1 - power (-1074) := by
  have h := Format.FloatSpec.FiniteValue.below_one (spec := .binary64) finite positive below
  have eminEq : Format.FloatSpec.binary64.emin = -1074 := rfl
  rwa [eminEq] at h

/-- A grid draw and its doubled value are finite exactly. -/
@[trust_claim] theorem grid_finite {value : Rat} (grid : Grid value) :
    FiniteValue value ∧ FiniteValue (2 * value) ∧ FiniteValue (2 * value - 1) := by
  obtain ⟨count, small, rfl⟩ := grid
  have bound : ((count : Nat) : Int) < 2 ^ 53 := by exact_mod_cast small
  dsimp only [FiniteValue, Format.FloatSpec.FiniteValue, Format.FloatSpec.binary64]
  refine ⟨⟨count, -53,
      by simpa using small,
      by decide,
      by decide, ?_⟩, ⟨count, -52,
      by simpa using small,
      by decide, by decide, ?_⟩, ⟨(count : Int) - 2 ^ 52, -52, by omega, by decide, by decide, ?_⟩⟩
  all_goals simp [Format.power, Rat.intCast_natCast] <;> grind

/-- A nonzero centered grid coordinate has a square bounded away from zero. -/
@[trust_claim] theorem centered_square {value : Rat} (grid : Grid value) :
    2 * value - 1 = 0 ∨ power (-104) ≤ (2 * value - 1) * (2 * value - 1) := by
  obtain ⟨count, small, rfl⟩ := grid
  let coefficient : Int := (count : Int) - 2 ^ 52
  have form : (2 : Rat) * (count / 2 ^ 53) - 1 = coefficient / 2 ^ 52 := by
    simp [coefficient, Rat.intCast_natCast]
    grind
  rw [form]
  by_cases vanishes : coefficient = 0
  · left
    rw [vanishes]
    change (0 : Rat) / 2 ^ 52 = 0
    simp only [Rat.div_def, Rat.zero_mul]
  · right
    have squareAbove : (1 : Int) ≤ coefficient * coefficient := by
      by_cases sign : 0 ≤ coefficient
      · have oneBelow : 1 ≤ coefficient := by omega
        have multiplied := Int.mul_le_mul_of_nonneg_left oneBelow sign
        have reflected := Int.mul_le_mul_of_nonneg_right oneBelow (by decide : (0 : Int) ≤ 1)
        simp only [Int.mul_one] at multiplied reflected
        omega
      · have positive : 0 < coefficient * coefficient :=
          Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        omega
    have asRat : (1 : Rat) ≤ (coefficient : Rat) * coefficient := by exact_mod_cast squareAbove
    simp only [Format.power, show ¬(0 : Int) ≤ -104 by decide, ↓reduceIte]
    grind

/-- Distance-minimal rounding among the complete finite value set. Ties do
not affect the enclosure theorems. Specializes `Format.FloatSpec.binary64.Nearest`. -/
abbrev Nearest (exact : Carrier) (rounded : Rat) : Prop :=
  Format.FloatSpec.binary64.Nearest exact rounded

/-- A nearest rounded value cannot cross a representable lower endpoint. -/
@[trust_claim] theorem Nearest.lower {exact : Carrier} {rounded boundary : Rat}
    (nearest : Nearest exact rounded) (finite : FiniteValue boundary)
    (bounded : le (selection.ofRat boundary) exact) :
    le (selection.ofRat boundary) (selection.ofRat rounded) :=
  Format.FloatSpec.Nearest.lower nearest finite bounded

/-- A nearest rounded value cannot cross a representable upper endpoint. -/
@[trust_claim] theorem Nearest.upper {exact : Carrier} {rounded boundary : Rat}
    (nearest : Nearest exact rounded) (finite : FiniteValue boundary)
    (bounded : le exact (selection.ofRat boundary)) :
    le (selection.ofRat rounded) (selection.ofRat boundary) :=
  Format.FloatSpec.Nearest.upper nearest finite bounded

/-- An exact finite value is its unique nearest rounded result. -/
@[trust_claim] theorem Nearest.exact {value rounded : Rat}
    (nearest : Nearest (selection.ofRat value) rounded) (finite : FiniteValue value) :
    rounded = value :=
  Format.FloatSpec.Nearest.exact nearest finite

/-- The canonical logarithm below one is the negative reciprocal integral. -/
@[trust_claim] theorem neg_log_eq_interval {radius : Carrier} (positive : lt zero radius)
    (below : le radius one) :
    neg (Probability.Analysis.Logarithm.logIntegral radius) =
      ENNReal.toReal (Probability.Analysis.Logarithm.J radius one) := by
  rw [Probability.Analysis.Logarithm.log_of_positive radius positive,
    Probability.Analysis.Logarithm.interval_reverse one radius below, ENNReal.toReal_zero, zero_sub,
    neg_neg]

/-- Reciprocal integration gives explicit bounds without an approximate
logarithm value or an additional analytic premise. -/
@[trust_claim] theorem neg_log_bounds {radius : Carrier} (positive : lt zero radius)
    (below : le radius one) :
    le (sub one radius) (neg (Probability.Analysis.Logarithm.logIntegral radius)) ∧
      le (neg (Probability.Analysis.Logarithm.logIntegral radius)) (inverse radius) := by
  rw [neg_log_eq_interval positive below]
  have bounds := Probability.Analysis.Logarithm.interval_bounds radius one positive below
  have finite := Probability.Analysis.Logarithm.interval_finite radius one positive
  have difference : le zero (sub one radius) := sub_nonnegative below
  have inversePositive := inverse_of_positive_positive positive
  have upperNonnegative : le zero (div (sub one radius) radius) :=
    mul_nonnegative difference inversePositive.1
  constructor
  · rw [div_one] at bounds
    exact (ENNReal.ofReal_le_iff_le_toReal finite).mp bounds.1
  · have upper := (ENNReal.le_ofReal_iff_toReal_le finite upperNonnegative).mp bounds.2
    have differenceBelow : le (sub one radius) one := by
      rw [sub_eq_add_neg]
      have negative : le (neg radius) zero := by
        have reflected := (neg_le_neg_iff).mpr positive.1
        simpa only [neg_zero] using reflected
      simpa only [add_zero] using (add_le_add_left_iff (shift := one)).mpr negative
    have multiplied := mul_le_mul_nonnegative_right differenceBelow inversePositive.1
    simpa only [div_eq_mul_inverse, mul_one, mul_comm one] using le_trans upper multiplied

/-- Special values are explicit; the finite branch names an exact rational
value, rather than treating NaN or infinity as an ordered real. -/
inductive Value where
  | finite (value : Rat)
  | positiveInfinity
  | negativeInfinity
  | nan

/-- Finite-positive predicate for the certified arithmetic model. The pinned
native classifier combines its ordered positive test with a finite check.
The contextual proof independently establishes finite radius and factor values;
runtime input/producer validity remains a separate execution obligation. -/
def positiveTag : Value → Bool
  | .finite value => decide (0 < value)
  | _ => false

/-- A bounded, finite-input nearest-rounding specification. This is a model
premise. No native implementation-correspondence theorem is supplied here. -/
structure Rounding where
  round : Carrier → Value
  interior : ∀ exact,
    le (selection.ofRat (-(power 970))) exact →
    le exact (selection.ofRat (power 970)) →
    ∃ rounded, round exact = .finite rounded ∧ Nearest exact rounded

/-- The rounding specification and representable endpoint bounds derive the
output enclosure; no sign-preservation field is assumed. -/
@[trust_claim] theorem Rounding.enclosure (model : Rounding) {exact : Carrier} {lower upper : Rat}
    (lowerFinite : FiniteValue lower) (upperFinite : FiniteValue upper)
    (safeLower : le (selection.ofRat (-(power 970))) (selection.ofRat lower))
    (safeUpper : le (selection.ofRat upper) (selection.ofRat (power 970)))
    (above : le (selection.ofRat lower) exact) (below : le exact (selection.ofRat upper)) :
    ∃ rounded,
      model.round exact = .finite rounded ∧
        FiniteValue rounded ∧
        le (selection.ofRat lower) (selection.ofRat rounded) ∧
        le (selection.ofRat rounded) (selection.ofRat upper) := by
  obtain ⟨rounded, found, nearest⟩ := model.interior exact (le_trans safeLower above)
    (le_trans below safeUpper)
  exact ⟨rounded, found, nearest.1, nearest.lower lowerFinite above,
    nearest.upper upperFinite below⟩

@[trust_claim] theorem positiveTag_nonfinite :
    positiveTag .nan = false ∧
      positiveTag .positiveInfinity = false ∧
      positiveTag .negativeInfinity = false ∧
      positiveTag (.finite 0) = false ∧
      positiveTag (.finite (-1)) = false := by
  decide

/-- The binary powers used for the finite enclosures are positive. -/
@[trust_claim] theorem power_positive (exponent : Int) : (0 : Rat) < power exponent :=
  Format.power_positive exponent

/-- Finite-value sequencing does not turn a special value into a real. -/
def Value.andThen (value : Value) (next : Rat → Value) : Value :=
  match value with
  | .finite value => next value
  | .positiveInfinity => .positiveInfinity
  | .negativeInfinity => .negativeInfinity
  | .nan => .nan

/-- The actual order of primitive rounded operations in the source factor. -/
noncomputable def Rounding.factor (model : Rounding) (radius : Rat) : Value :=
  (model.round (Probability.Analysis.Logarithm.logIntegral (selection.ofRat radius))).andThen
    fun logged =>
      (model.round (selection.ofRat ((-2) * logged))).andThen fun numerator =>
        model.round (selection.ofRat (numerator / radius))

private theorem rational_lt_of_lt_of_le {first second third : Rat} (below : first < second)
    (included : second ≤ third) : first < third := by
  apply Rat.not_le.mp
  intro reversed
  exact (Rat.not_le.mpr below) (Rat.le_trans included reversed)

/-- The canonical logarithm's exact enclosure at a finite polar radius. -/
@[trust_claim] theorem log_enclosure {radius : Rat} (finite : FiniteValue radius)
    (above : power (-104) ≤ radius) (below : radius < 1) :
    le (selection.ofRat (-(power 104)))
        (Probability.Analysis.Logarithm.logIntegral (selection.ofRat radius)) ∧
      le (Probability.Analysis.Logarithm.logIntegral (selection.ofRat radius))
        (selection.ofRat (-(power (-1074)))) := by
  have positive : (0 : Rat) < radius := rational_lt_of_lt_of_le (power_positive _) above
  have realPositive : lt zero (selection.ofRat radius) := by
    simpa only [ofRat_zero] using (ofRat_lt_iff 0 radius).mpr positive
  have realBelow : le (selection.ofRat radius) one := by
    simpa only [ofRat_one] using (ofRat_le_iff radius 1).mpr (Rat.le_of_lt below)
  have bounds := neg_log_bounds realPositive realBelow
  have gap := finite.below_one positive below
  have difference : le (selection.ofRat (power (-1074))) (sub one (selection.ofRat radius)) := by
    rw [← ofRat_one, ← ofRat_sub]
    apply (ofRat_le_iff _ _).mpr
    grind
  have inverseBound : le (inverse (selection.ofRat radius)) (selection.ofRat (power 104)) := by
    have reversed := inverse_le_inverse_of_positive
      (show lt zero (selection.ofRat (power (-104))) by
        simpa only [ofRat_zero] using (ofRat_lt_iff 0 _).mpr (power_positive _))
      ((ofRat_le_iff _ _).mpr above)
    have reciprocal : (power (-104))⁻¹ = power 104 := by decide +kernel
    rw [← ofRat_inverse (power (-104)), reciprocal] at reversed
    exact reversed
  constructor
  · have reflected := neg_le_neg_iff.mpr (le_trans bounds.2 inverseBound)
    simpa only [neg_neg, ← ofRat_neg] using reflected
  · have reflected := neg_le_neg_iff.mpr (le_trans difference bounds.1)
    simpa only [neg_neg, ← ofRat_neg] using reflected

/-- Under the explicit primitive nearest-rounding contract, the logarithm,
scaled numerator and quotient remain finite and positive in the source order.
The radius hypotheses are the contextual owner's grid/provenance obligation. -/
@[trust_claim] theorem Rounding.factor_positive (model : Rounding) {radius : Rat}
    (finite : FiniteValue radius) (above : power (-104) ≤ radius) (below : radius < 1) :
    ∃ result,
      model.factor radius = .finite result ∧
        FiniteValue result ∧
        power (-1073) ≤ result ∧
        result ≤ power 209 ∧
        positiveTag (.finite result) = true := by
  have logBounds := log_enclosure finite above below
  obtain ⟨logged, foundLog, finiteLog, logLower, logUpper⟩ := model.enclosure
    (finite_neg (finite_power 104 (by decide +kernel) (by decide +kernel)))
    (finite_neg (finite_power (-1074) (by decide +kernel) (by decide +kernel)))
    ((ofRat_le_iff _ _).mpr (by decide +kernel)) ((ofRat_le_iff _ _).mpr (by decide +kernel))
    logBounds.1 logBounds.2
  have loggedLower := (ofRat_le_iff _ _).mp logLower
  have loggedUpper := (ofRat_le_iff _ _).mp logUpper
  have numeratorLower : power (-1073) ≤ (-2 : Rat) * logged := by
    have exactBound : power (-1073) = (-2 : Rat) * (-(power (-1074))) := by decide +kernel
    grind
  have numeratorUpper : (-2 : Rat) * logged ≤ power 105 := by
    have exactBound : power 105 = (-2 : Rat) * (-(power 104)) := by decide +kernel
    grind
  obtain ⟨numerator, foundNumerator, finiteNumerator, numeratorAbove, numeratorBelow⟩ :=
    model.enclosure (finite_power (-1073) (by decide +kernel) (by decide +kernel))
      (finite_power 105 (by decide +kernel) (by decide +kernel))
      ((ofRat_le_iff _ _).mpr (by decide +kernel)) ((ofRat_le_iff _ _).mpr (by decide +kernel))
      ((ofRat_le_iff _ _).mpr numeratorLower) ((ofRat_le_iff _ _).mpr numeratorUpper)
  have numeratorAbove := (ofRat_le_iff _ _).mp numeratorAbove
  have numeratorBelow := (ofRat_le_iff _ _).mp numeratorBelow
  have positiveRadius : (0 : Rat) < radius := rational_lt_of_lt_of_le (power_positive _) above
  have quotientAbove : power (-1073) ≤ numerator / radius := by
    apply (Probability.Analysis.Enclosure.le_div_iff_mul_le positiveRadius).mpr
    have scaled :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt below) (Rat.le_of_lt (power_positive (-1073)))
    exact Rat.le_trans (by simpa only [Rat.mul_one] using scaled) numeratorAbove
  have quotientBelow : numerator / radius ≤ power 209 := by
    apply (Probability.Analysis.Enclosure.div_le_iff_le_mul positiveRadius).mpr
    have exactBound : power 105 = power 209 * power (-104) := by decide +kernel
    have scaled := Rat.mul_le_mul_of_nonneg_left above (Rat.le_of_lt (power_positive 209))
    rw [← exactBound] at scaled
    exact Rat.le_trans numeratorBelow scaled
  obtain ⟨result, foundResult, finiteResult, resultAbove, resultBelow⟩ :=
    model.enclosure (finite_power (-1073) (by decide +kernel) (by decide +kernel))
      (finite_power 209 (by decide +kernel) (by decide +kernel))
      ((ofRat_le_iff _ _).mpr (by decide +kernel)) ((ofRat_le_iff _ _).mpr (by decide +kernel))
      ((ofRat_le_iff _ _).mpr quotientAbove) ((ofRat_le_iff _ _).mpr quotientBelow)
  have resultAbove := (ofRat_le_iff _ _).mp resultAbove
  have resultBelow := (ofRat_le_iff _ _).mp resultBelow
  refine ⟨result, ?_, finiteResult, resultAbove, resultBelow, ?_⟩
  · simp only [Rounding.factor, foundLog, Value.andThen, foundNumerator, foundResult]
  · change decide ((0 : Rat) < result) = true
    exact decide_eq_true (rational_lt_of_lt_of_le (power_positive _) resultAbove)

/-- Exact finite rational inputs in the safe interior round to themselves. -/
@[trust_claim] theorem Rounding.exact_value (model : Rounding) {value : Rat}
    (finite : FiniteValue value) (lower : -(power 970) ≤ value) (upper : value ≤ power 970) :
    model.round (selection.ofRat value) = .finite value := by
  obtain ⟨rounded, found, nearest⟩ := model.interior (selection.ofRat value)
    ((ofRat_le_iff _ _).mpr lower) ((ofRat_le_iff _ _).mpr upper)
  rw [nearest.exact finite] at found
  exact found

@[trust_claim] theorem grid_bounds {value : Rat} (grid : Grid value) : 0 ≤ value ∧ value < 1 := by
  obtain ⟨count, small, rfl⟩ := grid
  have converted : (count : Rat) < 2 ^ 53 := by exact_mod_cast small
  have nonnegative : (0 : Rat) ≤ count := by exact_mod_cast (Nat.zero_le count)
  grind

/-- Both rounded affine operations are retained in the centered coordinate. -/
noncomputable def Rounding.center (model : Rounding) (value : Rat) : Value :=
  (model.round (selection.ofRat (2 * value))).andThen fun doubled =>
    model.round (selection.ofRat (doubled - 1))

@[trust_claim] theorem Rounding.center_exact (model : Rounding) {value : Rat} (grid : Grid value) :
    model.center value = .finite (2 * value - 1) := by
  have bounds := grid_bounds grid
  have finite := grid_finite grid
  have huge : (2 : Rat) ≤ power 970 := by decide +kernel
  have doubled := model.exact_value finite.2.1 (by grind) (by grind)
  have centered := model.exact_value finite.2.2 (by grind) (by grind)
  simp only [Rounding.center, doubled, Value.andThen, centered]

private theorem rational_square_bounds {value : Rat} (lower : -1 ≤ value) (upper : value ≤ 1) :
    0 ≤ value * value ∧ value * value ≤ 1 := by
  by_cases sign : 0 ≤ value
  · have nonnegative := Rat.mul_nonneg sign sign
    have first := Rat.mul_le_mul_of_nonneg_left upper sign
    have second := Rat.mul_le_mul_of_nonneg_left upper (by decide : (0 : Rat) ≤ 1)
    grind
  · have flipped : 0 ≤ -value := by grind
    have below : -value ≤ 1 := by grind
    have nonnegative := Rat.mul_nonneg flipped flipped
    have first := Rat.mul_le_mul_of_nonneg_left below flipped
    have second := Rat.mul_le_mul_of_nonneg_left below (by decide : (0 : Rat) ≤ 1)
    grind

/-- A rounded centered square is zero, or retains the representable grid gap. -/
@[trust_claim] theorem Rounding.square_grid (model : Rounding) {value : Rat} (grid : Grid value) :
    ∃ squared,
      model.round (selection.ofRat ((2 * value - 1) * (2 * value - 1))) = .finite squared ∧
        FiniteValue squared ∧
        0 ≤ squared ∧
        squared ≤ 1 ∧
        (squared = 0 ∨ power (-104) ≤ squared) := by
  have bounds := grid_bounds grid
  have square := rational_square_bounds (value := 2 * value - 1) (by grind) (by grind)
  have safeLower : -(power 970) ≤ (0 : Rat) := by decide +kernel
  have safeUpper : (1 : Rat) ≤ power 970 := by decide +kernel
  obtain zero | gap := centered_square grid
  · have exactSquare : (2 * value - 1) * (2 * value - 1) = 0 := by
      rw [zero]; simp only [Rat.zero_mul]
    rw [exactSquare]
    exact ⟨0, model.exact_value finite_zero safeLower
        (by decide +kernel), finite_zero, Rat.le_refl, by decide, Or.inl rfl⟩
  · obtain ⟨squared, found, finite, above, below⟩ := model.enclosure
      (finite_power (-104) (by decide) (by decide))
      (finite_power 0 (by decide) (by decide))
      ((ofRat_le_iff _ _).mpr (by decide +kernel))
      ((ofRat_le_iff _ _).mpr (by decide +kernel))
      ((ofRat_le_iff _ _).mpr gap)
      ((ofRat_le_iff _ _).mpr (by simpa [Format.power] using square.2))
    have above := (ofRat_le_iff _ _).mp above
    have below := (ofRat_le_iff _ _).mp below
    exact ⟨squared, found, finite, Rat.le_trans (Rat.le_of_lt (power_positive _)) above,
      by simpa [Format.power] using below, Or.inr above⟩

/-- Actual order of the rounded affine, square and sum primitives. -/
noncomputable def Rounding.radius (model : Rounding) (first second : Rat) : Value :=
  (model.center first).andThen fun x =>
    (model.center second).andThen fun y =>
      (model.round (selection.ofRat (x * x))).andThen fun xx =>
        (model.round (selection.ofRat (y * y))).andThen fun yy =>
          model.round (selection.ofRat (xx + yy))

/-- The rounded grid pipeline derives the nonzero radius gap; it is not a
caller-supplied hypothesis about an arbitrary radius. -/
@[trust_claim] theorem Rounding.radius_grid (model : Rounding) {first second : Rat}
    (firstGrid : Grid first) (secondGrid : Grid second) :
    ∃ radius,
      model.radius first second = .finite radius ∧
        FiniteValue radius ∧
        0 ≤ radius ∧
        radius ≤ 2 ∧
        (radius = 0 ∨ power (-104) ≤ radius) := by
  obtain ⟨xx, foundX, finiteX, aboveX, belowX, gapX⟩ := model.square_grid firstGrid
  obtain ⟨yy, foundY, finiteY, aboveY, belowY, gapY⟩ := model.square_grid secondGrid
  have sumNonnegative : (0 : Rat) ≤ xx + yy := by grind
  have sumBelow : xx + yy ≤ (2 : Rat) := by grind
  have produce : ∀ radius,
      model.round (selection.ofRat (xx + yy)) = .finite radius →
        model.radius first second = .finite radius := by
    intro radius found
    simp only [Rounding.radius, model.center_exact firstGrid, Value.andThen,
      model.center_exact secondGrid, foundX, foundY, found]
  rcases gapX with zeroX | gapX
  · rcases gapY with zeroY | gapY
    · have sumZero : xx + yy = 0 := by rw [zeroX, zeroY]; simp only [Rat.zero_add]
      have found : model.round (selection.ofRat (xx + yy)) = .finite 0 := by
        rw [sumZero]
        exact model.exact_value finite_zero (by decide +kernel) (by decide +kernel)
      exact ⟨0, produce 0 found, finite_zero, Rat.le_refl, by decide, Or.inl rfl⟩
    · have gap : power (-104) ≤ xx + yy := by grind
      obtain ⟨radius, found, finite, above, below⟩ := model.enclosure
        (finite_power (-104) (by decide) (by decide)) (finite_power 1 (by decide) (by decide))
        ((ofRat_le_iff _ _).mpr (by decide +kernel)) ((ofRat_le_iff _ _).mpr (by decide +kernel))
        ((ofRat_le_iff _ _).mpr gap) ((ofRat_le_iff _ _).mpr (by simpa [Format.power] using sumBelow))
      have above := (ofRat_le_iff _ _).mp above
      exact ⟨radius, produce radius found, finite,
        Rat.le_trans (Rat.le_of_lt (power_positive _)) above,
        by simpa [Format.power] using (ofRat_le_iff _ _).mp below, Or.inr above⟩
  · have gap : power (-104) ≤ xx + yy := by grind
    obtain ⟨radius, found, finite, above, below⟩ := model.enclosure
      (finite_power (-104) (by decide) (by decide)) (finite_power 1 (by decide) (by decide))
      ((ofRat_le_iff _ _).mpr (by decide +kernel)) ((ofRat_le_iff _ _).mpr (by decide +kernel))
      ((ofRat_le_iff _ _).mpr gap) ((ofRat_le_iff _ _).mpr (by simpa [Format.power] using sumBelow))
    have above := (ofRat_le_iff _ _).mp above
    exact ⟨radius, produce radius found, finite,
      Rat.le_trans (Rat.le_of_lt (power_positive _)) above,
      by simpa [Format.power] using (ofRat_le_iff _ _).mp below, Or.inr above⟩

/-- Contextual polar cast theorem. Both guards concern the very radius
computed from the two grid inputs. Only primitive rounding is specified;
whole-factor success and a radius lower bound are conclusions, not premises. -/
@[trust_claim] theorem Rounding.grid_factor_positive (model : Rounding) {first second radius : Rat}
    (firstGrid : Grid first) (secondGrid : Grid second)
    (computed : model.radius first second = .finite radius)
    (positive : positiveTag (.finite radius) = true) (below : radius < 1) :
    ∃ result,
      model.factor radius = .finite result ∧
        FiniteValue result ∧
        power (-1073) ≤ result ∧
        result ≤ power 209 ∧
        positiveTag (.finite result) = true := by
  obtain ⟨actual, found, finite, nonnegative, bounded, gap⟩ := model.radius_grid firstGrid secondGrid
  have same : actual = radius := by rw [computed] at found; cases found; rfl
  subst actual
  have radiusPositive : (0 : Rat) < radius := by
    simpa only [positiveTag, decide_eq_true_eq] using positive
  have floor : power (-104) ≤ radius := by
    rcases gap with zero | above
    · rw [zero] at radiusPositive
      exact False.elim (Rat.lt_irrefl radiusPositive)
    · exact above
  exact model.factor_positive finite floor below

/-- The upper finite format endpoint needs a positive exponent. -/
@[trust_claim] theorem finite_maximum : FiniteValue (((2 : Rat) ^ 53 - 1) * power 971) :=
  Format.FloatSpec.finite_maximum .binary64

/-- The centered zero proposal is on the source grid. -/
@[trust_claim] theorem grid_half : Grid (1 / 2) := by
  exact ⟨2 ^ 52, by decide +kernel, Rat.ext (by decide +kernel) (by decide +kernel)⟩

/-- The both-zero proposal cannot enter the positive radial branch. -/
@[trust_claim] theorem Rounding.radius_half (model : Rounding) :
    model.radius (1 / 2) (1 / 2) = .finite 0 := by
  have centered : (2 : Rat) * (1 / 2) - 1 = 0 := by decide +kernel
  have zero := model.exact_value finite_zero (by decide +kernel) (by decide +kernel)
  simp only [Rounding.radius, model.center_exact grid_half, Value.andThen, centered, Rat.zero_mul,
    zero, Rat.zero_add]

/-- The radial upper guard excludes the endpoint one; the finite-positive
classifier excludes zero and negative radii. Neither guard is implicit. -/
@[trust_claim] theorem guard_controls :
    ¬ ((0 : Rat) < 1 ∧ positiveTag (.finite 0) = true) ∧
      ¬ ((1 : Rat) < 1) ∧
      ¬ (positiveTag (.finite (-1)) = true) ∧
      positiveTag (.finite (power (-1074))) = true ∧
      ¬ (power (-104) ≤ power (-1074)) := by
  decide +kernel

/-- A mathematical nearest finite value exists for every exact real. This is
finite-set minimization, not a Float or native implementation theorem. -/
@[trust_claim] theorem nearest_exists (exact : Carrier) : ∃ rounded, Nearest exact rounded :=
  Format.FloatSpec.nearest_exists .binary64 exact

/-- The primitive mathematical specification is inhabited independently of
any native correspondence. No executable Float instance is claimed. -/
@[trust_claim] theorem rounding_nonempty : Nonempty Rounding := by
  classical
  refine ⟨{ round := fun exact => .finite (Classical.choose (nearest_exists exact))
            interior := ?_ }⟩
  intro exact _ _
  exact ⟨Classical.choose (nearest_exists exact), rfl, Classical.choose_spec (nearest_exists exact)⟩

end RePPL.Choir.Binary64.Polar

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
