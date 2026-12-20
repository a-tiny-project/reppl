module

public import Probability.Analysis.Exponential
public import Probability.Analysis.Real.Absolute

/-!
# Binary log-sum-exp

`logSumExp a b` is the exact logarithm of `exp a + exp b`, the sum of two
positive reals read in log coordinates. Shifting both arguments by the larger
one gives the form `m + log (1 + exp (min - m))` with `m = max a b`, whose
exponential never exceeds one. It is commutative and associative, translation
equivariant, monotone, strictly monotone in each argument, bracketed by
`max < logSumExp ≤ max + log 2`, nonexpansive in the sup norm, and jointly
measurable.
-/

set_option autoImplicit false

namespace Probability.Analysis.Logarithm

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

/-- The exact logarithm of `exp left + exp right`. -/
@[expose] public def logSumExp (left right : Carrier) : Carrier :=
  logIntegral (add (exp left) (exp right))

private theorem sum_positive (left right : Carrier) : lt zero (add (exp left) (exp right)) :=
  add_positive (exp_positive left) (exp_positive right)

private theorem exp_lt_sum (left right : Carrier) :
    lt (exp left) (add (exp left) (exp right)) := by
  have shifted := add_lt_add_left (exp left) (exp_positive right)
  rwa [add_zero] at shifted

private theorem sub_le_of_le_add {value base bound : Carrier}
    (bounded : le value (add base bound)) : le (sub value base) bound := by
  have shifted := (add_le_add_right_iff (shift := neg base)).mpr bounded
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_self] at shifted

private theorem le_add_of_sub_le {value base bound : Carrier}
    (bounded : le (sub value base) bound) : le value (add base bound) := by
  have shifted := (add_le_add_right_iff (shift := base)).mpr bounded
  rwa [sub_add_cancel, add_comm bound base] at shifted

/-- The exponential of the log-sum-exp is the sum of the exponentials. -/
public theorem exp_logSumExp (left right : Carrier) :
    exp (logSumExp left right) = add (exp left) (exp right) :=
  exp_log _ (sum_positive left right)

public theorem logSumExp_comm (left right : Carrier) :
    logSumExp left right = logSumExp right left := by
  unfold logSumExp
  rw [add_comm]

public theorem logSumExp_assoc (first second third : Carrier) :
    logSumExp (logSumExp first second) third = logSumExp first (logSumExp second third) := by
  unfold logSumExp
  rw [exp_log _ (sum_positive first second), exp_log _ (sum_positive second third), add_assoc]

/-- Shifting both arguments shifts the result: scaling both weights by
`exp shift` scales their sum. -/
public theorem logSumExp_translate (left right shift : Carrier) :
    logSumExp (add left shift) (add right shift) = add (logSumExp left right) shift := by
  unfold logSumExp
  rw [exp_add, exp_add, ← add_mul,
    log_mul _ _ (sum_positive left right) (exp_positive shift), log_exp]

public theorem logSumExp_self (value : Carrier) :
    logSumExp value value = add value (logIntegral (add one one)) := by
  have doubled : add (exp value) (exp value) = mul (exp value) (add one one) := by
    rw [mul_add, mul_one]
  unfold logSumExp
  rw [doubled, log_mul _ _ (exp_positive value) (add_positive one_positive one_positive),
    log_exp]

/-- The shifted form: `m + log (1 + exp (min - m))` at `m = max`. -/
public theorem logSumExp_eq_shifted (left right : Carrier) :
    logSumExp left right =
      add (maximum left right)
        (logIntegral (add one (exp (sub (minimum left right) (maximum left right))))) := by
  have anchored : ∀ low high : Carrier,
      logSumExp low high = add high (logIntegral (add one (exp (sub low high)))) := by
    intro low high
    have translated := logSumExp_translate (sub low high) zero high
    rw [sub_add_cancel, zero_add] at translated
    rw [translated, add_comm _ high]
    unfold logSumExp
    rw [exp_zero, add_comm (exp (sub low high)) one]
  classical
  by_cases ordered : le left right
  · unfold maximum minimum
    rw [ite_eq_left ordered, ite_eq_left ordered]
    exact anchored left right
  · unfold maximum minimum
    rw [ite_eq_right ordered, ite_eq_right ordered, logSumExp_comm]
    exact anchored right left

public theorem logSumExp_monotone (left right left' right' : Carrier)
    (leftLe : le left left') (rightLe : le right right') :
    le (logSumExp left right) (logSumExp left' right') :=
  log_monotone _ _ (sum_positive left right) (add_le_add (exp_monotone leftLe) (exp_monotone rightLe))

public theorem logSumExp_strict (left right right' : Carrier) (less : lt right right') :
    lt (logSumExp left right) (logSumExp left right') :=
  log_strict _ _ (sum_positive left right) (add_lt_add_left (exp left) (exp_strict less))

/-- The log-sum-exp lies strictly above the larger argument. -/
public theorem maximum_lt_logSumExp (left right : Carrier) :
    lt (maximum left right) (logSumExp left right) := by
  apply maximum_lt_iff.mpr
  constructor
  · have raised := log_strict _ _ (exp_positive left) (exp_lt_sum left right)
    rwa [log_exp] at raised
  · have raised := log_strict _ _ (exp_positive right) (exp_lt_sum right left)
    rwa [log_exp, add_comm] at raised

/-- The log-sum-exp lies at most `log 2` above the larger argument. -/
public theorem logSumExp_le (left right : Carrier) :
    le (logSumExp left right) (add (maximum left right) (logIntegral (add one one))) := by
  have raised := logSumExp_monotone left right (maximum left right) (maximum left right)
    (le_maximum_left left right) (le_maximum_right left right)
  rwa [logSumExp_self] at raised

private theorem logSumExp_le_add (left right left' right' : Carrier) :
    le (logSumExp left right)
      (add (logSumExp left' right')
        (maximum (Probability.Analysis.Real.abs (sub left left'))
          (Probability.Analysis.Real.abs (sub right right')))) := by
  have leftLe : le left (add left'
      (maximum (Probability.Analysis.Real.abs (sub left left'))
        (Probability.Analysis.Real.abs (sub right right')))) :=
    le_add_of_sub_le (le_trans (Probability.Analysis.Real.le_abs _) (le_maximum_left _ _))
  have rightLe : le right (add right'
      (maximum (Probability.Analysis.Real.abs (sub left left'))
        (Probability.Analysis.Real.abs (sub right right')))) :=
    le_add_of_sub_le (le_trans (Probability.Analysis.Real.le_abs _) (le_maximum_right _ _))
  have raised := logSumExp_monotone _ _ _ _ leftLe rightLe
  rwa [logSumExp_translate] at raised

/-- Nonexpansive in the sup norm. -/
public theorem logSumExp_nonexpansive (left right left' right' : Carrier) :
    le (Probability.Analysis.Real.abs (sub (logSumExp left right) (logSumExp left' right')))
      (maximum (Probability.Analysis.Real.abs (sub left left'))
        (Probability.Analysis.Real.abs (sub right right'))) := by
  have upper := sub_le_of_le_add (logSumExp_le_add left right left' right')
  have lower := logSumExp_le_add left' right' left right
  rw [Probability.Analysis.Real.abs_sub_comm left' left,
    Probability.Analysis.Real.abs_sub_comm right' right] at lower
  have reflected := neg_le_neg_iff.mpr (sub_le_of_le_add lower)
  rw [neg_sub] at reflected
  exact Probability.Analysis.Real.abs_le.mpr ⟨reflected, upper⟩

public theorem logSumExp_measurable :
    MeasurableMap (Space.product borel borel) borel
      (fun pair : Carrier × Carrier => logSumExp pair.1 pair.2) :=
  MeasurableMap.comp log_measurable
    (measurable_add (MeasurableMap.comp exp_measurable (Space.first_measurable borel borel))
      (MeasurableMap.comp exp_measurable (Space.second_measurable borel borel)))

end

end Probability.Analysis.Logarithm
