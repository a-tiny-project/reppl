module

public import Probability.Analysis.Logarithm.SumExp
public import Probability.Analysis.Sqrt
public import Probability.Measure.Real.Positive
public import Probability.Measure.Equivalence

/-!
# Log coordinates of the positive reals

On the positive reals the logarithm needs no zero guard, and the exponential
lands back in them, so `Positive.log` and `Positive.exp` are mutually inverse
measurable maps: `positiveLog` is the measurable equivalence `ℝ>0 ≅ ℝ`. Every
positive operation then reads as one coordinate operation: one is zero,
products add, inverses negate, quotients subtract, powers scale, the root
halves and sums take `logSumExp`. The order is the coordinate order.

These operations extend `Positive` here, above its owner in
`Measure/Real/Positive.lean`, because that owner sits below the logarithm. They
follow the owner's rule: each definition is unexposed and is used through its
value equation.
-/

set_option autoImplicit false

namespace Probability.Measure.Real.Positive

open Probability.Real (NNReal ENNReal)
open Probability.Real.Construction

noncomputable section

/-- The log coordinate of a positive real. -/
public def log (value : Positive) : Carrier :=
  Probability.Analysis.Logarithm.logIntegral value.val

public theorem log_eq (value : Positive) :
    log value = Probability.Analysis.Logarithm.logIntegral value.val := by
  unfold log
  rfl

/-- The positive real of a log coordinate. -/
public def exp (value : Carrier) : Positive :=
  ⟨Probability.Analysis.exp value, Probability.Analysis.exp_positive value⟩

public theorem exp_val (value : Carrier) : (exp value).val = Probability.Analysis.exp value := by
  unfold exp
  rfl

public theorem weight_exp (value : Carrier) :
    (exp value).weight = ENNReal.ofReal (Probability.Analysis.exp value) := by
  rw [weight_eq_ofReal, exp_val]

private theorem toNonnegative_positive (value : Positive) :
    NNReal.lt NNReal.zero value.toNonnegative := by
  show Dedekind.lt (NNReal.toReal NNReal.zero) (NNReal.toReal value.toNonnegative)
  rw [toNonnegative_toReal]
  exact value.property

/-- The square root of a positive real. -/
public def sqrt (value : Positive) : Positive :=
  ⟨(Probability.Analysis.sqrt value.toNonnegative).toReal,
    Probability.Analysis.sqrt_positive value.toNonnegative (toNonnegative_positive value)⟩

public theorem sqrt_val (value : Positive) :
    (sqrt value).val = (Probability.Analysis.sqrt value.toNonnegative).toReal := by
  unfold sqrt
  rfl

private theorem sqrt_mul_self (value : Positive) : mul (sqrt value) (sqrt value) = value := by
  apply Subtype.ext
  rw [mul_val, sqrt_val, ← NNReal.toReal_mul, Probability.Analysis.sqrt_square,
    toNonnegative_toReal]

public theorem weight_sqrt (value : Positive) :
    ENNReal.mul (sqrt value).weight (sqrt value).weight = value.weight := by
  rw [← weight_mul, sqrt_mul_self]

public theorem log_exp (value : Carrier) : log (exp value) = value := by
  rw [log_eq, exp_val, Probability.Analysis.log_exp]

public theorem exp_log (value : Positive) : exp (log value) = value := by
  apply Subtype.ext
  rw [exp_val, log_eq, Probability.Analysis.exp_log _ value.property]

public theorem log_measurable : MeasurableMap positiveBorel borel log := by
  unfold log
  exact MeasurableMap.comp Probability.Analysis.Logarithm.log_measurable
    (Space.comap_map (fun value : Positive => value.val) borel)

public theorem exp_measurable : MeasurableMap borel positiveBorel exp := by
  apply (positiveEmbedding.measurableMap_iff (seeds := borel) exp).mpr
  rw [positiveEmbedding_function]
  unfold exp
  exact Probability.Analysis.exp_measurable

public theorem log_one : log one = Dedekind.zero := by
  rw [log_eq, one_val, Probability.Analysis.Logarithm.log_one]

public theorem log_mul (left right : Positive) :
    log (mul left right) = Dedekind.add (log left) (log right) := by
  rw [log_eq, log_eq, log_eq, mul_val,
    Probability.Analysis.Logarithm.log_mul _ _ left.property right.property]

public theorem log_inverse (value : Positive) :
    log (inverse value) = Dedekind.neg (log value) := by
  rw [log_eq, log_eq, inverse_val, Probability.Analysis.Logarithm.log_inverse _ value.property]

public theorem log_div (left right : Positive) :
    log (div left right) = Dedekind.sub (log left) (log right) := by
  rw [log_eq, log_eq, log_eq, div_val, Dedekind.div_eq_mul_inverse,
    Probability.Analysis.Logarithm.log_mul _ _ left.property
      (Dedekind.inverse_of_positive_positive right.property),
    Probability.Analysis.Logarithm.log_inverse _ right.property, Dedekind.sub_eq_add_neg]

public theorem log_pow (value : Positive) (count : Nat) :
    log (pow value count) = Dedekind.mul (log value) (Dedekind.selection.ofRat (count : Rat)) := by
  induction count with
  | zero =>
      rw [pow_zero, log_one, show ((0 : Nat) : Rat) = 0 from rfl, Dedekind.ofRat_zero,
        Dedekind.mul_zero]
  | succ count induction =>
      rw [pow_succ, log_mul, induction, Rat.natCast_add, Dedekind.ofRat_add,
        show ((1 : Nat) : Rat) = 1 from rfl, Dedekind.ofRat_one, Dedekind.mul_add,
        Dedekind.mul_one, Dedekind.add_comm]

public theorem log_sqrt (value : Positive) :
    log (sqrt value) = Dedekind.mul (log value) (Dedekind.selection.ofRat (1 / 2 : Rat)) := by
  have doubled : log value = Dedekind.mul (log (sqrt value)) (Dedekind.selection.ofRat 2) := by
    conv => lhs; rw [← sqrt_mul_self value]
    rw [log_mul, ← Dedekind.one_add_one, Dedekind.mul_add, Dedekind.mul_one]
  rw [doubled, Dedekind.mul_assoc, ← Dedekind.ofRat_mul,
    show (2 : Rat) * (1 / 2) = 1 by
      rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (by decide)], Dedekind.ofRat_one, Dedekind.mul_one]

public theorem log_add (left right : Positive) :
    log (add left right) = Probability.Analysis.Logarithm.logSumExp (log left) (log right) := by
  rw [log_eq, log_eq, log_eq, add_val]
  unfold Probability.Analysis.Logarithm.logSumExp
  rw [Probability.Analysis.exp_log _ left.property, Probability.Analysis.exp_log _ right.property]

public theorem log_le_log_iff (left right : Positive) :
    Dedekind.le (log left) (log right) ↔ Dedekind.le left.val right.val := by
  constructor
  · intro included
    have raised := Probability.Analysis.exp_monotone included
    rwa [log_eq, log_eq, Probability.Analysis.exp_log _ left.property,
      Probability.Analysis.exp_log _ right.property] at raised
  · intro included
    rw [log_eq, log_eq]
    exact Probability.Analysis.Logarithm.log_monotone _ _ left.property included

public theorem log_lt_log_iff (left right : Positive) :
    Dedekind.lt (log left) (log right) ↔ Dedekind.lt left.val right.val := by
  constructor
  · intro less
    have raised := Probability.Analysis.exp_strict less
    rwa [log_eq, log_eq, Probability.Analysis.exp_log _ left.property,
      Probability.Analysis.exp_log _ right.property] at raised
  · intro less
    rw [log_eq, log_eq]
    exact Probability.Analysis.Logarithm.log_strict _ _ left.property less

end

end Probability.Measure.Real.Positive

namespace Probability.Analysis.Logarithm

open Probability.Measure Probability.Measure.Real

noncomputable section

/-- `ℝ>0 ≅ ℝ`: the log coordinate and the exponential are inverse measurable maps. -/
public def positiveLog : MeasurableEquivalence positiveBorel borel where
  forward := Positive.log
  inverse := Positive.exp
  inverse_forward := Positive.exp_log
  forward_inverse := Positive.log_exp
  forward_measurable := Positive.log_measurable
  inverse_measurable := Positive.exp_measurable

public theorem positiveLog_forward : positiveLog.forward = Positive.log := by
  unfold positiveLog
  rfl

public theorem positiveLog_inverse : positiveLog.inverse = Positive.exp := by
  unfold positiveLog
  rfl

end

end Probability.Analysis.Logarithm
