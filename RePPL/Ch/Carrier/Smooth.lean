module

public import Probability.Analysis.Exponential
public import Probability.Analysis.Exponential.Analytic
public import Probability.Analysis.PAP.Boxes
public import Probability.Analysis.Real.PowerSeries.Identity
public import Probability.Analysis.Real.PowerSeries.Reciprocal
public import Probability.Real.Arithmetic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Smooth

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction Probability.Analysis
open Probability.Analysis.Real.FiniteVector (carrier is_open_univ)
open Probability.Analysis.Real.PowerSeries
open Probability.Analysis.PAP

/-- Hyperbolic tangent on Dedekind reals: `(exp x - exp (-x)) / (exp x + exp (-x))`. -/
noncomputable def tanh (x : Carrier) : Carrier :=
  Dedekind.div (Dedekind.sub (exp x) (exp (Dedekind.neg x)))
    (Dedekind.add (exp x) (exp (Dedekind.neg x)))

/-- Logistic sigmoid on Dedekind reals: `1 / (1 + exp (-x))`. -/
noncomputable def logistic (x : Carrier) : Carrier :=
  Dedekind.div Dedekind.one (Dedekind.add Dedekind.one (exp (Dedekind.neg x)))

@[trust_claim] theorem logistic_denom_positive (x : Carrier) :
    Dedekind.lt Dedekind.zero (Dedekind.add Dedekind.one (exp (Dedekind.neg x))) := by
  have h := Dedekind.add_lt_add_le Dedekind.one_positive
    (Dedekind.le_of_lt (exp_positive (Dedekind.neg x)))
  rwa [Dedekind.add_zero] at h

@[trust_claim] theorem logistic_denom_nonzero (x : Carrier) :
    Dedekind.add Dedekind.one (exp (Dedekind.neg x)) ≠ Dedekind.zero :=
  fun h => Dedekind.lt_irrefl Dedekind.zero (h ▸ logistic_denom_positive x)

@[trust_claim] theorem logistic_positive (x : Carrier) :
    Dedekind.lt Dedekind.zero (logistic x) :=
  Dedekind.div_positive Dedekind.one_positive (logistic_denom_positive x)

@[trust_claim] theorem logistic_nonnegative (x : Carrier) :
    Dedekind.le Dedekind.zero (logistic x) :=
  Dedekind.le_of_lt (logistic_positive x)

@[trust_claim] theorem logistic_lt_one (x : Carrier) :
    Dedekind.lt (logistic x) Dedekind.one := by
  have denomGtOne : Dedekind.lt Dedekind.one (Dedekind.add Dedekind.one (exp (Dedekind.neg x))) := by
    have h := Dedekind.add_lt_add_left Dedekind.one (exp_positive (Dedekind.neg x))
    rwa [Dedekind.add_zero] at h
  have h := Dedekind.div_lt_div_of_positive Dedekind.one_positive Dedekind.one_positive denomGtOne
  rwa [Dedekind.div_one] at h

@[trust_claim] theorem logistic_le_one (x : Carrier) :
    Dedekind.le (logistic x) Dedekind.one :=
  Dedekind.le_of_lt (logistic_lt_one x)

@[trust_claim] theorem tanh_denom_positive (x : Carrier) :
    Dedekind.lt Dedekind.zero (Dedekind.add (exp x) (exp (Dedekind.neg x))) := by
  have h := Dedekind.add_lt_add_le (exp_positive x)
    (Dedekind.le_of_lt (exp_positive (Dedekind.neg x)))
  rwa [Dedekind.add_zero] at h

@[trust_claim] theorem tanh_denom_nonzero (x : Carrier) :
    Dedekind.add (exp x) (exp (Dedekind.neg x)) ≠ Dedekind.zero :=
  fun h => Dedekind.lt_irrefl Dedekind.zero (h ▸ tanh_denom_positive x)

@[trust_claim] theorem tanh_lt_one (x : Carrier) :
    Dedekind.lt (tanh x) Dedekind.one := by
  have numLtDenom :
      Dedekind.lt (Dedekind.sub (exp x) (exp (Dedekind.neg x)))
        (Dedekind.add (exp x) (exp (Dedekind.neg x))) := by
    have negLtPos : Dedekind.lt (Dedekind.neg (exp (Dedekind.neg x))) (exp (Dedekind.neg x)) :=
      Dedekind.lt_trans (Dedekind.neg_negative_iff.mp (exp_positive (Dedekind.neg x)))
        (exp_positive (Dedekind.neg x))
    simpa only [Dedekind.sub_eq_add_neg] using Dedekind.add_lt_add_left (exp x) negLtPos
  have h := Dedekind.mul_lt_mul_positive_right numLtDenom
    (Dedekind.inverse_of_positive_positive (tanh_denom_positive x))
  simpa only [tanh, Dedekind.div_eq_mul_inverse,
    Dedekind.mul_inverse_cancel (tanh_denom_nonzero x)] using h

@[trust_claim] theorem neg_one_lt_tanh (x : Carrier) :
    Dedekind.lt (Dedekind.neg Dedekind.one) (tanh x) := by
  have negDenomLtNum :
      Dedekind.lt (Dedekind.neg (Dedekind.add (exp x) (exp (Dedekind.neg x))))
        (Dedekind.sub (exp x) (exp (Dedekind.neg x))) := by
    have negExpLtExp : Dedekind.lt (Dedekind.neg (exp x)) (exp x) :=
      Dedekind.lt_trans (Dedekind.neg_negative_iff.mp (exp_positive x)) (exp_positive x)
    have h := Dedekind.add_lt_add_right (Dedekind.neg (exp (Dedekind.neg x))) negExpLtExp
    rw [← Dedekind.neg_add, ← Dedekind.sub_eq_add_neg] at h
    exact h
  have h := Dedekind.mul_lt_mul_positive_right negDenomLtNum
    (Dedekind.inverse_of_positive_positive (tanh_denom_positive x))
  rw [Dedekind.neg_mul, Dedekind.mul_inverse_cancel (tanh_denom_nonzero x)] at h
  exact h

@[trust_claim] theorem tanh_measurable : MeasurableMap borel borel tanh :=
  measurable_div
    (measurable_sub exp_measurable (MeasurableMap.comp exp_measurable neg_measurable))
    (measurable_add exp_measurable (MeasurableMap.comp exp_measurable neg_measurable))

@[trust_claim] theorem logistic_measurable : MeasurableMap borel borel logistic :=
  measurable_div
    (MeasurableMap.constant borel borel Dedekind.one)
    (measurable_add (MeasurableMap.constant borel borel Dedekind.one)
      (MeasurableMap.comp exp_measurable neg_measurable))

@[trust_claim] theorem analytic_on_tanh :
    AnalyticOn (fun _ : carrier 1 => True) (fun point => tanh (point 0)) := by
  have expPos : AnalyticOn (fun _ : carrier 1 => True) (fun point => exp (point 0)) :=
    analytic_on_exp
  have expNeg : AnalyticOn (fun _ : carrier 1 => True) (fun point => exp (Dedekind.neg (point 0))) :=
    analytic_on_exp_comp (analytic_on_neg (analytic_on_coordinate (is_open_univ 1) 0))
  have num := analytic_on_sub expPos expNeg
  have den := analytic_on_add expPos expNeg
  exact analytic_on_mul num (analytic_on_inverse_comp den (fun point _ => tanh_denom_nonzero (point 0)))

@[trust_claim] theorem analytic_on_logistic :
    AnalyticOn (fun _ : carrier 1 => True) (fun point => logistic (point 0)) := by
  have oneConst : AnalyticOn (fun _ : carrier 1 => True) (fun _ : carrier 1 => Dedekind.one) :=
    analytic_on_constant (is_open_univ 1) Dedekind.one
  have expNeg : AnalyticOn (fun _ : carrier 1 => True) (fun point => exp (Dedekind.neg (point 0))) :=
    analytic_on_exp_comp (analytic_on_neg (analytic_on_coordinate (is_open_univ 1) 0))
  have den := analytic_on_add oneConst expNeg
  exact analytic_on_mul oneConst
    (analytic_on_inverse_comp den (fun point _ => logistic_denom_nonzero (point 0)))

end RePPL.Ch.Carrier.Smooth
