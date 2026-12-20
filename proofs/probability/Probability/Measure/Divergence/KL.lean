module

public import Probability.Analysis.Gamma.Envelope
public import Probability.Analysis.Logarithm.Basic
public import Probability.Analysis.Real.Dominated
public import Probability.Inference.Reciprocal
public import Probability.Measure.Decomposition.RadonNikodym.Finite
public import Probability.Measure.Integral.Density.Finite
public import Probability.Measure.Integral.Density.Ratio
public import Probability.Measure.Integral.Density.Support
public import Probability.Measure.Integral.Real.Nonnegative
public import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Measure.Divergence

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis.Logarithm
open Probability.Analysis.Gamma.Envelope
open Probability.Inference

universe u v

public section

private theorem dedekind_le_of_eq {a b : Carrier} (eq : a = b) : le a b :=
  eq ▸ le_refl a

private theorem ennreal_top_ne_zero : ENNReal.top ≠ ENNReal.zero :=
  fun eq => ENNReal.finite_ne_top NNReal.zero eq.symm

private theorem ennreal_le_add_right (a b : ENNReal) : ENNReal.le a (ENNReal.add a b) := by
  simpa only [ENNReal.add_zero] using ENNReal.add_le_add_left (ENNReal.zero_le b) a

private theorem ofReal_nnreal (v : NNReal) : ENNReal.ofReal v.toReal = ENNReal.finite v :=
  ENNReal.ofReal_toReal_finite v

private theorem ennreal_finite_intro (v : NNReal) : ENNReal.Finite (ENNReal.finite v) :=
  True.intro

private theorem nnreal_toReal_nonneg (x : NNReal) : le zero x.toReal :=
  x.property

private theorem log_lt_sub_one_of_gt_one {x : Carrier} (gtOne : lt one x) :
    lt (logIntegral x) (sub x one) := by
  have twoPos : lt zero (selection.ofRat 2) := by
    rw [← one_add_one]
    real_grind
  have twoNeZero : selection.ofRat 2 ≠ zero := (positive_iff_nonnegative_and_nonzero.mp twoPos).2
  let m : Carrier := div (add one x) (selection.ofRat 2)
  have oneLtM : lt one m := by
    have : lt (add one one) (add one x) := (add_lt_add_left_iff (shift := one)).mpr gtOne
    rw [one_add_one] at this
    have scaled := mul_lt_mul_positive_right this (inverse_of_positive_positive twoPos)
    rw [← div_eq_mul_inverse, ← div_eq_mul_inverse, div_self twoNeZero] at scaled
    exact scaled
  have mLtX : lt m x := by
    have : lt (add one x) (add x x) := (add_lt_add_right_iff (shift := x)).mpr gtOne
    have doubled : add x x = mul x (selection.ofRat 2) := by
      rw [← one_add_one, mul_add, mul_one]
    rw [doubled] at this
    have scaled := mul_lt_mul_positive_right this (inverse_of_positive_positive twoPos)
    rw [mul_assoc, mul_inverse_cancel twoNeZero, mul_one, ← div_eq_mul_inverse] at scaled
    exact scaled
  have mPos : lt zero m := lt_trans one_positive oneLtM
  have b1 := (interval_bounds one m one_positive oneLtM.1).2
  have b2 := (interval_bounds m x mPos mLtX.1).2
  have d1Pos : lt zero (sub m one) := lt_iff_sub_positive.mp oneLtM
  have d2Pos : lt zero (sub x m) := lt_iff_sub_positive.mp mLtX
  have j1Le : le (ENNReal.toReal (J one m)) (sub m one) := by
    rw [div_one] at b1
    exact (ENNReal.le_ofReal_iff_toReal_le (interval_finite one m one_positive) d1Pos.1).mp b1
  have j2Le : le (ENNReal.toReal (J m x)) (div (sub x m) m) := by
    have qNonneg : le zero (div (sub x m) m) := (div_positive d2Pos mPos).1
    exact (ENNReal.le_ofReal_iff_toReal_le (interval_finite m x mPos) qNonneg).mp b2
  have strictFrac : lt (div (sub x m) m) (sub x m) := by
    have invLt : lt (inverse m) one := by
      have h := inverse_lt_inverse_of_positive one_positive mPos oneLtM
      rwa [inverse_one] at h
    have h := mul_lt_mul_positive_left invLt d2Pos
    rwa [mul_one, ← div_eq_mul_inverse] at h
  have logSplit : logIntegral x = add (ENNReal.toReal (J one m)) (ENNReal.toReal (J m x)) := by
    have diff := log_difference one x one_positive gtOne.1
    rw [log_one, zero_add] at diff
    rw [diff, interval_add one m x oneLtM.1 mLtX.1]
    rcases ENNReal.exists_finite_of_finite (interval_finite one m one_positive) with ⟨a, ha⟩
    rcases ENNReal.exists_finite_of_finite (interval_finite m x mPos) with ⟨b, hb⟩
    rw [ha, hb]
    rfl
  have sumLt : lt (add (ENNReal.toReal (J one m)) (ENNReal.toReal (J m x)))
      (add (sub m one) (sub x m)) :=
    lt_of_le_of_lt
      (add_le_add_right_iff.mpr j1Le)
      (add_lt_add_left_iff.mpr (lt_of_le_of_lt j2Le strictFrac))
  have cancel : add (sub m one) (sub x m) = sub x one := by real_grind
  rw [logSplit, ← cancel]
  exact sumLt

/-- The logarithm lies strictly below its tangent line away from one. -/
@[trust_claim] theorem log_lt_sub_one_of_ne_one {x : Carrier} (positive : lt zero x)
    (neOne : x ≠ one) : lt (logIntegral x) (sub x one) := by
  rcases le_total x one with leOne | geOne
  · have below : lt x one := ⟨leOne, fun rev => neOne (le_antisymm leOne rev)⟩
    have twoPos : lt zero (selection.ofRat 2) := by
      rw [← one_add_one]
      real_grind
    have twoNeZero : selection.ofRat 2 ≠ zero := (positive_iff_nonnegative_and_nonzero.mp twoPos).2
    let m : Carrier := div (add x one) (selection.ofRat 2)
    have xLtM : lt x m := by
      have : lt (add x x) (add x one) := (add_lt_add_left_iff (shift := x)).mpr below
      have doubled : add x x = mul x (selection.ofRat 2) := by
        rw [← one_add_one, mul_add, mul_one]
      rw [doubled] at this
      have scaled := mul_lt_mul_positive_right this (inverse_of_positive_positive twoPos)
      rw [mul_assoc, mul_inverse_cancel twoNeZero, mul_one, ← div_eq_mul_inverse] at scaled
      exact scaled
    have mLtOne : lt m one := by
      have : lt (add x one) (add one one) := (add_lt_add_right_iff (shift := one)).mpr below
      rw [one_add_one] at this
      have scaled := mul_lt_mul_positive_right this (inverse_of_positive_positive twoPos)
      rw [← div_eq_mul_inverse, ← div_eq_mul_inverse, div_self twoNeZero] at scaled
      exact scaled
    have mPos : lt zero m := lt_trans positive xLtM
    have d1Pos : lt zero (sub m x) := lt_iff_sub_positive.mp xLtM
    have d2Pos : lt zero (sub one m) := lt_iff_sub_positive.mp mLtOne
    have b1 := (interval_bounds x m positive xLtM.1).1
    have b2 := (interval_bounds m one mPos mLtOne.1).1
    have j1Ge : le (div (sub m x) m) (ENNReal.toReal (J x m)) := by
      exact (ENNReal.ofReal_le_iff_le_toReal (interval_finite x m positive)).mp b1
    have j2Ge : le (sub one m) (ENNReal.toReal (J m one)) := by
      rw [div_one] at b2
      exact (ENNReal.ofReal_le_iff_le_toReal (interval_finite m one mPos)).mp b2
    have strictFrac : lt (sub m x) (div (sub m x) m) := by
      have invGtM : lt one (inverse m) := by
        have h := inverse_lt_inverse_of_positive mPos one_positive mLtOne
        rwa [inverse_one] at h
      have h := mul_lt_mul_positive_left invGtM d1Pos
      rwa [mul_one, ← div_eq_mul_inverse] at h
    have sumGt : lt (add (sub m x) (sub one m))
        (add (ENNReal.toReal (J x m)) (ENNReal.toReal (J m one))) :=
      lt_of_lt_of_le
        (add_lt_add_right_iff.mpr (lt_of_lt_of_le strictFrac j1Ge))
        (add_le_add_left_iff.mpr j2Ge)
    have jSplit : ENNReal.toReal (J x one) =
        add (ENNReal.toReal (J x m)) (ENNReal.toReal (J m one)) := by
      rw [interval_add x m one xLtM.1 mLtOne.1]
      rcases ENNReal.exists_finite_of_finite (interval_finite x m positive) with ⟨a, ha⟩
      rcases ENNReal.exists_finite_of_finite (interval_finite m one mPos) with ⟨b, hb⟩
      rw [ha, hb]
      rfl
    have logNeg : logIntegral x = neg (ENNReal.toReal (J x one)) := by
      have diff := log_difference x one positive below.1
      rw [log_one] at diff
      apply add_right_cancel (right := ENNReal.toReal (J x one))
      rw [← diff, add_comm, add_neg]
    have cancel : add (sub m x) (sub one m) = sub one x := by real_grind
    rw [cancel, ← jSplit] at sumGt
    have negated := neg_lt_neg_iff.mpr sumGt
    rw [← logNeg] at negated
    have negSub : neg (sub one x) = sub x one := by real_grind
    rwa [negSub] at negated
  · exact log_lt_sub_one_of_gt_one ⟨geOne, fun rev => neOne (le_antisymm rev geOne)⟩

/-- Real-valued pointwise KL divergence integrand `x log x - x + 1`. -/
@[expose] noncomputable def klIntegrandReal (x : Carrier) : Carrier :=
  sub (add (mul x (logIntegral x)) one) x

/-- Pointwise KL integrand `x log x - x + 1` is nonnegative on the positive ray. -/
@[trust_claim] theorem klIntegrandReal_nonneg {x : Carrier} (positive : lt zero x) :
    le zero (klIntegrandReal x) := by
  have invPos : lt zero (inverse x) := inverse_of_positive_positive positive
  have tangent := log_le_sub_one invPos
  rw [log_inverse x positive] at tangent
  have scaled := mul_le_mul_nonnegative_left tangent positive.1
  rw [mul_sub, mul_inverse_cancel_of_positive positive, mul_one] at scaled
  unfold klIntegrandReal
  real_grind

/-- Pointwise KL integrand `x log x - x + 1` is strictly positive away from one. -/
@[trust_claim] theorem klIntegrandReal_pos_of_ne_one {x : Carrier} (positive : lt zero x)
    (neOne : x ≠ one) : lt zero (klIntegrandReal x) := by
  have invPos : lt zero (inverse x) := inverse_of_positive_positive positive
  have invNeOne : inverse x ≠ one := by
    intro eqOne
    have h := congrArg (mul x) eqOne
    rw [mul_inverse_cancel_of_positive positive, mul_one] at h
    exact neOne h.symm
  have tangent := log_lt_sub_one_of_ne_one invPos invNeOne
  rw [log_inverse x positive] at tangent
  have scaled := mul_lt_mul_positive_left tangent positive
  rw [mul_sub, mul_inverse_cancel_of_positive positive, mul_one] at scaled
  unfold klIntegrandReal
  real_grind

/-- Extended nonnegative pointwise KL integrand `r ↦ r log r - r + 1`, with
`0 ↦ 1` and `⊤ ↦ ⊤`. -/
@[expose] noncomputable def klIntegrand : ENNReal → ENNReal
  | .finite x => by
      classical
      exact if x = NNReal.zero then ENNReal.one
        else ENNReal.ofReal (klIntegrandReal x.toReal)
  | .top => ENNReal.top

@[simp] theorem klIntegrand_zero : klIntegrand ENNReal.zero = ENNReal.one := by
  classical
  change (if NNReal.zero = NNReal.zero then ENNReal.one
    else ENNReal.ofReal (klIntegrandReal NNReal.zero.toReal)) = ENNReal.one
  rw [ite_eq_left rfl]

@[simp] theorem klIntegrand_one : klIntegrand ENNReal.one = ENNReal.zero := by
  classical
  have neZero : NNReal.one ≠ NNReal.zero := by
    intro eqZero
    have := congrArg NNReal.toReal eqZero
    exact one_positive.2 (dedekind_le_of_eq this)
  change (if NNReal.one = NNReal.zero then ENNReal.one
    else ENNReal.ofReal (klIntegrandReal NNReal.one.toReal)) = ENNReal.zero
  rw [ite_eq_right neZero]
  unfold klIntegrandReal
  rw [NNReal.toReal_one, log_one, mul_zero, zero_add, sub_self, ENNReal.ofReal_zero]

@[simp] theorem klIntegrand_top : klIntegrand ENNReal.top = ENNReal.top := rfl

theorem klIntegrand_finite_pos {x : NNReal} (nonzero : x ≠ NNReal.zero) :
    klIntegrand (ENNReal.finite x) = ENNReal.ofReal (klIntegrandReal x.toReal) := by
  classical
  unfold klIntegrand
  exact ite_eq_right nonzero

private theorem nnreal_pos_of_ne_zero {x : NNReal} (nonzero : x ≠ NNReal.zero) :
    lt zero x.toReal := by
  refine ⟨x.property, fun leZero => nonzero ?_⟩
  apply NNReal.ext
  exact le_antisymm leZero x.property

/-- `klIntegrand r = 0` holds if and only if `r = 1`. -/
@[trust_claim] theorem klIntegrand_eq_zero_iff (r : ENNReal) :
    klIntegrand r = ENNReal.zero ↔ r = ENNReal.one := by
  constructor
  · intro vanished
    cases r with
    | top =>
        exact False.elim (ennreal_top_ne_zero vanished)
    | finite x =>
        by_cases h0 : x = NNReal.zero
        · subst h0
          rw [show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, klIntegrand_zero] at vanished
          exact False.elim (ENNReal.one_ne_zero vanished)
        · rw [klIntegrand_finite_pos h0] at vanished
          have nonpos := ENNReal.ofReal_eq_zero_iff.mp vanished
          apply congrArg ENNReal.finite
          apply NNReal.ext
          apply Classical.byContradiction
          intro neOne
          have pos := klIntegrandReal_pos_of_ne_one (nnreal_pos_of_ne_zero h0) neOne
          exact pos.2 nonpos
  · intro eqOne
    subst eqOne
    exact klIntegrand_one

/-- Composition of `klIntegrand` with a measurable extended function is measurable. -/
@[trust_claim] theorem klIntegrand_comp_measurable {α : Type u} {space : Space α}
    {f : α → ENNReal} (measurable : ENNRealMeasurable space f) :
    ENNRealMeasurable space (fun x => klIntegrand (f x)) := by
  classical
  have toRealMeas : MeasurableMap space borel (fun x => (f x).toReal) :=
    MeasurableMap.comp toReal_measurable measurable.measurableMap
  have logMeas : MeasurableMap space borel (fun x => logIntegral (f x).toReal) :=
    MeasurableMap.comp log_measurable toRealMeas
  have realExprMeas : MeasurableMap space borel (fun x => klIntegrandReal (f x).toReal) :=
    measurable_sub
      (measurable_add (measurable_mul toRealMeas logMeas)
        (MeasurableMap.constant space borel one))
      toRealMeas
  have pieces := ENNRealMeasurable.piecewise
    (measurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero))
    (ENNRealMeasurable.constant space ENNReal.one)
    (ENNRealMeasurable.piecewise
      (measurable.eq_set (ENNRealMeasurable.constant space ENNReal.top))
      (ENNRealMeasurable.constant space ENNReal.top)
      (ofReal_measurable.comp realExprMeas))
  refine (congrArg (ENNRealMeasurable space) (funext fun x => ?_)).mpr pieces
  unfold ennrealPiecewise
  dsimp only
  by_cases h0 : f x = ENNReal.zero
  · rw [ite_eq_left h0, h0, klIntegrand_zero]
  · rw [ite_eq_right h0]
    by_cases hT : f x = ENNReal.top
    · rw [ite_eq_left hT, hT, klIntegrand_top]
    · rw [ite_eq_right hT]
      cases hfx : f x with
      | top => exact False.elim (hT hfx)
      | finite v =>
          have vNe0 : v ≠ NNReal.zero := fun eq => h0 (by rw [hfx, eq]; rfl)
          rw [klIntegrand_finite_pos vNe0, ENNReal.toReal_finite]

/-- Tangent lower bound on `klIntegrand` at `t ≥ 1`:
`r log t + 1 ≤ klIntegrand r + t`. -/
theorem klIntegrand_tangent_ge_one (r : ENNReal) {t : Carrier} (geOne : le one t) :
    ENNReal.le
      (ENNReal.add (ENNReal.mul r (ENNReal.ofReal (logIntegral t))) ENNReal.one)
      (ENNReal.add (klIntegrand r) (ENNReal.ofReal t)) := by
  have tPos : lt zero t := lt_of_lt_of_le one_positive geOne
  have logNonneg : le zero (logIntegral t) := by
    rw [← log_one]
    exact log_monotone one t one_positive geOne
  cases r with
  | top =>
      rw [klIntegrand_top, ENNReal.top_add]
      exact ENNReal.le_top _
  | finite x =>
      by_cases h0 : x = NNReal.zero
      · subst h0
        show ENNReal.le (ENNReal.add (ENNReal.mul ENNReal.zero _) ENNReal.one)
          (ENNReal.add (klIntegrand ENNReal.zero) (ENNReal.ofReal t))
        rw [ENNReal.zero_mul, ENNReal.zero_add, klIntegrand_zero]
        exact ennreal_le_add_right ENNReal.one (ENNReal.ofReal t)
      · have xPos : lt zero x.toReal := nnreal_pos_of_ne_zero h0
        have ratioPos : lt zero (div x.toReal t) := div_positive xPos tPos
        have gapNonneg : le zero (klIntegrandReal (div x.toReal t)) :=
          klIntegrandReal_nonneg ratioPos
        have scaled := mul_nonnegative tPos.1 gapNonneg
        have logRatio : logIntegral (div x.toReal t) = sub (logIntegral x.toReal) (logIntegral t) := by
          rw [div_eq_mul_inverse, log_mul x.toReal (inverse t) xPos (inverse_of_positive_positive tPos),
            log_inverse t tPos, sub_eq_add_neg]
        have tNeZero : t ≠ zero := (positive_iff_nonnegative_and_nonzero.mp tPos).2
        have mulDiv : mul t (div x.toReal t) = x.toReal := by
          rw [div_eq_mul_inverse, mul_comm x.toReal, ← mul_assoc, mul_inverse_cancel tNeZero, one_mul]
        have expand : mul t (klIntegrandReal (div x.toReal t)) =
            sub (add (klIntegrandReal x.toReal) t) (add (mul x.toReal (logIntegral t)) one) := by
          unfold klIntegrandReal
          rw [logRatio, mul_sub, mul_add, ← mul_assoc, mulDiv, mul_one]
          real_grind
        rw [expand] at scaled
        have ineq : le (add (mul x.toReal (logIntegral t)) one) (add (klIntegrandReal x.toReal) t) := by
          real_grind
        rw [klIntegrand_finite_pos h0, ← ofReal_nnreal x,
          ← ofReal_mul (nnreal_toReal_nonneg x) logNonneg, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (mul_nonnegative (nnreal_toReal_nonneg x) logNonneg) one_positive.1,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg xPos) tPos.1]
        exact ENNReal.ofReal_monotone ineq

/-- Tangent lower bound on `klIntegrand` at `0 < t ≤ 1`:
`1 ≤ klIntegrand r + r (-log t) + t`. -/
theorem klIntegrand_tangent_lt_one (r : ENNReal) {t : Carrier} (tPos : lt zero t)
    (leOne : le t one) :
    ENNReal.le ENNReal.one
      (ENNReal.add (klIntegrand r)
        (ENNReal.add (ENNReal.mul r (ENNReal.ofReal (neg (logIntegral t))))
          (ENNReal.ofReal t))) := by
  have negLogNonneg : le zero (neg (logIntegral t)) := by
    have h := log_monotone t one tPos leOne
    rw [log_one] at h
    simpa only [neg_zero] using neg_le_neg_iff.mpr h
  cases r with
  | top =>
      rw [klIntegrand_top, ENNReal.top_add]
      exact ENNReal.le_top _
  | finite x =>
      by_cases h0 : x = NNReal.zero
      · subst h0
        show ENNReal.le ENNReal.one (ENNReal.add (klIntegrand ENNReal.zero) _)
        rw [klIntegrand_zero]
        exact ennreal_le_add_right ENNReal.one _
      · have xPos : lt zero x.toReal := nnreal_pos_of_ne_zero h0
        have ratioPos : lt zero (div x.toReal t) := div_positive xPos tPos
        have gapNonneg : le zero (klIntegrandReal (div x.toReal t)) :=
          klIntegrandReal_nonneg ratioPos
        have scaled := mul_nonnegative tPos.1 gapNonneg
        have logRatio : logIntegral (div x.toReal t) = sub (logIntegral x.toReal) (logIntegral t) := by
          rw [div_eq_mul_inverse, log_mul x.toReal (inverse t) xPos (inverse_of_positive_positive tPos),
            log_inverse t tPos, sub_eq_add_neg]
        have tNeZero : t ≠ zero := (positive_iff_nonnegative_and_nonzero.mp tPos).2
        have mulDiv : mul t (div x.toReal t) = x.toReal := by
          rw [div_eq_mul_inverse, mul_comm x.toReal, ← mul_assoc, mul_inverse_cancel tNeZero, one_mul]
        have expand : mul t (klIntegrandReal (div x.toReal t)) =
            sub (add (klIntegrandReal x.toReal) (add (mul x.toReal (neg (logIntegral t))) t)) one := by
          unfold klIntegrandReal
          rw [logRatio, mul_sub, mul_add, ← mul_assoc, mulDiv, mul_one]
          real_grind
        rw [expand] at scaled
        have ineq : le one
            (add (klIntegrandReal x.toReal) (add (mul x.toReal (neg (logIntegral t))) t)) := by
          real_grind
        rw [klIntegrand_finite_pos h0, ← ofReal_nnreal x,
          ← ofReal_mul (nnreal_toReal_nonneg x) negLogNonneg,
          ← ENNReal.ofReal_add (mul_nonnegative (nnreal_toReal_nonneg x) negLogNonneg) tPos.1,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg xPos)
            (add_nonnegative (mul_nonnegative (nnreal_toReal_nonneg x) negLogNonneg) tPos.1),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_monotone ineq

/-- Chain-rule pointwise identity for `klIntegrand (r * g)` when `1 ≤ r < ⊤`. -/
theorem klIntegrand_mul_ge_one {r : NNReal} (geOne : le one r.toReal) (g : ENNReal) :
    ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) g))
        (ENNReal.ofReal (mul r.toReal (logIntegral r.toReal))) =
      ENNReal.add (klIntegrand (ENNReal.finite r))
        (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand g))
          (ENNReal.mul g (ENNReal.ofReal (mul r.toReal (logIntegral r.toReal))))) := by
  have rPos : lt zero r.toReal := lt_of_lt_of_le one_positive geOne
  have rNeZero : r ≠ NNReal.zero := by
    intro eqZero
    have := congrArg NNReal.toReal eqZero
    exact rPos.2 (dedekind_le_of_eq this)
  have logRNonneg : le zero (logIntegral r.toReal) := by
    rw [← log_one]
    exact log_monotone one r.toReal one_positive geOne
  have rLogRNonneg : le zero (mul r.toReal (logIntegral r.toReal)) :=
    mul_nonnegative rPos.1 logRNonneg
  cases g with
  | top =>
      have rfNeZero : ENNReal.finite r ≠ ENNReal.zero := fun eq => rNeZero (ENNReal.finite_injective eq)
      rw [ENNReal.mul_top_of_ne_zero rfNeZero, klIntegrand_top, ENNReal.top_add,
        ENNReal.mul_top_of_ne_zero rfNeZero, ENNReal.top_add, ENNReal.add_top]
  | finite y =>
      by_cases hy : y = NNReal.zero
      · subst hy
        show ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) ENNReal.zero)) _ =
          ENNReal.add (klIntegrand (ENNReal.finite r))
            (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand ENNReal.zero))
              (ENNReal.mul ENNReal.zero _))
        rw [ENNReal.mul_zero, klIntegrand_zero, ENNReal.zero_mul, ENNReal.add_zero,
          ENNReal.mul_one, klIntegrand_finite_pos rNeZero, ← ofReal_nnreal r,
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add one_positive.1 rLogRNonneg,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg rPos) rPos.1]
        apply congrArg ENNReal.ofReal
        unfold klIntegrandReal
        real_grind
      · have yPos : lt zero y.toReal := nnreal_pos_of_ne_zero hy
        have ryPos : lt zero (NNReal.mul r y).toReal := by
          rw [NNReal.toReal_mul]
          exact mul_positive rPos yPos
        have ryNeZero : NNReal.mul r y ≠ NNReal.zero := by
          intro eqZero
          have := congrArg NNReal.toReal eqZero
          exact ryPos.2 (dedekind_le_of_eq this)
        rw [ENNReal.finite_mul_finite, klIntegrand_finite_pos ryNeZero,
          klIntegrand_finite_pos rNeZero, klIntegrand_finite_pos hy,
          ← ofReal_nnreal r, ← ofReal_nnreal y,
          ← ofReal_mul rPos.1 (klIntegrandReal_nonneg yPos),
          ← ofReal_mul yPos.1 rLogRNonneg,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg ryPos) rLogRNonneg,
          ← ENNReal.ofReal_add (mul_nonnegative rPos.1 (klIntegrandReal_nonneg yPos))
            (mul_nonnegative yPos.1 rLogRNonneg),
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg rPos)
            (add_nonnegative (mul_nonnegative rPos.1 (klIntegrandReal_nonneg yPos))
              (mul_nonnegative yPos.1 rLogRNonneg))]
        apply congrArg ENNReal.ofReal
        unfold klIntegrandReal
        rw [NNReal.toReal_mul, log_mul r.toReal y.toReal rPos yPos]
        real_grind

/-- Chain-rule pointwise identity for `klIntegrand (r * g)` when `0 < r ≤ 1`. -/
theorem klIntegrand_mul_lt_one {r : NNReal} (rNeZero : r ≠ NNReal.zero)
    (leOne : le r.toReal one) (g : ENNReal) :
    ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) g))
        (ENNReal.mul g (ENNReal.ofReal (mul r.toReal (neg (logIntegral r.toReal))))) =
      ENNReal.add (klIntegrand (ENNReal.finite r))
        (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand g))
          (ENNReal.ofReal (mul r.toReal (neg (logIntegral r.toReal))))) := by
  have rPos : lt zero r.toReal := nnreal_pos_of_ne_zero rNeZero
  have negLogRNonneg : le zero (neg (logIntegral r.toReal)) := by
    have h := log_monotone r.toReal one rPos leOne
    rw [log_one] at h
    simpa only [neg_zero] using neg_le_neg_iff.mpr h
  have rNegLogRNonneg : le zero (mul r.toReal (neg (logIntegral r.toReal))) :=
    mul_nonnegative rPos.1 negLogRNonneg
  cases g with
  | top =>
      have rfNeZero : ENNReal.finite r ≠ ENNReal.zero := fun eq => rNeZero (ENNReal.finite_injective eq)
      rw [ENNReal.mul_top_of_ne_zero rfNeZero, klIntegrand_top, ENNReal.top_add,
        ENNReal.mul_top_of_ne_zero rfNeZero, ENNReal.top_add, ENNReal.add_top]
  | finite y =>
      by_cases hy : y = NNReal.zero
      · subst hy
        show ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) ENNReal.zero))
            (ENNReal.mul ENNReal.zero _) =
          ENNReal.add (klIntegrand (ENNReal.finite r))
            (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand ENNReal.zero)) _)
        rw [ENNReal.mul_zero, klIntegrand_zero, ENNReal.zero_mul, ENNReal.add_zero,
          ENNReal.mul_one, klIntegrand_finite_pos rNeZero, ← ofReal_nnreal r,
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add rPos.1 rNegLogRNonneg,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg rPos)
            (add_nonnegative rPos.1 rNegLogRNonneg)]
        apply congrArg ENNReal.ofReal
        unfold klIntegrandReal
        real_grind
      · have yPos : lt zero y.toReal := nnreal_pos_of_ne_zero hy
        have ryPos : lt zero (NNReal.mul r y).toReal := by
          rw [NNReal.toReal_mul]
          exact mul_positive rPos yPos
        have ryNeZero : NNReal.mul r y ≠ NNReal.zero := by
          intro eqZero
          have := congrArg NNReal.toReal eqZero
          exact ryPos.2 (dedekind_le_of_eq this)
        rw [ENNReal.finite_mul_finite, klIntegrand_finite_pos ryNeZero,
          klIntegrand_finite_pos rNeZero, klIntegrand_finite_pos hy,
          ← ofReal_nnreal r, ← ofReal_nnreal y,
          ← ofReal_mul yPos.1 rNegLogRNonneg,
          ← ofReal_mul rPos.1 (klIntegrandReal_nonneg yPos),
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg ryPos)
            (mul_nonnegative yPos.1 rNegLogRNonneg),
          ← ENNReal.ofReal_add (mul_nonnegative rPos.1 (klIntegrandReal_nonneg yPos)) rNegLogRNonneg,
          ← ENNReal.ofReal_add (klIntegrandReal_nonneg rPos)
            (add_nonnegative (mul_nonnegative rPos.1 (klIntegrandReal_nonneg yPos)) rNegLogRNonneg)]
        apply congrArg ENNReal.ofReal
        unfold klIntegrandReal
        rw [NNReal.toReal_mul, log_mul r.toReal y.toReal rPos yPos]
        real_grind

/-- Measures how much information is lost when an approximating distribution `ν`
is used in place of a target distribution `μ` (the *Kullback-Leibler divergence*
`KL(μ ‖ ν)`). Equals `0` when the two distributions match, grows larger as `ν`
assigns low probability to outcomes that `μ` favors, and becomes infinite if `μ`
places mass where `ν` assigns zero probability.

Evaluated in `ENNReal` (`[0, ∞]`). Equals `ENNReal.top` whenever `μ` or `ν` is
non-finite or `μ` fails to be absolutely continuous with respect to `ν`. When
both measures are finite and `μ ≪ ν`, integrates the nonnegative Bregman
integrand `r log r - r + 1` against `ν` for any Radon-Nikodym derivative
`r = dμ/dν`. -/
@[expose] noncomputable def kl {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal := by
  classical
  exact if h : Measure.IsFinite μ ∧ Measure.IsFinite ν ∧ Measure.AbsolutelyContinuous μ ν then
    lintegral ν (fun x => klIntegrand ((Measure.RadonNikodymDerivative.ofFinite h.1 h.2.1 h.2.2).density x))
  else
    ENNReal.top

/-- Missing support (`¬ μ ≪ ν`) yields infinite KL divergence. -/
@[trust_claim] theorem kl_of_not_ac {α : Type u} {space : Space α}
    {μ ν : Measure space} (notAC : ¬ Measure.AbsolutelyContinuous μ ν) :
    kl μ ν = ENNReal.top := by
  classical
  unfold kl
  exact dite_eq_right (fun h => notAC h.2.2)

/-- KL divergence evaluated via any measurable Radon-Nikodym density `r` of `μ`
against `ν`. -/
@[trust_claim] theorem kl_eq_lintegral_of_isDensity {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) :
    kl μ ν = lintegral ν (fun x => klIntegrand (r x)) := by
  classical
  have hAC : Measure.AbsolutelyContinuous μ ν := isDensity.absolutelyContinuous
  unfold kl
  rw [dite_eq_left ⟨hμ, hν, hAC⟩]
  let rn := Measure.RadonNikodymDerivative.ofFinite hμ hν hAC
  have aeEq : ν.AEEq rn.density r :=
    rn.reconstruct.ae_eq isDensity (Measure.SigmaFinite.ofFinite hν) rn.density_measurable rMeas
  exact lintegral_congr_ae (aeEq.mono fun _ eq => congrArg klIntegrand eq)

/-- Any finite measure has zero KL divergence from itself. -/
@[trust_claim] theorem kl_self {α : Type u} {space : Space α}
    {μ : Measure space} (hμ : Measure.IsFinite μ) :
    kl μ μ = ENNReal.zero := by
  have isD : Measure.IsDensity μ μ (fun _ => ENNReal.one) := (Measure.withDensity_one μ).symm
  rw [kl_eq_lintegral_of_isDensity hμ hμ (ENNRealMeasurable.constant space ENNReal.one) isD]
  have zeroFn : (fun _ : α => klIntegrand ENNReal.one) = fun _ => ENNReal.zero :=
    funext fun _ => klIntegrand_one
  rw [zeroFn, lintegral_zero]

/-- Identifiability of KL divergence: two finite distributions have zero KL
divergence if and only if they assign the exact same probability to every event.

Requires `Measure.IsFinite μ` and `Measure.IsFinite ν` (satisfied automatically
by probability measures). -/
@[trust_claim] theorem kl_eq_zero_iff {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν) :
    kl μ ν = ENNReal.zero ↔ μ = ν := by
  constructor
  · intro zeroKL
    have hAC : Measure.AbsolutelyContinuous μ ν := by
      apply Classical.byContradiction
      intro notAC
      rw [kl_of_not_ac notAC] at zeroKL
      exact ennreal_top_ne_zero zeroKL
    let rn := Measure.RadonNikodymDerivative.ofFinite hμ hν hAC
    rw [kl_eq_lintegral_of_isDensity hμ hν rn.density_measurable rn.reconstruct] at zeroKL
    have aeZero := (lintegral_eq_zero_iff (klIntegrand_comp_measurable rn.density_measurable)).mp zeroKL
    have aeOne : ν.AEEq rn.density (fun _ => ENNReal.one) :=
      aeZero.mono fun _ eq => (klIntegrand_eq_zero_iff _).mp eq
    calc
      μ = ν.withDensity rn.density := rn.reconstruct_eq
      _ = ν.withDensity (fun _ => ENNReal.one) := Measure.withDensity_congr_ae aeOne
      _ = ν := Measure.withDensity_one ν
  · intro eq
    subst eq
    exact kl_self hμ

/-- Against a `σ`-finite base measure, two finite measures with measurable
densities `p` and `q` have zero KL divergence if and only if `p = q` almost
everywhere. -/
@[trust_claim] theorem kl_eq_zero_iff_ae_density_eq {α : Type u} {space : Space α}
    {μ ν base : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν)
    (baseSigma : Measure.SigmaFinite base) {p q : α → ENNReal}
    (pMeas : ENNRealMeasurable space p) (qMeas : ENNRealMeasurable space q)
    (hp : Measure.IsDensity μ base p) (hq : Measure.IsDensity ν base q) :
    kl μ ν = ENNReal.zero ↔ base.AEEq p q := by
  rw [kl_eq_zero_iff hμ hν, hp.eq_withDensity, hq.eq_withDensity]
  exact Measure.withDensity_eq_iff_aeEq baseSigma pMeas qMeas

/-- KL divergence expressed via densities `p` and `q` against a common base
measure when `μ ≪ ν`. -/
@[trust_claim] theorem kl_eq_lintegral_common_base {α : Type u} {space : Space α}
    {μ ν base : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν)
    {p q : α → ENNReal} (pMeas : ENNRealMeasurable space p) (qMeas : ENNRealMeasurable space q)
    (hp : Measure.IsDensity μ base p) (hq : Measure.IsDensity ν base q)
    (hAC : Measure.AbsolutelyContinuous μ ν) :
    kl μ ν = lintegral base (fun x => ENNReal.mul (q x) (klIntegrand (ENNReal.densityRatio (p x) (q x)))) := by
  let ratio : α → ENNReal := fun x => ENNReal.densityRatio (p x) (q x)
  have ratioMeas : ENNRealMeasurable space ratio := pMeas.densityRatio qMeas
  have pFinite : base.AE (fun x => p x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density pMeas hp hμ.univ_finite
  have qFinite : base.AE (fun x => q x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density qMeas hq hν.univ_finite
  have vanishing : space.Measurable (fun x => q x = ENNReal.zero) :=
    qMeas.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have νNull : ν (fun x => q x = ENNReal.zero) = ENNReal.zero := by
    rw [hq.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff qMeas vanishing).mpr
    exact base.null_empty.mono fun _ member => member.2 member.1
  have μNull : μ (fun x => q x = ENNReal.zero) = ENNReal.zero := hAC vanishing νNull
  rw [hp.eq_withDensity] at μNull
  have suppNull := (Measure.withDensity_apply_eq_zero_iff pMeas vanishing).mp μNull
  have suppAE : base.AE (fun x => ¬ (q x = ENNReal.zero ∧ p x ≠ ENNReal.zero)) :=
    Measure.NullSet.mono suppNull fun _ h => Classical.byContradiction h
  have reconAE : base.AEEq (fun x => ENNReal.mul (q x) (ratio x)) p := by
    refine ((pFinite.and qFinite).and suppAE).mono fun x hx => ?_
    obtain ⟨⟨hpFin, hqFin⟩, hSupp⟩ := hx
    show ENNReal.mul (q x) (ENNReal.densityRatio (p x) (q x)) = p x
    by_cases hq0 : q x = ENNReal.zero
    · have hp0 : p x = ENNReal.zero := Classical.byContradiction fun hne => hSupp ⟨hq0, hne⟩
      rw [hq0, hp0, ENNReal.zero_mul]
    · rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hpFin) with ⟨pv, hpv⟩
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hqFin) with ⟨qv, hqv⟩
      have qvNe : qv ≠ NNReal.zero := fun eq => hq0 (by rw [hqv, eq]; rfl)
      rw [hpv, hqv]
      have mulEq : ENNReal.mul (ENNReal.finite qv) (ENNReal.finite (NNReal.div pv qv)) =
          ENNReal.finite pv := by
        rw [ENNReal.finite_mul_finite, NNReal.mul_div_cancel pv qvNe]
      have ratioEq : ENNReal.densityRatio (ENNReal.finite pv) (ENNReal.finite qv) =
          ENNReal.finite (NNReal.div pv qv) := by
        rw [← mulEq]
        exact ENNReal.densityRatio_mul_of_finite (reference := ENNReal.finite qv)
          (ennreal_finite_intro qv)
          (fun eq => qvNe (ENNReal.finite_injective eq)) (ENNReal.finite (NNReal.div pv qv))
      rw [ratioEq, mulEq]
  have isD : Measure.IsDensity μ ν ratio := by
    rw [Measure.IsDensity, hp.eq_withDensity, hq.eq_withDensity,
      Measure.withDensity_withDensity base qMeas ratioMeas]
    exact (Measure.withDensity_congr_ae reconAE).symm
  rw [kl_eq_lintegral_of_isDensity hμ hν ratioMeas isD, hq.eq_withDensity,
    lintegral_withDensity base qMeas (klIntegrand_comp_measurable ratioMeas)]

/-- Signed real log-ratio of an `ENNReal` density, zero at `0` and `⊤`. -/
@[expose] noncomputable def logRatioReal (r : ENNReal) : Carrier :=
  logIntegral r.toReal

theorem logRatioReal_comp_measurable {α : Type u} {space : Space α}
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r) :
    MeasurableMap space borel (fun x => logRatioReal (r x)) :=
  MeasurableMap.comp log_measurable (MeasurableMap.comp toReal_measurable rMeas.measurableMap)

/-- Negative part of `log r` integrated against `μ = ν.withDensity r` is always
at most `1` for probability measures, and `KL(μ ‖ ν) + ∫ (log r)⁻ dμ = ∫ (log r)⁺ dμ`. -/
@[trust_claim] theorem kl_add_negLog_eq_posLog {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) :
    ENNReal.le (lintegral μ (fun x => ENNReal.ofReal (neg (logRatioReal (r x))))) ENNReal.one ∧
      ENNReal.add (kl μ ν) (lintegral μ (fun x => ENNReal.ofReal (neg (logRatioReal (r x))))) =
        lintegral μ (fun x => ENNReal.ofReal (logRatioReal (r x))) := by
  have logMeas : MeasurableMap space borel (fun x => logRatioReal (r x)) :=
    logRatioReal_comp_measurable rMeas
  have posMeas : ENNRealMeasurable space (fun x => ENNReal.ofReal (logRatioReal (r x))) :=
    ofReal_measurable.comp logMeas
  have negMeas : ENNRealMeasurable space (fun x => ENNReal.ofReal (neg (logRatioReal (r x)))) :=
    ofReal_measurable.comp (MeasurableMap.comp neg_measurable logMeas)
  have rFinite : ν.AE (fun x => r x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density rMeas isDensity hμ.to_finite.univ_finite
  have negBound : ENNReal.le (lintegral μ (fun x => ENNReal.ofReal (neg (logRatioReal (r x)))))
      ENNReal.one := by
    rw [isDensity.eq_withDensity, lintegral_withDensity ν rMeas negMeas]
    have aeLe : ν.AE (fun x =>
        ENNReal.le (ENNReal.mul (r x) (ENNReal.ofReal (neg (logRatioReal (r x))))) ENNReal.one) := by
      refine rFinite.mono fun x hFin => ?_
      cases hrx : r x with
      | top => exact False.elim (hFin hrx)
      | finite v =>
          by_cases hv : v = NNReal.zero
          · subst hv
            show ENNReal.le (ENNReal.mul ENNReal.zero _) ENNReal.one
            rw [ENNReal.zero_mul]
            exact ENNReal.zero_le _
          · have vPos : lt zero v.toReal := nnreal_pos_of_ne_zero hv
            rcases le_total one v.toReal with geOne | leOne
            · have logNonneg : le zero (logIntegral v.toReal) := by
                rw [← log_one]
                exact log_monotone one v.toReal one_positive geOne
              have negNonpos : le (neg (logIntegral v.toReal)) zero :=
                neg_nonpositive_iff.mp logNonneg
              show ENNReal.le (ENNReal.mul (ENNReal.finite v) (ENNReal.ofReal (neg (logIntegral v.toReal)))) ENNReal.one
              rw [ENNReal.ofReal_eq_zero_iff.mpr negNonpos, ENNReal.mul_zero]
              exact ENNReal.zero_le _
            · have negLogNonneg : le zero (neg (logIntegral v.toReal)) := by
                have h := log_monotone v.toReal one vPos leOne
                rw [log_one] at h
                simpa only [neg_zero] using neg_le_neg_iff.mpr h
              have tangent := log_le_sub_one (inverse_of_positive_positive vPos)
              rw [log_inverse v.toReal vPos] at tangent
              have scaled := mul_le_mul_nonnegative_left tangent vPos.1
              rw [mul_sub, mul_inverse_cancel_of_positive vPos, mul_one] at scaled
              have boundOne : le (mul v.toReal (neg (logIntegral v.toReal))) one := by real_grind
              show ENNReal.le (ENNReal.mul (ENNReal.finite v) (ENNReal.ofReal (neg (logIntegral v.toReal)))) ENNReal.one
              rw [← ofReal_nnreal v, ← ofReal_mul vPos.1 negLogNonneg, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_monotone boundOne
    have mono := lintegral_mono_ae aeLe
    rw [lintegral_const, hν.univ_eq_one, ENNReal.mul_one] at mono
    exact mono
  have pointwiseEq : ν.AEEq
      (fun x => ENNReal.add (klIntegrand (r x))
        (ENNReal.add (ENNReal.mul (r x) (ENNReal.ofReal (neg (logRatioReal (r x))))) (r x)))
      (fun x => ENNReal.add (ENNReal.mul (r x) (ENNReal.ofReal (logRatioReal (r x)))) ENNReal.one) := by
    refine rFinite.mono fun x hFin => ?_
    dsimp only
    cases hrx : r x with
    | top => exact False.elim (hFin hrx)
    | finite v =>
        by_cases hv : v = NNReal.zero
        · subst hv
          show ENNReal.add (klIntegrand ENNReal.zero)
              (ENNReal.add (ENNReal.mul ENNReal.zero _) ENNReal.zero) =
            ENNReal.add (ENNReal.mul ENNReal.zero _) ENNReal.one
          rw [klIntegrand_zero, ENNReal.zero_mul, ENNReal.zero_mul, ENNReal.zero_add,
            ENNReal.add_zero, ENNReal.zero_add]
        · have vPos : lt zero v.toReal := nnreal_pos_of_ne_zero hv
          show ENNReal.add (klIntegrand (ENNReal.finite v))
              (ENNReal.add (ENNReal.mul (ENNReal.finite v) (ENNReal.ofReal (neg (logIntegral v.toReal))))
                (ENNReal.finite v)) =
            ENNReal.add (ENNReal.mul (ENNReal.finite v) (ENNReal.ofReal (logIntegral v.toReal))) ENNReal.one
          rw [klIntegrand_finite_pos hv, ← ofReal_nnreal v, ← ENNReal.ofReal_one]
          rcases le_total one v.toReal with geOne | leOne
          · have logNonneg : le zero (logIntegral v.toReal) := by
              rw [← log_one]
              exact log_monotone one v.toReal one_positive geOne
            have negNonpos : le (neg (logIntegral v.toReal)) zero :=
              neg_nonpositive_iff.mp logNonneg
            rw [ENNReal.ofReal_eq_zero_iff.mpr negNonpos, ENNReal.mul_zero, ENNReal.zero_add,
              ← ofReal_mul vPos.1 logNonneg,
              ← ENNReal.ofReal_add (klIntegrandReal_nonneg vPos) vPos.1,
              ← ENNReal.ofReal_add (mul_nonnegative vPos.1 logNonneg) one_positive.1]
            apply congrArg ENNReal.ofReal
            unfold klIntegrandReal
            real_grind
          · have logNonpos : le (logIntegral v.toReal) zero := by
              rw [← log_one]
              exact log_monotone v.toReal one vPos leOne
            have negNonneg : le zero (neg (logIntegral v.toReal)) := by
              simpa only [neg_zero] using neg_le_neg_iff.mpr logNonpos
            rw [ENNReal.ofReal_eq_zero_iff.mpr logNonpos, ENNReal.mul_zero, ENNReal.zero_add,
              ← ofReal_mul vPos.1 negNonneg,
              ← ENNReal.ofReal_add (mul_nonnegative vPos.1 negNonneg) vPos.1,
              ← ENNReal.ofReal_add (klIntegrandReal_nonneg vPos)
                (add_nonnegative (mul_nonnegative vPos.1 negNonneg) vPos.1)]
            apply congrArg ENNReal.ofReal
            unfold klIntegrandReal
            real_grind
  have integrated := lintegral_congr_ae pointwiseEq
  rw [lintegral_add ν (klIntegrand_comp_measurable rMeas) ((rMeas.mul negMeas).add rMeas),
    lintegral_add ν (rMeas.mul negMeas) rMeas,
    lintegral_add ν (rMeas.mul posMeas) (ENNRealMeasurable.constant space ENNReal.one),
    lintegral_const, hν.univ_eq_one, ENNReal.mul_one,
    ← kl_eq_lintegral_of_isDensity hμ.to_finite hν.to_finite rMeas isDensity,
    ← lintegral_withDensity ν rMeas negMeas,
    ← lintegral_withDensity ν rMeas posMeas,
    ← isDensity.eq_withDensity] at integrated
  have rTotal : lintegral ν r = ENNReal.one := by
    have := isDensity.apply space.univ
    rw [ν.restrict_univ, hμ.univ_eq_one] at this
    exact this.symm
  rw [rTotal, ← ENNReal.add_assoc] at integrated
  exact ⟨negBound, ENNReal.add_right_cancel_of_finite (factor := ENNReal.one) True.intro integrated⟩

/-- Gibbs' inequality and exact real bridge: when `log (dμ/dν)` has a certified
signed integral `v` under `μ`, `KL(μ ‖ ν) = ENNReal.ofReal v` and `0 ≤ v`. -/
@[trust_claim] theorem kl_eq_ofReal_of_hasRealIntegral {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) {v : Carrier}
    (integral : HasRealIntegral μ (fun x => logRatioReal (r x)) v) :
    kl μ ν = ENNReal.ofReal v ∧ le zero v := by
  obtain ⟨_, posMass, negMass, hPos, hNeg, hv⟩ := hasRealIntegral_iff_parts.mp integral
  have eqKL := (kl_add_negLog_eq_posLog hμ hν rMeas isDensity).2
  rw [hPos, hNeg] at eqKL
  have klFinite : ENNReal.Finite (kl μ ν) :=
    ENNReal.finite_of_le (ennreal_le_add_right (kl μ ν) (ENNReal.finite negMass))
      (by rw [eqKL]; exact ennreal_finite_intro posMass)
  rcases ENNReal.exists_finite_of_finite klFinite with ⟨k, hk⟩
  rw [hk] at eqKL
  have sumEq : NNReal.add k negMass = posMass := ENNReal.finite_injective eqKL
  have vEq : v = k.toReal := by
    rw [hv, ← sumEq, NNReal.toReal_add]
    real_grind
  have vNonneg : le zero v := by
    rw [vEq]
    exact k.property
  refine ⟨?_, vNonneg⟩
  rw [hk, vEq, ofReal_nnreal]

/-- Nonnegativity of KL divergence (*Gibbs' inequality*): the average log
likelihood ratio `E_μ[log (dμ/dν)]` between a true distribution `μ` and any
reference distribution `ν` is always at least `0`.

Applies when `μ` and `ν` are probability measures with `Measure.IsDensity μ ν r`
and `log (r)` has a certified signed integral `v` under `μ`. -/
@[trust_claim] theorem kl_nonneg_of_hasRealIntegral {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) {v : Carrier}
    (integral : HasRealIntegral μ (fun x => logRatioReal (r x)) v) :
    le zero v :=
  (kl_eq_ofReal_of_hasRealIntegral hμ hν rMeas isDensity integral).2

/-- Converse integrability bridge: whenever `KL(μ ‖ ν)` is finite, `log (dμ/dν)`
is automatically `μ`-integrable with value `(kl μ ν).toReal`. -/
@[trust_claim] theorem kl_hasRealIntegral_of_finite {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) (klFinite : ENNReal.Finite (kl μ ν)) :
    HasRealIntegral μ (fun x => logRatioReal (r x)) (kl μ ν).toReal := by
  obtain ⟨negLeOne, sumEq⟩ := kl_add_negLog_eq_posLog hμ hν rMeas isDensity
  have negFinite : ENNReal.Finite
      (lintegral μ (fun x => ENNReal.ofReal (neg (logRatioReal (r x))))) :=
    ENNReal.finite_of_le negLeOne True.intro
  rcases ENNReal.exists_finite_of_finite klFinite with ⟨k, hk⟩
  rcases ENNReal.exists_finite_of_finite negFinite with ⟨negM, hNeg⟩
  have posEq : lintegral μ (fun x => ENNReal.ofReal (logRatioReal (r x))) =
      ENNReal.finite (NNReal.add k negM) := by
    rw [← sumEq, hk, hNeg]
    rfl
  apply hasRealIntegral_iff_parts.mpr
  refine ⟨logRatioReal_comp_measurable rMeas, NNReal.add k negM, negM, posEq, hNeg, ?_⟩
  rw [hk, ENNReal.toReal_finite, NNReal.toReal_add]
  real_grind

/-- Common-base signed integral bridge for KL divergence: when `μ = base.withDensity p`
and `ν = base.withDensity q` with `μ ≪ ν`, integrating `log p - log q` under `μ`
recovers `KL(μ ‖ ν)`. -/
@[trust_claim] theorem kl_eq_ofReal_common_base {α : Type u} {space : Space α}
    {μ ν base : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {p q : α → ENNReal} (pMeas : ENNRealMeasurable space p) (qMeas : ENNRealMeasurable space q)
    (hp : Measure.IsDensity μ base p) (hq : Measure.IsDensity ν base q)
    (hAC : Measure.AbsolutelyContinuous μ ν) {v : Carrier}
    (integral : HasRealIntegral μ
      (fun x => sub (logRatioReal (p x)) (logRatioReal (q x))) v) :
    kl μ ν = ENNReal.ofReal v ∧ le zero v := by
  let ratio : α → ENNReal := fun x => ENNReal.densityRatio (p x) (q x)
  have ratioMeas : ENNRealMeasurable space ratio := pMeas.densityRatio qMeas
  have pFiniteBase : base.AE (fun x => p x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density pMeas hp hμ.to_finite.univ_finite
  have qFiniteBase : base.AE (fun x => q x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density qMeas hq hν.to_finite.univ_finite
  have vanishingQ : space.Measurable (fun x => q x = ENNReal.zero) :=
    qMeas.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have νNullQ : ν (fun x => q x = ENNReal.zero) = ENNReal.zero := by
    rw [hq.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff qMeas vanishingQ).mpr
    exact base.null_empty.mono fun _ m => m.2 m.1
  have μNullQ : μ (fun x => q x = ENNReal.zero) = ENNReal.zero := hAC vanishingQ νNullQ
  have vanishingP : space.Measurable (fun x => p x = ENNReal.zero) :=
    pMeas.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have μNullP : μ (fun x => p x = ENNReal.zero) = ENNReal.zero := by
    rw [hp.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff pMeas vanishingP).mpr
    exact base.null_empty.mono fun _ m => m.2 m.1
  have reconAE : base.AEEq (fun x => ENNReal.mul (q x) (ratio x)) p := by
    have μNullQ' := μNullQ
    rw [hp.eq_withDensity] at μNullQ'
    have suppNull := (Measure.withDensity_apply_eq_zero_iff pMeas vanishingQ).mp μNullQ'
    have suppAE : base.AE (fun x => ¬ (q x = ENNReal.zero ∧ p x ≠ ENNReal.zero)) :=
      Measure.NullSet.mono suppNull fun _ h => Classical.byContradiction h
    refine ((pFiniteBase.and qFiniteBase).and suppAE).mono ?_
    intro x ⟨⟨hpFin, hqFin⟩, hSupp⟩
    show ENNReal.mul (q x) (ENNReal.densityRatio (p x) (q x)) = p x
    by_cases hq0 : q x = ENNReal.zero
    · have hp0 : p x = ENNReal.zero := Classical.byContradiction fun hne => hSupp ⟨hq0, hne⟩
      rw [hq0, hp0, ENNReal.zero_mul]
    · rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hpFin) with ⟨pv, hpv⟩
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hqFin) with ⟨qv, hqv⟩
      have qvNe : qv ≠ NNReal.zero := fun eq => hq0 (by rw [hqv, eq]; rfl)
      rw [hpv, hqv]
      have mulEq : ENNReal.mul (ENNReal.finite qv) (ENNReal.finite (NNReal.div pv qv)) =
          ENNReal.finite pv := by
        rw [ENNReal.finite_mul_finite, NNReal.mul_div_cancel pv qvNe]
      have ratioEq : ENNReal.densityRatio (ENNReal.finite pv) (ENNReal.finite qv) =
          ENNReal.finite (NNReal.div pv qv) := by
        rw [← mulEq]
        exact ENNReal.densityRatio_mul_of_finite (reference := ENNReal.finite qv)
          (ennreal_finite_intro qv)
          (fun eq => qvNe (ENNReal.finite_injective eq)) (ENNReal.finite (NNReal.div pv qv))
      rw [ratioEq, mulEq]
  have isD : Measure.IsDensity μ ν ratio := by
    rw [Measure.IsDensity, hp.eq_withDensity, hq.eq_withDensity,
      Measure.withDensity_withDensity base qMeas ratioMeas]
    exact (Measure.withDensity_congr_ae reconAE).symm
  have acBase : Measure.AbsolutelyContinuous μ base := hp.absolutelyContinuous
  have pFiniteMu : μ.AE (fun x => p x ≠ ENNReal.top) := acBase.ae pFiniteBase
  have qFiniteMu : μ.AE (fun x => q x ≠ ENNReal.top) := acBase.ae qFiniteBase
  have pPosMu : μ.AE (fun x => p x ≠ ENNReal.zero) :=
    Measure.NullSet.mono μNullP fun _ h => Classical.byContradiction h
  have qPosMu : μ.AE (fun x => q x ≠ ENNReal.zero) :=
    Measure.NullSet.mono μNullQ fun _ h => Classical.byContradiction h
  have logAE : μ.AEEq
      (fun x => sub (logRatioReal (p x)) (logRatioReal (q x)))
      (fun x => logRatioReal (ratio x)) := by
    refine ((pFiniteMu.and qFiniteMu).and (pPosMu.and qPosMu)).mono fun x ⟨⟨hpF, hqF⟩, ⟨hp0, hq0⟩⟩ => ?_
    rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hpF) with ⟨pv, hpv⟩
    rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hqF) with ⟨qv, hqv⟩
    have pvNe : pv ≠ NNReal.zero := fun eq => hp0 (by rw [hpv, eq]; rfl)
    have qvNe : qv ≠ NNReal.zero := fun eq => hq0 (by rw [hqv, eq]; rfl)
    have mulEq : ENNReal.mul (ENNReal.finite qv) (ENNReal.finite (NNReal.div pv qv)) =
        ENNReal.finite pv := by
      rw [ENNReal.finite_mul_finite, NNReal.mul_div_cancel pv qvNe]
    have ratioEq : ratio x = ENNReal.finite (NNReal.div pv qv) := by
      show ENNReal.densityRatio (p x) (q x) = _
      rw [hpv, hqv, ← mulEq]
      exact ENNReal.densityRatio_mul_of_finite (reference := ENNReal.finite qv)
        (ennreal_finite_intro qv)
        (fun eq => qvNe (ENNReal.finite_injective eq)) (ENNReal.finite (NNReal.div pv qv))
    show sub (logIntegral (p x).toReal) (logIntegral (q x).toReal) = logIntegral (ratio x).toReal
    rw [hpv, hqv, ratioEq, ENNReal.toReal_finite, ENNReal.toReal_finite, ENNReal.toReal_finite,
      NNReal.toReal_div, div_eq_mul_inverse,
      log_mul pv.toReal (inverse qv.toReal) (nnreal_pos_of_ne_zero pvNe)
        (inverse_of_positive_positive (nnreal_pos_of_ne_zero qvNe)),
      log_inverse qv.toReal (nnreal_pos_of_ne_zero qvNe), sub_eq_add_neg]
  have ratioIntegral : HasRealIntegral μ (fun x => logRatioReal (ratio x)) v :=
    integral.congr_ae (logRatioReal_comp_measurable ratioMeas) logAE
  exact kl_eq_ofReal_of_hasRealIntegral hμ hν ratioMeas isD ratioIntegral

/-- Signed extended real numbers `ℝ ∪ {-∞, +∞}` for directional divergence and
log-density expectations. -/
inductive EReal : Type where
  | bot : EReal
  | finite : Carrier → EReal
  | top : EReal

namespace EReal

/-- Embed a real number into `EReal`. -/
@[expose] def ofReal (x : Carrier) : EReal := .finite x

/-- Embed an extended nonnegative real into `EReal`. -/
@[expose] def ofENNReal : ENNReal → EReal
  | .finite x => .finite x.toReal
  | .top => .top

/-- Embed a `Unit ⊕ Carrier` log-density code (`inl ()` for `-∞`, `inr l` for
`l`) into `EReal`. -/
@[expose] def ofLogValue : Unit ⊕ Carrier → EReal
  | .inl () => .bot
  | .inr l => .finite l

/-- Negation on `EReal`, swapping `-∞` and `+∞`. -/
@[expose] def neg : EReal → EReal
  | .bot => .top
  | .finite x => .finite (Dedekind.neg x)
  | .top => .bot

/-- Order relation on `EReal`. -/
@[expose] def le : EReal → EReal → Prop
  | .bot, _ => True
  | _, .top => True
  | .finite x, .finite y => Dedekind.le x y
  | .finite _, .bot => False
  | .top, .bot => False
  | .top, .finite _ => False

theorem le_refl (x : EReal) : le x x := by
  cases x with
  | bot => exact True.intro
  | finite v => exact Dedekind.le_refl v
  | top => exact True.intro

theorem le_trans {x y z : EReal} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> try exact True.intro
  all_goals try exact False.elim hxy
  all_goals try exact False.elim hyz
  exact Dedekind.le_trans hxy hyz

theorem neg_le_neg_iff {x y : EReal} : le (neg y) (neg x) ↔ le x y := by
  cases x <;> cases y <;> simp [neg, le]
  exact Dedekind.neg_le_neg_iff

/-- Extended logarithm of a nonnegative weight: `inl ()` at zero, `inr (log w)`
for positive `w`. -/
@[expose] noncomputable def extLog (w : NNReal) : Unit ⊕ Carrier := by
  classical
  exact if w = NNReal.zero then .inl () else .inr (logIntegral w.toReal)

/-- Positive part `(log w)⁺` of the logarithm of a weight. -/
@[expose] noncomputable def posLogPart (w : NNReal) : ENNReal :=
  ENNReal.ofReal (logIntegral w.toReal)

/-- Extended negative part `(-log w)⁺` of the logarithm of a weight, equal to
`⊤` at `w = 0`. -/
@[expose] noncomputable def negLogPart (w : NNReal) : ENNReal := by
  classical
  exact if w = NNReal.zero then ENNReal.top else ENNReal.ofReal (Dedekind.neg (logIntegral w.toReal))

theorem posLogPart_measurable {α : Type u} {space : Space α} {w : α → NNReal}
    (wMeas : MeasurableMap space nonnegativeBorel w) :
    ENNRealMeasurable space (fun x => posLogPart (w x)) :=
  ofReal_measurable.comp (MeasurableMap.comp log_measurable (MeasurableMap.comp weight_toReal_measurable wMeas))

theorem negLogPart_measurable {α : Type u} {space : Space α} {w : α → NNReal}
    (wMeas : MeasurableMap space nonnegativeBorel w) :
    ENNRealMeasurable space (fun x => negLogPart (w x)) := by
  classical
  have pieces := ENNRealMeasurable.piecewise
    ((finite_weight_measurable wMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero))
    (ENNRealMeasurable.constant space ENNReal.top)
    (ofReal_measurable.comp (MeasurableMap.comp neg_measurable
      (MeasurableMap.comp log_measurable (MeasurableMap.comp weight_toReal_measurable wMeas))))
  refine (congrArg (ENNRealMeasurable space) (funext fun x => ?_)).mpr pieces
  unfold ennrealPiecewise negLogPart
  dsimp only
  by_cases h0 : w x = NNReal.zero
  · have hEq : ENNReal.finite (w x) = ENNReal.zero := by rw [h0]; rfl
    rw [ite_eq_left h0, ite_eq_left hEq]
  · have hNe : ENNReal.finite (w x) ≠ ENNReal.zero := fun eq => h0 (ENNReal.finite_injective eq)
    rw [ite_eq_right h0, ite_eq_right hNe]

/-- Extended upper expectation of `-log w`: `+∞` when `∫ (-log w)⁺ = ⊤`, and
the finite difference `∫ (-log w)⁺ - ∫ (log w)⁺` whenever both parts are finite. -/
@[expose] noncomputable def negLogExpectation {α : Type u} {space : Space α}
    (ρ : Measure space) (w : α → NNReal) : EReal := by
  classical
  let pos := lintegral ρ (fun x => posLogPart (w x))
  let neg := lintegral ρ (fun x => negLogPart (w x))
  exact match neg, pos with
    | .top, _ => .top
    | .finite n, .finite p => .finite (Dedekind.sub n.toReal p.toReal)
    | .finite _, .top => .bot

/-- Extended lower expectation of `log w`, defined as the negation of
`negLogExpectation`. -/
@[expose] noncomputable def logExpectation {α : Type u} {space : Space α}
    (ρ : Measure space) (w : α → NNReal) : EReal :=
  neg (negLogExpectation ρ w)

theorem posLogPart_le_weight (w : NNReal) : ENNReal.le (posLogPart w) (ENNReal.finite w) := by
  unfold posLogPart
  by_cases h0 : w = NNReal.zero
  · subst h0
    rw [NNReal.toReal_zero, log_of_nonpositive zero (Dedekind.le_refl zero), ENNReal.ofReal_zero]
    exact ENNReal.zero_le _
  · have wPos : lt zero w.toReal := nnreal_pos_of_ne_zero h0
    have h := log_le_sub_one wPos
    have leW : Dedekind.le (logIntegral w.toReal) w.toReal := by real_grind
    rw [← ofReal_nnreal w]
    exact ENNReal.ofReal_monotone leW

/-- Extended-real Jensen inequality for `-log`: for any probability `ρ` and
measurable weight `w` with finite positive mean `m`, `-log m ≤ E_ρ[-log w]`
unconditionally (zeros of `w` contribute `+∞`, never clipping `0 ↦ 0`). -/
@[trust_claim] theorem jensen_negLog_extended {α : Type u} {space : Space α}
    {ρ : Measure space} (hρ : Measure.IsProbability ρ)
    {w : α → NNReal} (wMeas : MeasurableMap space nonnegativeBorel w)
    {m : NNReal} (mNeZero : m ≠ NNReal.zero)
    (meanEq : lintegral ρ (fun x => ENNReal.finite (w x)) = ENNReal.finite m) :
    le (ofReal (Dedekind.neg (logIntegral m.toReal))) (negLogExpectation ρ w) := by
  have mPos : lt zero m.toReal := nnreal_pos_of_ne_zero mNeZero
  have posLeMean : ENNReal.le (lintegral ρ (fun x => posLogPart (w x))) (ENNReal.finite m) := by
    rw [← meanEq]
    exact lintegral_mono ρ (fun x => posLogPart_le_weight (w x))
  have posFin : ENNReal.Finite (lintegral ρ (fun x => posLogPart (w x))) :=
    ENNReal.finite_of_le posLeMean (ennreal_finite_intro m)
  rcases ENNReal.exists_finite_of_finite posFin with ⟨posM, hPosM⟩
  unfold negLogExpectation
  dsimp only
  rw [hPosM]
  cases hNegM : lintegral ρ (fun x => negLogPart (w x)) with
  | top => exact True.intro
  | finite negM =>
      show Dedekind.le (Dedekind.neg (logIntegral m.toReal)) (Dedekind.sub negM.toReal posM.toReal)
      have ratioMeas : ENNRealMeasurable space (fun x => ENNReal.ofReal (div (w x).toReal m.toReal)) :=
        ofReal_measurable.comp (measurable_div (MeasurableMap.comp weight_toReal_measurable wMeas)
          (MeasurableMap.constant space borel m.toReal))
      have ratioIntegral : lintegral ρ (fun x => ENNReal.ofReal (div (w x).toReal m.toReal)) = ENNReal.one := by
        have eqMul : (fun x => ENNReal.ofReal (div (w x).toReal m.toReal)) =
            fun x => ENNReal.mul (ENNReal.ofReal (inverse m.toReal)) (ENNReal.finite (w x)) := by
          funext x
          rw [div_eq_mul_inverse, mul_comm,
            ofReal_mul (inverse_of_positive_positive mPos).1 (nnreal_toReal_nonneg (w x)),
            ofReal_nnreal (w x)]
        rw [eqMul, lintegral_smul ρ _ (finite_weight_measurable wMeas), meanEq,
          ← ofReal_nnreal m, ← ofReal_mul (inverse_of_positive_positive mPos).1 mPos.1,
          mul_comm, mul_inverse_cancel_of_positive mPos, ENNReal.ofReal_one]
      rcases le_total zero (logIntegral m.toReal) with logMPos | logMNeg
      · have pointwise : ∀ x, ENNReal.le
            (ENNReal.add (posLogPart (w x)) ENNReal.one)
            (ENNReal.add (negLogPart (w x)) (ENNReal.add (ENNReal.ofReal (div (w x).toReal m.toReal))
              (ENNReal.ofReal (logIntegral m.toReal)))) := by
          intro x
          by_cases hx : w x = NNReal.zero
          · unfold negLogPart
            rw [ite_eq_left hx, ENNReal.top_add]
            exact ENNReal.le_top _
          · have xPos : lt zero (w x).toReal := nnreal_pos_of_ne_zero hx
            have ratioPos : lt zero (div (w x).toReal m.toReal) := div_positive xPos mPos
            have tangent := log_le_sub_one ratioPos
            rw [div_eq_mul_inverse, log_mul (w x).toReal (inverse m.toReal) xPos
                (inverse_of_positive_positive mPos), log_inverse m.toReal mPos] at tangent
            have unfoldNeg : negLogPart (w x) = ENNReal.ofReal (Dedekind.neg (logIntegral (w x).toReal)) := by
              unfold negLogPart
              exact ite_eq_right hx
            rw [unfoldNeg]
            unfold posLogPart
            rcases le_total zero (logIntegral (w x).toReal) with logPos | logNeg
            · have negZero : ENNReal.ofReal (Dedekind.neg (logIntegral (w x).toReal)) = ENNReal.zero :=
                ENNReal.ofReal_eq_zero_iff.mpr (neg_nonpositive_iff.mp logPos)
              rw [negZero, ENNReal.zero_add, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add logPos one_positive.1,
                ← ENNReal.ofReal_add ratioPos.1 logMPos]
              apply ENNReal.ofReal_monotone
              rw [div_eq_mul_inverse]
              real_grind
            · have posZero : ENNReal.ofReal (logIntegral (w x).toReal) = ENNReal.zero :=
                ENNReal.ofReal_eq_zero_iff.mpr logNeg
              have negPos : Dedekind.le zero (Dedekind.neg (logIntegral (w x).toReal)) := by
                simpa only [neg_zero] using Dedekind.neg_le_neg_iff.mpr logNeg
              rw [posZero, ENNReal.zero_add, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add ratioPos.1 logMPos,
                ← ENNReal.ofReal_add negPos (add_nonnegative ratioPos.1 logMPos)]
              apply ENNReal.ofReal_monotone
              rw [div_eq_mul_inverse]
              real_grind
        have integrated := lintegral_mono ρ pointwise
        rw [lintegral_add ρ (posLogPart_measurable wMeas) (ENNRealMeasurable.constant space ENNReal.one),
          lintegral_const, hρ.univ_eq_one, ENNReal.mul_one, hPosM,
          lintegral_add ρ (negLogPart_measurable wMeas) (ratioMeas.add (ENNRealMeasurable.constant space _)),
          lintegral_add ρ ratioMeas (ENNRealMeasurable.constant space _),
          lintegral_const, hρ.univ_eq_one, ENNReal.mul_one, hNegM, ratioIntegral] at integrated
        have lhsEq : ENNReal.add (ENNReal.finite posM) ENNReal.one =
            ENNReal.ofReal (Dedekind.add posM.toReal one) := by
          rw [← ofReal_nnreal posM, ← ENNReal.ofReal_one,
            ENNReal.ofReal_add (nnreal_toReal_nonneg posM) one_positive.1]
        have rhsEq : ENNReal.add (ENNReal.finite negM)
            (ENNReal.add ENNReal.one (ENNReal.ofReal (logIntegral m.toReal))) =
            ENNReal.ofReal (Dedekind.add negM.toReal (Dedekind.add one (logIntegral m.toReal))) := by
          rw [← ofReal_nnreal negM, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add one_positive.1 logMPos,
            ← ENNReal.ofReal_add (nnreal_toReal_nonneg negM) (add_nonnegative one_positive.1 logMPos)]
        rw [lhsEq, rhsEq] at integrated
        have bound := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) (ENNReal.ofReal_finite _)).mpr integrated
        rw [ENNReal.toReal_ofReal (add_nonnegative (nnreal_toReal_nonneg posM) one_positive.1),
          ENNReal.toReal_ofReal (add_nonnegative (nnreal_toReal_nonneg negM) (add_nonnegative one_positive.1 logMPos))] at bound
        real_grind
      · have negLogMPos : Dedekind.le zero (Dedekind.neg (logIntegral m.toReal)) := by
          simpa only [neg_zero] using Dedekind.neg_le_neg_iff.mpr logMNeg
        have shiftPos : Dedekind.le zero (Dedekind.add (Dedekind.neg (logIntegral m.toReal)) one) :=
          add_nonnegative negLogMPos one_positive.1
        have pointwise : ∀ x, ENNReal.le
            (ENNReal.add (posLogPart (w x))
              (ENNReal.ofReal (Dedekind.add (Dedekind.neg (logIntegral m.toReal)) one)))
            (ENNReal.add (negLogPart (w x)) (ENNReal.ofReal (div (w x).toReal m.toReal))) := by
          intro x
          by_cases hx : w x = NNReal.zero
          · unfold negLogPart
            rw [ite_eq_left hx, ENNReal.top_add]
            exact ENNReal.le_top _
          · have xPos : lt zero (w x).toReal := nnreal_pos_of_ne_zero hx
            have ratioPos : lt zero (div (w x).toReal m.toReal) := div_positive xPos mPos
            have tangent := log_le_sub_one ratioPos
            rw [div_eq_mul_inverse, log_mul (w x).toReal (inverse m.toReal) xPos
                (inverse_of_positive_positive mPos), log_inverse m.toReal mPos] at tangent
            have unfoldNeg : negLogPart (w x) = ENNReal.ofReal (Dedekind.neg (logIntegral (w x).toReal)) := by
              unfold negLogPart
              exact ite_eq_right hx
            rw [unfoldNeg]
            unfold posLogPart
            rcases le_total zero (logIntegral (w x).toReal) with logPos | logNeg
            · have negZero : ENNReal.ofReal (Dedekind.neg (logIntegral (w x).toReal)) = ENNReal.zero :=
                ENNReal.ofReal_eq_zero_iff.mpr (neg_nonpositive_iff.mp logPos)
              rw [negZero, ENNReal.zero_add, ← ENNReal.ofReal_add logPos shiftPos]
              apply ENNReal.ofReal_monotone
              rw [div_eq_mul_inverse]
              real_grind
            · have posZero : ENNReal.ofReal (logIntegral (w x).toReal) = ENNReal.zero :=
                ENNReal.ofReal_eq_zero_iff.mpr logNeg
              have negPos : Dedekind.le zero (Dedekind.neg (logIntegral (w x).toReal)) := by
                simpa only [neg_zero] using Dedekind.neg_le_neg_iff.mpr logNeg
              rw [posZero, ENNReal.zero_add, ← ENNReal.ofReal_add negPos ratioPos.1]
              apply ENNReal.ofReal_monotone
              rw [div_eq_mul_inverse]
              real_grind
        have integrated := lintegral_mono ρ pointwise
        rw [lintegral_add ρ (posLogPart_measurable wMeas) (ENNRealMeasurable.constant space _),
          lintegral_const, hρ.univ_eq_one, ENNReal.mul_one, hPosM,
          lintegral_add ρ (negLogPart_measurable wMeas) ratioMeas, hNegM, ratioIntegral] at integrated
        have lhsEq : ENNReal.add (ENNReal.finite posM)
            (ENNReal.ofReal (Dedekind.add (Dedekind.neg (logIntegral m.toReal)) one)) =
            ENNReal.ofReal (Dedekind.add posM.toReal (Dedekind.add (Dedekind.neg (logIntegral m.toReal)) one)) := by
          rw [← ofReal_nnreal posM, ENNReal.ofReal_add (nnreal_toReal_nonneg posM) shiftPos]
        have rhsEq : ENNReal.add (ENNReal.finite negM) ENNReal.one =
            ENNReal.ofReal (Dedekind.add negM.toReal one) := by
          rw [← ofReal_nnreal negM, ← ENNReal.ofReal_one, ENNReal.ofReal_add (nnreal_toReal_nonneg negM) one_positive.1]
        rw [lhsEq, rhsEq] at integrated
        have bound := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) (ENNReal.ofReal_finite _)).mpr integrated
        rw [ENNReal.toReal_ofReal (add_nonnegative (nnreal_toReal_nonneg posM) shiftPos),
          ENNReal.toReal_ofReal (add_nonnegative (nnreal_toReal_nonneg negM) one_positive.1)] at bound
        real_grind

/-- Extended-real concave Jensen inequality for `log`: `E_ρ[log w] ≤ log E_ρ[w]`. -/
@[trust_claim] theorem jensen_log_extended {α : Type u} {space : Space α}
    {ρ : Measure space} (hρ : Measure.IsProbability ρ)
    {w : α → NNReal} (wMeas : MeasurableMap space nonnegativeBorel w)
    {m : NNReal} (mNeZero : m ≠ NNReal.zero)
    (meanEq : lintegral ρ (fun x => ENNReal.finite (w x)) = ENNReal.finite m) :
    le (logExpectation ρ w) (ofReal (logIntegral m.toReal)) := by
  have h := jensen_negLog_extended hρ wMeas mNeZero meanEq
  unfold logExpectation
  have : ofReal (logIntegral m.toReal) = neg (ofReal (Dedekind.neg (logIntegral m.toReal))) := by
    simp only [ofReal, neg, Dedekind.neg_neg]
  rw [this]
  exact neg_le_neg_iff.mpr h

/-- Finite signed-integral Jensen inequality for `log`: when `w > 0` almost
everywhere with mean `m > 0` and `log w` has certified integral `L`,
`L ≤ log m`. -/
@[trust_claim] theorem jensen_log_le {α : Type u} {space : Space α}
    {ρ : Measure space} (hρ : Measure.IsProbability ρ)
    {w : α → NNReal} (wMeas : MeasurableMap space nonnegativeBorel w)
    (posAE : ρ.AE (fun x => w x ≠ NNReal.zero))
    {m : NNReal} (mNeZero : m ≠ NNReal.zero)
    (meanEq : lintegral ρ (fun x => ENNReal.finite (w x)) = ENNReal.finite m)
    {L : Carrier}
    (integral : HasRealIntegral ρ (fun x => logIntegral (w x).toReal) L) :
    Dedekind.le L (logIntegral m.toReal) := by
  obtain ⟨_, posM, negM, hPos, hNeg, hL⟩ := hasRealIntegral_iff_parts.mp integral
  have negAE : ρ.AEEq (fun x => negLogPart (w x))
      (fun x => ENNReal.ofReal (Dedekind.neg (logIntegral (w x).toReal))) :=
    posAE.mono fun x hx => by
      unfold negLogPart
      exact ite_eq_right hx
  have hNegExt : lintegral ρ (fun x => negLogPart (w x)) = ENNReal.finite negM :=
    (lintegral_congr_ae negAE).trans hNeg
  have ext := jensen_negLog_extended hρ wMeas mNeZero meanEq
  unfold negLogExpectation at ext
  dsimp only at ext
  change le (ofReal (Dedekind.neg (logIntegral m.toReal)))
    (match lintegral ρ (fun x => negLogPart (w x)), lintegral ρ (fun x => posLogPart (w x)) with
      | .top, _ => .top
      | .finite n, .finite p => .finite (Dedekind.sub n.toReal p.toReal)
      | .finite _, .top => .bot) at ext
  rw [hNegExt] at ext
  have hPosExt : lintegral ρ (fun x => posLogPart (w x)) = ENNReal.finite posM := hPos
  rw [hPosExt] at ext
  have ineq : Dedekind.le (Dedekind.neg (logIntegral m.toReal)) (Dedekind.sub negM.toReal posM.toReal) := ext
  rw [hL]
  real_grind

/-- Finite signed-integral Jensen inequality for `-log`: when `w > 0` almost
everywhere with mean `m > 0` and `-log w` has certified integral `U`,
`-log m ≤ U`. -/
@[trust_claim] theorem jensen_negLog_ge {α : Type u} {space : Space α}
    {ρ : Measure space} (hρ : Measure.IsProbability ρ)
    {w : α → NNReal} (wMeas : MeasurableMap space nonnegativeBorel w)
    (posAE : ρ.AE (fun x => w x ≠ NNReal.zero))
    {m : NNReal} (mNeZero : m ≠ NNReal.zero)
    (meanEq : lintegral ρ (fun x => ENNReal.finite (w x)) = ENNReal.finite m)
    {U : Carrier}
    (integral : HasRealIntegral ρ (fun x => Dedekind.neg (logIntegral (w x).toReal)) U) :
    Dedekind.le (Dedekind.neg (logIntegral m.toReal)) U := by
  have logInt : HasRealIntegral ρ (fun x => logIntegral (w x).toReal) (Dedekind.neg U) :=
    integral.neg.congr (fun x => Dedekind.neg_neg _)
  have bound := jensen_log_le hρ wMeas posAE mNeZero meanEq logInt
  have reversed := Dedekind.neg_le_neg_iff.mpr bound
  rwa [Dedekind.neg_neg] at reversed

/-- Jensen upper bound on `-log q(x)` from an `UnbiasedEstimate` kernel. -/
@[trust_claim] theorem unbiasedEstimate_negLog_ge {α : Type u} {space : Space α}
    {q : α → NNReal} {est : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun x => ENNReal.finite (q x)) est)
    (x : α) (qxNeZero : q x ≠ NNReal.zero)
    (posAE : (est x).AE (fun w => w ≠ NNReal.zero)) {U : Carrier}
    (integral : HasRealIntegral (est x) (fun w => Dedekind.neg (logIntegral w.toReal)) U) :
    Dedekind.le (Dedekind.neg (logIntegral (q x).toReal)) U :=
  jensen_negLog_ge (unbiased.probability x) (MeasurableMap.identity nonnegativeBorel)
    posAE qxNeZero (unbiased.mean_eq x) integral

/-- Jensen lower bound on `log q(x)` from an `UnbiasedEstimate` kernel. -/
@[trust_claim] theorem unbiasedEstimate_log_le {α : Type u} {space : Space α}
    {q : α → NNReal} {est : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun x => ENNReal.finite (q x)) est)
    (x : α) (qxNeZero : q x ≠ NNReal.zero)
    (posAE : (est x).AE (fun w => w ≠ NNReal.zero)) {L : Carrier}
    (integral : HasRealIntegral (est x) (fun w => logIntegral w.toReal) L) :
    Dedekind.le L (logIntegral (q x).toReal) :=
  jensen_log_le (unbiased.probability x) (MeasurableMap.identity nonnegativeBorel)
    posAE qxNeZero (unbiased.mean_eq x) integral

/-- Strict reciprocal Jensen bound: for `StrictReciprocal reference qLaw weighted`,
`E_{z ~ qLaw}[log q(z)] ≤ E_{(z, r) ~ weighted}[-log r]`, proved directly from
`E[r · q(z)] = 1` without disintegrating `weighted`. -/
@[trust_claim] theorem strictReciprocal_negLog_ge {α : Type u} {space : Space α}
    {reference qLaw : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference qLaw weighted)
    {q : α → NNReal} (qMeas : MeasurableMap space nonnegativeBorel q)
    (qDensity : Measure.IsDensity qLaw reference (fun z => ENNReal.finite (q z)))
    (refSigma : Measure.SigmaFinite reference)
    (rPosAE : weighted.AE (fun draw => draw.2 ≠ NNReal.zero))
    {entQ negLogR : Carrier}
    (entIntegral : HasRealIntegral qLaw (fun z => logIntegral (q z).toReal) entQ)
    (rIntegral : HasRealIntegral weighted (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR) :
    Dedekind.le entQ negLogR := by
  obtain ⟨q', q'Meas, q'Density, _, pw⟩ := strict.reciprocal
  have aeEq : reference.AEEq q' (fun z => ENNReal.finite (q z)) :=
    q'Density.ae_eq qDensity refSigma q'Meas (finite_weight_measurable qMeas)
  have prodMean : lintegral weighted (fun draw => ENNReal.finite (NNReal.mul draw.2 (q draw.1))) =
      ENNReal.finite NNReal.one := by
    have eqIntegrand : (fun draw : α × NNReal => ENNReal.finite (NNReal.mul draw.2 (q draw.1))) =
        fun draw => ENNReal.mul (drawWeight draw) (ENNReal.finite (q draw.1)) :=
      funext fun draw => ENNReal.finite_mul_finite draw.2 (q draw.1)
    rw [eqIntegrand, (properlyWeighted_iff_lintegral.mp pw).2 _ (finite_weight_measurable qMeas)]
    have qSupport : reference.AEEq
        (ennrealIndicator (fun z => q' z ≠ ENNReal.zero) (fun z => ENNReal.finite (q z)))
        (fun z => ENNReal.finite (q z)) := by
      refine aeEq.mono fun z hz => ?_
      by_cases h0 : q' z = ENNReal.zero
      · rw [ennrealIndicator_of_not_mem (fun h => h h0), ← hz, h0]
      · exact ennrealIndicator_of_mem h0
    have suppMeas : space.Measurable (fun z => q' z ≠ ENNReal.zero) :=
      space.complement (q'Meas.eq_set (ENNRealMeasurable.constant space ENNReal.zero))
    rw [← lintegral_indicator reference _ suppMeas, lintegral_congr_ae qSupport]
    have mass := qDensity.apply space.univ
    rw [reference.restrict_univ, strict.probability.univ_eq_one] at mass
    exact mass.symm
  have vanishingQ : space.Measurable (fun z => q z = NNReal.zero) := by
    have h := (finite_weight_measurable qMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero)
    have eqSet : (fun z => q z = NNReal.zero) = fun z => ENNReal.finite (q z) = ENNReal.zero :=
      Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
    rw [eqSet]
    exact h
  have qNull : qLaw (fun z => q z = NNReal.zero) = ENNReal.zero := by
    rw [qDensity.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable qMeas) vanishingQ).mpr
    exact reference.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
  have qPosWeighted : weighted.AE (fun draw => q draw.1 ≠ NNReal.zero) := by
    have qNull' := qNull
    rw [← strict.marginal, Measure.map_apply weighted Prod.fst (Space.first_measurable space nonnegativeBorel)
      vanishingQ] at qNull'
    exact Measure.NullSet.mono qNull' fun _ h => Classical.byContradiction h
  have prodPosAE : weighted.AE (fun draw => NNReal.mul draw.2 (q draw.1) ≠ NNReal.zero) := by
    refine (rPosAE.and qPosWeighted).mono fun draw ⟨hr, hq⟩ eq0 => ?_
    have pos := mul_positive (nnreal_pos_of_ne_zero hr) (nnreal_pos_of_ne_zero hq)
    have h0 := congrArg NNReal.toReal eq0
    rw [NNReal.toReal_mul, NNReal.toReal_zero] at h0
    exact pos.2 (dedekind_le_of_eq h0)
  rw [← strict.marginal] at entIntegral
  obtain ⟨entParts, entVal⟩ := entIntegral
  have pulledEnt : HasRealIntegral weighted (fun draw => logIntegral (q draw.1).toReal) entQ :=
    ⟨entParts.comap (Space.first_measurable space nonnegativeBorel), entVal⟩
  have negRInt : HasRealIntegral weighted (fun draw => logIntegral draw.2.toReal) (Dedekind.neg negLogR) :=
    rIntegral.neg.congr (fun draw => Dedekind.neg_neg _)
  have sumInt : HasRealIntegral weighted
      (fun draw => Dedekind.add (logIntegral draw.2.toReal) (logIntegral (q draw.1).toReal))
      (Dedekind.add (Dedekind.neg negLogR) entQ) :=
    negRInt.add pulledEnt
  have prodMeas : MeasurableMap (Space.product space nonnegativeBorel) nonnegativeBorel
      (fun draw => NNReal.mul draw.2 (q draw.1)) :=
    weight_mul_measurable (Space.second_measurable space nonnegativeBorel)
      (MeasurableMap.comp qMeas (Space.first_measurable space nonnegativeBorel))
  have logProdAE : weighted.AEEq
      (fun draw => Dedekind.add (logIntegral draw.2.toReal) (logIntegral (q draw.1).toReal))
      (fun draw => logIntegral (NNReal.mul draw.2 (q draw.1)).toReal) := by
    refine (rPosAE.and qPosWeighted).mono fun draw ⟨hr, hq⟩ => ?_
    show Dedekind.add (logIntegral draw.2.toReal) (logIntegral (q draw.1).toReal) =
      logIntegral (NNReal.mul draw.2 (q draw.1)).toReal
    rw [NNReal.toReal_mul]
    exact (log_mul draw.2.toReal (q draw.1).toReal (nnreal_pos_of_ne_zero hr)
      (nnreal_pos_of_ne_zero hq)).symm
  have prodLogInt : HasRealIntegral weighted
      (fun draw => logIntegral (NNReal.mul draw.2 (q draw.1)).toReal)
      (Dedekind.add (Dedekind.neg negLogR) entQ) :=
    sumInt.congr_ae (MeasurableMap.comp log_measurable
      (MeasurableMap.comp weight_toReal_measurable prodMeas)) logProdAE
  have oneNeZero : NNReal.one ≠ NNReal.zero := by
    intro eq0
    exact one_positive.2 (dedekind_le_of_eq (congrArg NNReal.toReal eq0))
  have jensen := jensen_log_le pw.probability prodMeas prodPosAE oneNeZero prodMean prodLogInt
  rw [NNReal.toReal_one, log_one] at jensen
  real_grind

/-- ELBO lower bound on `log Z` from any `ProperlyWeighted` sampler for a
positive finite-mass target. -/
@[trust_claim] theorem elbo_le_logMass_of_properlyWeighted {α : Type u} {space : Space α}
    {target : Measure space} {weighted : Measure (Space.product space nonnegativeBorel)}
    (pw : ProperlyWeighted target weighted)
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z)
    (wPosAE : weighted.AE (fun draw => draw.2 ≠ NNReal.zero))
    {elbo : Carrier}
    (elboIntegral : HasRealIntegral weighted (fun draw => logIntegral draw.2.toReal) elbo) :
    Dedekind.le elbo (logIntegral Z.toReal) := by
  have meanEq : lintegral weighted (fun draw => ENNReal.finite draw.2) = ENNReal.finite Z :=
    (properlyWeighted_mass pw).trans massEq
  exact jensen_log_le pw.probability (Space.second_measurable space nonnegativeBorel)
    wPosAE ZNeZero meanEq elboIntegral

end EReal

end

end Probability.Measure.Divergence
