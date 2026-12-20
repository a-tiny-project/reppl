module

public import Probability.Analysis.Gaussian.Derivative
public import Probability.Inference.Stein
import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Necessity.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis
open Probability.Analysis.Gaussian
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous
open Probability.Inference.Stein

public section

/-- Compactly supported `C¹` polynomial bump `b(t) = (1 - t²)²` on `(-1, 1)` and `0` outside. -/
@[expose] noncomputable def bumpRaw (t : Carrier) : Carrier := by
  classical
  exact if lt (neg one) t ∧ lt t one then
    mul (sub one (mul t t)) (sub one (mul t t))
  else
    zero

/-- Exact derivative `b'(t) = -4 t (1 - t²)` on `(-1, 1)` and `0` outside. -/
@[expose] noncomputable def bumpDeriv (t : Carrier) : Carrier := by
  classical
  exact if lt (neg one) t ∧ lt t one then
    mul (neg (mul (selection.ofRat 4) t)) (sub one (mul t t))
  else
    zero

/-- Normalized `C¹` bump density `g(t) = (15 / 16) b(t)` with total integral `1`. -/
@[expose] noncomputable def bumpDensity (t : Carrier) : Carrier :=
  mul (selection.ofRat (15 / 16)) (bumpRaw t)

/-- Derivative of `bumpDensity`. -/
@[expose] noncomputable def bumpDensityDeriv (t : Carrier) : Carrier :=
  mul (selection.ofRat (15 / 16)) (bumpDeriv t)

@[trust_claim] theorem ofRat_pos {q : Rat} (hq : 0 < q) : lt zero (selection.ofRat q) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 q).mpr hq

private theorem nnreal_nonneg (w : NNReal) : le zero w.toReal := w.property

private theorem ennreal_ofReal_nnreal (w : NNReal) :
    ENNReal.ofReal w.toReal = ENNReal.finite w := by
  cases w with
  | mk v p => exact ENNReal.ofReal_of_nonnegative p

private theorem hasRealIntegral_volume_translate {f : Carrier → Carrier} {v : Carrier}
    (shift : Carrier) (hf : HasRealIntegral volume f v) :
    HasRealIntegral volume (fun t => f (add shift t)) v := by
  have hMap := map_volume_translate shift
  rw [← hMap] at hf
  exact hasRealIntegral_of_map volume (fun t => add shift t) (translate_measurable shift) hf

private theorem measurable_piecewise_zero {S : Set Carrier} (hS : borel.Measurable S)
    {f g : Carrier → Carrier} (hf : MeasurableMap borel borel f)
    (hIn : ∀ t, S t → g t = f t) (hOut : ∀ t, ¬ S t → g t = zero) :
    MeasurableMap borel borel g := by
  classical
  intro B hB
  by_cases h0 : B zero
  · have eqPre : Set.preimage g B = Set.union (Set.inter S (Set.preimage f B)) (Set.complement S) := by
      apply Set.ext; intro t
      by_cases ht : S t
      · simp [Set.preimage, Set.union, Set.inter, Set.complement, ht, hIn t ht]
      · simp [Set.preimage, Set.union, Set.inter, Set.complement, ht, hOut t ht, h0]
    rw [eqPre]
    exact borel.union (borel.inter hS (hf hB)) (borel.complement hS)
  · have eqPre : Set.preimage g B = Set.inter S (Set.preimage f B) := by
      apply Set.ext; intro t
      by_cases ht : S t
      · simp [Set.preimage, Set.inter, ht, hIn t ht]
      · simp [Set.preimage, Set.inter, ht, hOut t ht, h0]
    rw [eqPre]
    exact borel.inter hS (hf hB)

@[trust_claim] theorem bumpRaw_nonneg (t : Carrier) : le zero (bumpRaw t) := by
  classical
  unfold bumpRaw
  by_cases h : lt (neg one) t ∧ lt t one
  · rw [ite_eq_left h]
    exact mul_self_nonnegative _
  · rw [ite_eq_right h]
    exact le_refl zero

private theorem bumpRaw_pos_of_mem {t : Carrier} (h : lt (neg one) t ∧ lt t one) :
    lt zero (bumpRaw t) := by
  classical
  unfold bumpRaw
  rw [ite_eq_left h]
  have h1 : lt (mul t t) one := by
    have absLt : lt (abs t) one := abs_lt.mpr h
    have sqAbs : mul (abs t) (abs t) = mul t t := by
      rcases le_total zero t with ht | ht
      · rw [abs_of_nonnegative ht]
      · rw [abs_of_nonpositive ht, neg_mul_neg]
    rw [← sqAbs]
    by_cases h0 : abs t = zero
    · rw [h0, mul_zero]; exact one_positive
    · have aPos : lt zero (abs t) := ⟨abs_nonnegative t, fun rev => h0 (le_antisymm rev (abs_nonnegative t))⟩
      have s1 := mul_lt_mul_positive_right absLt aPos
      have s2 : lt (mul one (abs t)) one := by rw [one_mul]; exact absLt
      exact lt_trans s1 s2
  have posSub : lt zero (sub one (mul t t)) := sub_positive_iff.mpr h1
  exact mul_positive posSub posSub

@[trust_claim] theorem bumpRaw_zero_of_not_mem {t : Carrier} (h : ¬(lt (neg one) t ∧ lt t one)) :
    bumpRaw t = zero := by
  classical
  unfold bumpRaw
  rw [ite_eq_right h]

private theorem bumpDeriv_zero_of_not_mem {t : Carrier} (h : ¬(lt (neg one) t ∧ lt t one)) :
    bumpDeriv t = zero := by
  classical
  unfold bumpDeriv
  rw [ite_eq_right h]

@[trust_claim] theorem bumpRaw_measurable : MeasurableMap borel borel bumpRaw := by
  have setMeas : borel.Measurable (fun t => lt (neg one) t ∧ lt t one) :=
    borel.inter (measurable_ioi (neg one)) (measurable_iio one)
  have polyMeas : MeasurableMap borel borel (fun t => mul (sub one (mul t t)) (sub one (mul t t))) :=
    measurable_mul
      (measurable_sub (MeasurableMap.constant borel borel one)
        (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))
      (measurable_sub (MeasurableMap.constant borel borel one)
        (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))
  exact fun {set} hset => measurable_piecewise_zero setMeas polyMeas
    (fun t ht => by classical unfold bumpRaw; rw [ite_eq_left ht])
    (fun t ht => bumpRaw_zero_of_not_mem ht) hset

@[trust_claim] theorem bumpDeriv_measurable : MeasurableMap borel borel bumpDeriv := by
  have setMeas : borel.Measurable (fun t => lt (neg one) t ∧ lt t one) :=
    borel.inter (measurable_ioi (neg one)) (measurable_iio one)
  have polyMeas : MeasurableMap borel borel
      (fun t => mul (neg (mul (selection.ofRat 4) t)) (sub one (mul t t))) :=
    measurable_mul
      (MeasurableMap.comp neg_measurable
        (measurable_mul (MeasurableMap.constant borel borel (selection.ofRat 4)) (MeasurableMap.identity borel)))
      (measurable_sub (MeasurableMap.constant borel borel one)
        (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))
  exact fun {set} hset => measurable_piecewise_zero setMeas polyMeas
    (fun t ht => by classical unfold bumpDeriv; rw [ite_eq_left ht])
    (fun t ht => bumpDeriv_zero_of_not_mem ht) hset

private theorem hasDerivative_bumpRaw (t : Carrier) :
    HasDerivative bumpRaw t (bumpDeriv t) := by
  classical
  have h4 : selection.ofRat 4 = add (add one one) (add one one) := by
    rw [← ofRat_one, ← ofRat_add, ← ofRat_add]
    exact congrArg selection.ofRat (by decide +kernel)
  have polyDiff : ∀ x, HasDerivative (fun u => mul (sub one (mul u u)) (sub one (mul u u))) x
      (mul (neg (mul (selection.ofRat 4) x)) (sub one (mul x x))) := fun x => by
    have dSq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
    have dInner := hasDerivative_sub (hasDerivative_const one x) dSq
    have dProd := hasDerivative_mul dInner dInner
    have alg : add (mul (sub zero (add (mul one x) (mul x one))) (sub one (mul x x)))
        (mul (sub one (mul x x)) (sub zero (add (mul one x) (mul x one)))) =
        mul (neg (mul (selection.ofRat 4) x)) (sub one (mul x x)) := by
      rw [h4]; real_grind
    rwa [alg] at dProd
  by_cases hIn : lt (neg one) t ∧ lt t one
  · have r1 : lt zero (add t one) := by have := hIn.1; real_grind
    have r2 : lt zero (sub one t) := sub_positive_iff.mpr hIn.2
    obtain ⟨δ, δPos, hδ1, hδ2⟩ := small_positive r1 r2
    intro ε hε
    have base := polyDiff t ε hε
    obtain ⟨δ', δ'Pos, hBase⟩ := base
    obtain ⟨r, rPos, hr1, hr2⟩ := small_positive δPos δ'Pos
    refine ⟨r, rPos, fun d dNe hd => ?_⟩
    have dIn : lt (neg one) (add t d) ∧ lt (add t d) one := by
      have hd' := abs_lt.mp (lt_of_lt_of_le hd hr1)
      constructor <;> real_grind
    have step := hBase d dNe (lt_of_lt_of_le hd hr2)
    unfold secant at step ⊢
    dsimp only at step ⊢
    unfold bumpRaw bumpDeriv
    rw [ite_eq_left hIn, ite_eq_left hIn, ite_eq_left dIn]
    exact step
  · by_cases hOut : lt t (neg one) ∨ lt one t
    · have rPos : ∃ r, lt zero r ∧ ∀ d, lt (abs d) r → ¬(lt (neg one) (add t d) ∧ lt (add t d) one) := by
        rcases hOut with hL | hR
        · refine ⟨sub (neg one) t, sub_positive_iff.mpr hL, fun d hd hmem => ?_⟩
          have hd' := abs_lt.mp hd
          have hlo := hmem.1
          real_grind
        · refine ⟨sub t one, sub_positive_iff.mpr hR, fun d hd hmem => ?_⟩
          have hd' := abs_lt.mp hd
          have hhi := hmem.2
          real_grind
      obtain ⟨r, rPos, hStay⟩ := rPos
      intro ε hε
      refine ⟨r, rPos, fun d _ hd => ?_⟩
      unfold secant
      rw [bumpRaw_zero_of_not_mem hIn, bumpRaw_zero_of_not_mem (hStay d hd),
        bumpDeriv_zero_of_not_mem hIn, sub_self, zero_div, sub_self, abs_zero]
      exact hε
    · have hBd : t = one ∨ t = neg one := by
        have h1 : le (neg one) t := not_lt_iff_le.mp fun hl => hOut (Or.inl hl)
        have h2 : le t one := not_lt_iff_le.mp fun hr => hOut (Or.inr hr)
        by_cases hEq1 : t = one
        · exact Or.inl hEq1
        · have lt1 : lt t one := ⟨h2, fun rev => hEq1 (le_antisymm h2 rev)⟩
          have notGt : ¬ lt (neg one) t := fun hgt => hIn ⟨hgt, lt1⟩
          exact Or.inr (le_antisymm (not_lt_iff_le.mp notGt) h1)
      intro ε hε
      have ninePos : lt zero (selection.ofRat 9) := ofRat_pos (by decide +kernel)
      obtain ⟨r, rPos, hr1, hr2⟩ := small_positive one_positive (div_positive hε ninePos)
      refine ⟨r, rPos, fun d dNe hd => ?_⟩
      unfold secant
      rw [bumpRaw_zero_of_not_mem hIn, bumpDeriv_zero_of_not_mem hIn, sub_zero, sub_zero]
      by_cases dIn : lt (neg one) (add t d) ∧ lt (add t d) one
      · unfold bumpRaw
        rw [ite_eq_left dIn]
        have hd1 : lt (abs d) one := lt_of_lt_of_le hd hr1
        have hFac : ∃ c : Carrier, sub one (mul (add t d) (add t d)) = mul d c ∧ le (abs c) (selection.ofRat 3) := by
          have h3 : selection.ofRat 3 = add (add one one) one := by
            rw [← ofRat_one, ← ofRat_add, ← ofRat_add]
            exact congrArg selection.ofRat (by decide +kernel)
          rcases hBd with rfl | rfl
          · refine ⟨neg (add (add one one) d), by real_grind, ?_⟩
            have hdB := abs_lt.mp hd1
            rw [abs_neg]
            apply abs_le.mpr
            rw [h3]; constructor <;> real_grind
          · refine ⟨sub (add one one) d, by real_grind, ?_⟩
            have hdB := abs_lt.mp hd1
            apply abs_le.mpr
            rw [h3]; constructor <;> real_grind
        obtain ⟨c, hcEq, hcLe⟩ := hFac
        have divEq : div (mul (sub one (mul (add t d) (add t d))) (sub one (mul (add t d) (add t d)))) d =
            mul d (mul c c) := by
          rw [hcEq]
          have h1 : mul (mul d c) (mul d c) = mul (mul d (mul c c)) d := by real_grind
          rw [h1, div_eq_mul_inverse, mul_assoc, mul_inverse_cancel dNe, mul_one]
        rw [divEq, abs_mul, abs_mul]
        have h9 : selection.ofRat 9 = mul (selection.ofRat 3) (selection.ofRat 3) := by
          rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
        have c2Le : le (mul (abs c) (abs c)) (selection.ofRat 9) := by
          rw [h9]
          exact le_trans (mul_le_mul_nonnegative_right hcLe (abs_nonnegative c))
            (mul_le_mul_nonnegative_left hcLe (le_of_lt (ofRat_pos (by decide +kernel))))
        have step1 : le (mul (abs d) (mul (abs c) (abs c))) (mul (abs d) (selection.ofRat 9)) :=
          mul_le_mul_nonnegative_left c2Le (abs_nonnegative d)
        have step2 : lt (mul (abs d) (selection.ofRat 9)) ε := by
          have hlt := mul_lt_mul_positive_right (lt_of_lt_of_le hd hr2) ninePos
          rwa [div_mul_cancel _ (nonzero_of_positive ninePos)] at hlt
        exact lt_of_le_of_lt step1 step2
      · rw [bumpRaw_zero_of_not_mem dIn, zero_div, abs_zero]
        exact hε

private theorem bumpDeriv_continuous (t : Carrier) :
    Approaches (fun d => bumpDeriv (add t d)) (bumpDeriv t) := by
  classical
  have h4Pos : lt zero (selection.ofRat 4) := ofRat_pos (by decide +kernel)
  have polyCont : ∀ x, Approaches (fun d => mul (neg (mul (selection.ofRat 4) (add x d)))
      (sub one (mul (add x d) (add x d))))
      (mul (neg (mul (selection.ofRat 4) x)) (sub one (mul x x))) := fun x =>
    approaches_mul
      (approaches_neg (approaches_mul (approaches_const _) (hasDerivative_continuous (hasDerivative_identity x))))
      (approaches_sub (approaches_const one)
        (approaches_mul (hasDerivative_continuous (hasDerivative_identity x))
          (hasDerivative_continuous (hasDerivative_identity x))))
  by_cases hIn : lt (neg one) t ∧ lt t one
  · have r1 : lt zero (add t one) := by have := hIn.1; real_grind
    have r2 : lt zero (sub one t) := sub_positive_iff.mpr hIn.2
    obtain ⟨δ, δPos, hδ1, hδ2⟩ := small_positive r1 r2
    intro ε hε
    obtain ⟨δ', δ'Pos, hBase⟩ := polyCont t ε hε
    obtain ⟨r, rPos, hr1, hr2⟩ := small_positive δPos δ'Pos
    refine ⟨r, rPos, fun d dNe hd => ?_⟩
    have dIn : lt (neg one) (add t d) ∧ lt (add t d) one := by
      have hd' := abs_lt.mp (lt_of_lt_of_le hd hr1)
      constructor <;> real_grind
    dsimp only
    unfold bumpDeriv
    rw [ite_eq_left hIn, ite_eq_left dIn]
    exact hBase d dNe (lt_of_lt_of_le hd hr2)
  · by_cases hOut : lt t (neg one) ∨ lt one t
    · have rPos : ∃ r, lt zero r ∧ ∀ d, lt (abs d) r → ¬(lt (neg one) (add t d) ∧ lt (add t d) one) := by
        rcases hOut with hL | hR
        · refine ⟨sub (neg one) t, sub_positive_iff.mpr hL, fun d hd hmem => ?_⟩
          have hd' := abs_lt.mp hd; have := hmem.1; real_grind
        · refine ⟨sub t one, sub_positive_iff.mpr hR, fun d hd hmem => ?_⟩
          have hd' := abs_lt.mp hd; have := hmem.2; real_grind
      obtain ⟨r, rPos, hStay⟩ := rPos
      intro ε hε
      refine ⟨r, rPos, fun d _ hd => ?_⟩
      dsimp only
      rw [bumpDeriv_zero_of_not_mem hIn, bumpDeriv_zero_of_not_mem (hStay d hd), sub_self, abs_zero]
      exact hε
    · have hBd : t = one ∨ t = neg one := by
        have h1 : le (neg one) t := not_lt_iff_le.mp fun hl => hOut (Or.inl hl)
        have h2 : le t one := not_lt_iff_le.mp fun hr => hOut (Or.inr hr)
        by_cases hEq1 : t = one
        · exact Or.inl hEq1
        · have lt1 : lt t one := ⟨h2, fun rev => hEq1 (le_antisymm h2 rev)⟩
          have notGt : ¬ lt (neg one) t := fun hgt => hIn ⟨hgt, lt1⟩
          exact Or.inr (le_antisymm (not_lt_iff_le.mp notGt) h1)
      intro ε hε
      have c24Pos : lt zero (selection.ofRat 24) := ofRat_pos (by decide +kernel)
      obtain ⟨r, rPos, hr1, hr2⟩ := small_positive one_positive (div_positive hε c24Pos)
      refine ⟨r, rPos, fun d _ hd => ?_⟩
      dsimp only
      rw [bumpDeriv_zero_of_not_mem hIn, sub_zero]
      by_cases dIn : lt (neg one) (add t d) ∧ lt (add t d) one
      · unfold bumpDeriv
        rw [ite_eq_left dIn]
        have hd1 : lt (abs d) one := lt_of_lt_of_le hd hr1
        have hFac : ∃ c : Carrier, sub one (mul (add t d) (add t d)) = mul d c ∧ le (abs c) (selection.ofRat 3) := by
          have h3 : selection.ofRat 3 = add (add one one) one := by
            rw [← ofRat_one, ← ofRat_add, ← ofRat_add]
            exact congrArg selection.ofRat (by decide +kernel)
          rcases hBd with rfl | rfl
          · refine ⟨neg (add (add one one) d), by real_grind, ?_⟩
            have hdB := abs_lt.mp hd1
            rw [abs_neg]; apply abs_le.mpr; rw [h3]; constructor <;> real_grind
          · refine ⟨sub (add one one) d, by real_grind, ?_⟩
            have hdB := abs_lt.mp hd1
            apply abs_le.mpr; rw [h3]; constructor <;> real_grind
        obtain ⟨c, hcEq, hcLe⟩ := hFac
        have tdLe2 : le (abs (add t d)) (selection.ofRat 2) := by
          have h2 : selection.ofRat 2 = add one one := by
            rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
          have hdB := abs_lt.mp hd1
          rcases hBd with rfl | rfl <;> (apply abs_le.mpr; rw [h2]; constructor <;> real_grind)
        have h24 : selection.ofRat 24 = mul (mul (selection.ofRat 4) (selection.ofRat 2)) (selection.ofRat 3) := by
          rw [← ofRat_mul, ← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
        rw [hcEq, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonnegative (le_of_lt h4Pos)]
        have b1 : le (mul (mul (selection.ofRat 4) (abs (add t d))) (mul (abs d) (abs c)))
            (mul (abs d) (selection.ofRat 24)) := by
          have p1 : le (mul (selection.ofRat 4) (abs (add t d))) (mul (selection.ofRat 4) (selection.ofRat 2)) :=
            mul_le_mul_nonnegative_left tdLe2 (le_of_lt h4Pos)
          have p2 : le (mul (mul (selection.ofRat 4) (abs (add t d))) (abs c))
              (mul (mul (selection.ofRat 4) (selection.ofRat 2)) (selection.ofRat 3)) :=
            le_trans (mul_le_mul_nonnegative_right p1 (abs_nonnegative c))
              (mul_le_mul_nonnegative_left hcLe (mul_nonnegative (le_of_lt h4Pos) (le_of_lt ofRat_two_positive)))
          rw [← h24] at p2
          have eqL : mul (mul (selection.ofRat 4) (abs (add t d))) (mul (abs d) (abs c)) =
              mul (abs d) (mul (mul (selection.ofRat 4) (abs (add t d))) (abs c)) := by real_grind
          rw [eqL]
          exact mul_le_mul_nonnegative_left p2 (abs_nonnegative d)
        have b2 : lt (mul (abs d) (selection.ofRat 24)) ε := by
          have hlt := mul_lt_mul_positive_right (lt_of_lt_of_le hd hr2) c24Pos
          rwa [div_mul_cancel _ (nonzero_of_positive c24Pos)] at hlt
        exact lt_of_le_of_lt b1 b2
      · rw [bumpDeriv_zero_of_not_mem dIn, abs_zero]
        exact hε

/-- Total Lebesgue integral of the normalized `C¹` bump density equals `1`. -/
@[trust_claim] theorem bumpDensity_integral_one :
    HasRealIntegral volume bumpDensity one := by
  let poly : Carrier → Carrier := fun t =>
    add (sub t (mul (selection.ofRat (2 / 3)) (mul (mul t t) t)))
        (mul (selection.ofRat (1 / 5)) (mul (mul (mul t t) (mul t t)) t))
  let sq : Carrier → Carrier := fun t => mul (sub one (mul t t)) (sub one (mul t t))
  have polyDiff : ∀ t, HasDerivative poly t (sq t) := fun t => by
    have d1 := hasDerivative_identity t
    have d2 := hasDerivative_mul d1 d1
    have d3 := hasDerivative_mul d2 d1
    have d4 := hasDerivative_mul d2 d2
    have d5 := hasDerivative_mul d4 d1
    have dPoly := hasDerivative_add
      (hasDerivative_sub d1 (hasDerivative_smul (selection.ofRat (2 / 3)) d3))
      (hasDerivative_smul (selection.ofRat (1 / 5)) d5)
    have c2 : mul (selection.ofRat (2 / 3)) (selection.ofRat 3) = selection.ofRat 2 := by
      rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
    have c1 : mul (selection.ofRat (1 / 5)) (selection.ofRat 5) = one := by
      rw [← ofRat_mul, ← ofRat_one]; exact congrArg selection.ofRat (by decide +kernel)
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h3 : selection.ofRat 3 = add (add one one) one := by
      rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h5 : selection.ofRat 5 = add (add (add one one) (add one one)) one := by
      rw [← ofRat_one, ← ofRat_add, ← ofRat_add, ← ofRat_add]
      exact congrArg selection.ofRat (by decide +kernel)
    have alg : add (sub one (mul (selection.ofRat (2 / 3)) (add (mul (add (mul one t) (mul t one)) t) (mul (mul t t) one))))
        (mul (selection.ofRat (1 / 5)) (add (mul (add (mul (add (mul one t) (mul t one)) (mul t t))
          (mul (mul t t) (add (mul one t) (mul t one)))) t) (mul (mul (mul t t) (mul t t)) one))) =
        sq t := by
      have s3 : add (mul (add (mul one t) (mul t one)) t) (mul (mul t t) one) = mul (selection.ofRat 3) (mul t t) := by
        rw [h3]; real_grind
      have s5 : add (mul (add (mul (add (mul one t) (mul t one)) (mul t t))
          (mul (mul t t) (add (mul one t) (mul t one)))) t) (mul (mul (mul t t) (mul t t)) one) =
          mul (selection.ofRat 5) (mul (mul t t) (mul t t)) := by
        rw [h5]; real_grind
      rw [s3, s5, ← mul_assoc (selection.ofRat (2 / 3)), c2, ← mul_assoc (selection.ofRat (1 / 5)), c1]
      unfold sq; rw [h2]; real_grind
    rwa [alg] at dPoly
  have sqCont : ∀ t, Approaches (fun d => sq (add t d)) (sq t) := fun t =>
    approaches_mul
      (approaches_sub (approaches_const one)
        (approaches_mul (hasDerivative_continuous (hasDerivative_identity t))
          (hasDerivative_continuous (hasDerivative_identity t))))
      (approaches_sub (approaches_const one)
        (approaches_mul (hasDerivative_continuous (hasDerivative_identity t))
          (hasDerivative_continuous (hasDerivative_identity t))))
  have sqMeas : MeasurableMap borel borel sq :=
    measurable_mul
      (measurable_sub (MeasurableMap.constant borel borel one)
        (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))
      (measurable_sub (MeasurableMap.constant borel borel one)
        (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))
  have iocInt := hasRealIntegral_ioc_of_hasDerivative polyDiff sqCont sqMeas
    (show le (neg one) one by have := one_positive; real_grind)
  have polyVal : sub (poly one) (poly (neg one)) = selection.ofRat (16 / 15) := by
    unfold poly
    have h1 : selection.ofRat 1 = one := ofRat_one
    rw [← h1]
    have r1 : mul (selection.ofRat 1) (selection.ofRat 1) = selection.ofRat 1 := by
      rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
    have rn1 : neg (selection.ofRat 1) = selection.ofRat (-1) := (ofRat_neg 1).symm
    rw [rn1]
    simp only [← ofRat_mul, ← ofRat_sub, ← ofRat_add]
    exact congrArg selection.ofRat (by decide +kernel)
  rw [polyVal] at iocInt
  have bumpEqOnIoc : ∀ t, Ioc (neg one) one t → bumpRaw t = sq t := by
    intro t ht
    by_cases h1 : t = one
    · subst h1
      rw [bumpRaw_zero_of_not_mem (fun h => h.2.2 (le_refl one))]
      unfold sq; rw [mul_one, sub_self, mul_zero]
    · have lt1 : lt t one := ⟨ht.2, fun rev => h1 (le_antisymm ht.2 rev)⟩
      classical
      unfold bumpRaw sq
      rw [ite_eq_left ⟨ht.1, lt1⟩]
  have bumpRestrict : HasRealIntegral (volume.restrict (Ioc (neg one) one)) bumpRaw (selection.ofRat (16 / 15)) :=
    iocInt.congr_ae bumpRaw_measurable
      ((volume.ae_restrict_mem (measurable_ioc (neg one) one)).mono fun t ht => (bumpEqOnIoc t ht).symm)
  have bumpFull : HasRealIntegral volume bumpRaw (selection.ofRat (16 / 15)) := by
    refine HasRealIntegral.of_lintegral_ofReal bumpRaw_measurable bumpRaw_nonneg
      (le_of_lt (ofRat_pos (by decide +kernel))) ?_
    have indEq : (fun t => ENNReal.ofReal (bumpRaw t)) =
        ennrealIndicator (Ioc (neg one) one) (fun t => ENNReal.ofReal (bumpRaw t)) := by
      funext t
      classical
      by_cases ht : Ioc (neg one) one t
      · rw [ennrealIndicator_of_mem ht]
      · rw [ennrealIndicator_of_not_mem ht,
          bumpRaw_zero_of_not_mem (fun h => ht ⟨h.1, le_of_lt h.2⟩), ENNReal.ofReal_zero]
    rw [indEq, lintegral_indicator volume _ (measurable_ioc (neg one) one)]
    exact bumpRestrict.lintegral_ofReal bumpRaw_nonneg
  have scaled := bumpFull.smul (selection.ofRat (15 / 16))
  have cancel : mul (selection.ofRat (15 / 16)) (selection.ofRat (16 / 15)) = one := by
    rw [← ofRat_mul, ← ofRat_one]; exact congrArg selection.ofRat (by decide +kernel)
  rwa [cancel] at scaled

/-- Left-mode bump density `g₁(x) = g(x + 2)`, supported on `(-3, -1)`. -/
@[expose] noncomputable def leftMode (x : Carrier) : Carrier :=
  bumpDensity (add x (selection.ofRat 2))

/-- Right-mode bump density `g₂(x) = g(x - 2)`, supported on `(1, 3)`. -/
@[expose] noncomputable def rightMode (x : Carrier) : Carrier :=
  bumpDensity (sub x (selection.ofRat 2))

/-- Derivative of `leftMode`. -/
@[expose] noncomputable def leftModeDeriv (x : Carrier) : Carrier :=
  bumpDensityDeriv (add x (selection.ofRat 2))

/-- Derivative of `rightMode`. -/
@[expose] noncomputable def rightModeDeriv (x : Carrier) : Carrier :=
  bumpDensityDeriv (sub x (selection.ofRat 2))

/-- Disjoint-support two-mode mixture density `ρ_w(x) = w g₁(x) + (1 - w) g₂(x)`. -/
@[expose] noncomputable def disjointMixtureDensity (w x : Carrier) : Carrier :=
  add (mul w (leftMode x)) (mul (sub one w) (rightMode x))

/-- Derivative of `disjointMixtureDensity w`. -/
@[expose] noncomputable def disjointMixtureDensityDeriv (w x : Carrier) : Carrier :=
  add (mul w (leftModeDeriv x)) (mul (sub one w) (rightModeDeriv x))

/-- Disjoint-support two-mode probability measure `μ_w = ρ_w · λ`. -/
@[expose] noncomputable def disjointMixture (w : Carrier) : Measure borel :=
  volume.withDensity (fun x => ENNReal.ofReal (disjointMixtureDensity w x))

/-- Shared score function on the disjoint mixture support (independent of `w ∈ (0, 1)`). -/
@[expose] noncomputable def disjointScore (x : Carrier) : Carrier :=
  scoreOfDensity1D (disjointMixtureDensity (half one)) (disjointMixtureDensityDeriv (half one)) x

private theorem leftMode_nonneg (x : Carrier) : le zero (leftMode x) :=
  mul_nonnegative (le_of_lt (ofRat_pos (by decide +kernel))) (bumpRaw_nonneg _)

private theorem rightMode_nonneg (x : Carrier) : le zero (rightMode x) :=
  mul_nonnegative (le_of_lt (ofRat_pos (by decide +kernel))) (bumpRaw_nonneg _)

private theorem leftMode_measurable : MeasurableMap borel borel leftMode :=
  measurable_mul (MeasurableMap.constant borel borel _)
    (MeasurableMap.comp bumpRaw_measurable
      (measurable_add (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))

private theorem rightMode_measurable : MeasurableMap borel borel rightMode :=
  measurable_mul (MeasurableMap.constant borel borel _)
    (MeasurableMap.comp bumpRaw_measurable
      (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))

private theorem leftMode_integral_one : HasRealIntegral volume leftMode one := by
  have h := hasRealIntegral_volume_translate (selection.ofRat 2) bumpDensity_integral_one
  exact h.congr fun x => by unfold leftMode; rw [add_comm]

private theorem rightMode_integral_one : HasRealIntegral volume rightMode one := by
  have h := hasRealIntegral_volume_translate (neg (selection.ofRat 2)) bumpDensity_integral_one
  exact h.congr fun x => by unfold rightMode; rw [sub_eq_add_neg, add_comm]

private theorem disjointMixtureDensity_nonneg {w : Carrier} (hw0 : le zero w) (hw1 : le w one)
    (x : Carrier) : le zero (disjointMixtureDensity w x) :=
  add_nonnegative (mul_nonnegative hw0 (leftMode_nonneg x))
    (mul_nonnegative (sub_nonnegative hw1) (rightMode_nonneg x))

private theorem disjointMixtureDensity_measurable (w : Carrier) :
    MeasurableMap borel borel (disjointMixtureDensity w) :=
  measurable_add
    (measurable_mul (MeasurableMap.constant borel borel w) leftMode_measurable)
    (measurable_mul (MeasurableMap.constant borel borel (sub one w)) rightMode_measurable)

private theorem leftMode_zero_of_nonneg {x : Carrier} (hx : le zero x) :
    leftMode x = zero := by
  unfold leftMode bumpDensity
  have hNot : ¬(lt (neg one) (add x (selection.ofRat 2)) ∧ lt (add x (selection.ofRat 2)) one) := by
    intro h
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hlt := h.2
    rw [h2] at hlt
    have := one_positive
    real_grind
  rw [bumpRaw_zero_of_not_mem hNot, mul_zero]

private theorem rightMode_zero_of_nonpos {x : Carrier} (hx : le x zero) :
    rightMode x = zero := by
  unfold rightMode bumpDensity
  have hNot : ¬(lt (neg one) (sub x (selection.ofRat 2)) ∧ lt (sub x (selection.ofRat 2)) one) := by
    intro h
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hgt := h.1
    rw [h2] at hgt
    have := one_positive
    real_grind
  rw [bumpRaw_zero_of_not_mem hNot, mul_zero]

private theorem leftModeDeriv_zero_of_nonneg {x : Carrier} (hx : le zero x) :
    leftModeDeriv x = zero := by
  unfold leftModeDeriv bumpDensityDeriv
  have hNot : ¬(lt (neg one) (add x (selection.ofRat 2)) ∧ lt (add x (selection.ofRat 2)) one) := by
    intro h
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hlt := h.2; rw [h2] at hlt; have := one_positive; real_grind
  rw [bumpDeriv_zero_of_not_mem hNot, mul_zero]

private theorem rightModeDeriv_zero_of_nonpos {x : Carrier} (hx : le x zero) :
    rightModeDeriv x = zero := by
  unfold rightModeDeriv bumpDensityDeriv
  have hNot : ¬(lt (neg one) (sub x (selection.ofRat 2)) ∧ lt (sub x (selection.ofRat 2)) one) := by
    intro h
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hgt := h.1; rw [h2] at hgt; have := one_positive; real_grind
  rw [bumpDeriv_zero_of_not_mem hNot, mul_zero]

/-- For every `w ∈ [0, 1]`, `disjointMixture w` is a probability measure. -/
@[trust_claim] theorem disjointMixture_isProbability {w : Carrier} (hw0 : le zero w) (hw1 : le w one) :
    Measure.IsProbability (disjointMixture w) := by
  constructor
  unfold disjointMixture
  rw [Measure.withDensity_apply _ _ borel.univ, volume.restrict_univ]
  have totInt : HasRealIntegral volume (disjointMixtureDensity w) one := by
    have s := (leftMode_integral_one.smul w).add (rightMode_integral_one.smul (sub one w))
    have eq1 : add (mul w one) (mul (sub one w) one) = one := by real_grind
    rwa [eq1] at s
  rw [totInt.lintegral_ofReal (disjointMixtureDensity_nonneg hw0 hw1), ENNReal.ofReal_one]

/-- Mass assigned by `disjointMixture w` to the right half-line `(0, ∞)` equals `1 - w`. -/
@[trust_claim] theorem disjointMixture_ioi_zero {w : Carrier} (hw1 : le w one) :
    disjointMixture w (Ioi zero) = ENNReal.ofReal (sub one w) := by
  unfold disjointMixture
  rw [Measure.withDensity_apply _ _ (measurable_ioi zero),
    ← lintegral_indicator volume _ (measurable_ioi zero)]
  have eqRight : ennrealIndicator (Ioi zero) (fun x => ENNReal.ofReal (disjointMixtureDensity w x)) =
      fun x => ENNReal.ofReal (mul (sub one w) (rightMode x)) := by
    funext x
    classical
    by_cases hx : Ioi zero x
    · rw [ennrealIndicator_of_mem hx]
      unfold disjointMixtureDensity
      rw [leftMode_zero_of_nonneg (le_of_lt hx), mul_zero, zero_add]
    · rw [ennrealIndicator_of_not_mem hx,
        rightMode_zero_of_nonpos (not_lt_iff_le.mp hx), mul_zero, ENNReal.ofReal_zero]
  rw [eqRight]
  have rInt := rightMode_integral_one.smul (sub one w)
  rw [mul_one] at rInt
  exact rInt.lintegral_ofReal fun x => mul_nonnegative (sub_nonnegative hw1) (rightMode_nonneg x)

/-- Distinct weights `w₁ ≠ w₂` with `w₁, w₂ ≤ 1` produce distinct measures. -/
@[trust_claim] theorem disjointMixture_ne {w₁ w₂ : Carrier}
    (hw₁1 : le w₁ one) (hw₂1 : le w₂ one) (hne : w₁ ≠ w₂) :
    disjointMixture w₁ ≠ disjointMixture w₂ := by
  intro eqM
  have atIoi := congrArg (fun m : Measure borel => m (Ioi zero)) eqM
  rw [disjointMixture_ioi_zero hw₁1, disjointMixture_ioi_zero hw₂1] at atIoi
  have eqSub : sub one w₁ = sub one w₂ := by
    have h := congrArg ENNReal.toReal atIoi
    rwa [ENNReal.toReal_ofReal (sub_nonnegative hw₁1), ENNReal.toReal_ofReal (sub_nonnegative hw₂1)] at h
  exact hne (by real_grind)

/-- Wenliang–Kanagawa (2020) Score-Blindness Identity: for EVERY `w₁, w₂ ∈ (0, 1)`
and EVERY point `x ∈ ℝ`, the unnormalized score functions `ρ'_w / ρ_w` of the
two distinct disjoint mixtures agree identically! -/
@[trust_claim] theorem disjointMixture_score_agree {w₁ w₂ : Carrier}
    (hw₁0 : lt zero w₁) (hw₁1 : lt w₁ one)
    (hw₂0 : lt zero w₂) (hw₂1 : lt w₂ one) (x : Carrier) :
    scoreOfDensity1D (disjointMixtureDensity w₁) (disjointMixtureDensityDeriv w₁) x =
      scoreOfDensity1D (disjointMixtureDensity w₂) (disjointMixtureDensityDeriv w₂) x := by
  rcases le_total zero x with hx | hx
  · unfold scoreOfDensity1D disjointMixtureDensity disjointMixtureDensityDeriv
    simp only [leftMode_zero_of_nonneg hx, leftModeDeriv_zero_of_nonneg hx, mul_zero, zero_add]
    have h1 := scoreOfDensity1D_scale_invariant (pTilde := rightMode) (pTilde' := rightModeDeriv)
      (x := x) (sub_positive_iff.mpr hw₁1)
    have h2 := scoreOfDensity1D_scale_invariant (pTilde := rightMode) (pTilde' := rightModeDeriv)
      (x := x) (sub_positive_iff.mpr hw₂1)
    exact h1.trans h2.symm
  · unfold scoreOfDensity1D disjointMixtureDensity disjointMixtureDensityDeriv
    simp only [rightMode_zero_of_nonpos hx, rightModeDeriv_zero_of_nonpos hx, mul_zero, add_zero]
    have h1 := scoreOfDensity1D_scale_invariant (pTilde := leftMode) (pTilde' := leftModeDeriv)
      (x := x) hw₁0
    have h2 := scoreOfDensity1D_scale_invariant (pTilde := leftMode) (pTilde' := leftModeDeriv)
      (x := x) hw₂0
    exact h1.trans h2.symm

@[trust_claim] theorem disjointMixture_deriv_eq_mul_score {w : Carrier}
    (hw0 : lt zero w) (hw1 : lt w one) (x : Carrier) :
    disjointMixtureDensityDeriv w x = mul (disjointMixtureDensity w x) (disjointScore x) := by
  have eqScore : disjointScore x =
      scoreOfDensity1D (disjointMixtureDensity w) (disjointMixtureDensityDeriv w) x :=
    disjointMixture_score_agree (half_positive one_positive)
      (by have h := add_half one; have hp := half_positive one_positive; real_grind)
      hw0 hw1 x
  rw [eqScore]
  unfold scoreOfDensity1D
  by_cases h0 : disjointMixtureDensity w x = zero
  · rw [h0, zero_mul]
    have hLeftZero : leftMode x = zero := by
      have nonnegR := mul_nonnegative (le_of_lt (sub_positive_iff.mpr hw1)) (rightMode_nonneg x)
      have nonnegL := mul_nonnegative (le_of_lt hw0) (leftMode_nonneg x)
      have wl0 : mul w (leftMode x) = zero := by
        unfold disjointMixtureDensity at h0
        real_grind
      exact mul_left_cancel_of_nonzero (nonzero_of_positive hw0) (wl0.trans (mul_zero w).symm)
    have hRightZero : rightMode x = zero := by
      have nonnegR := mul_nonnegative (le_of_lt (sub_positive_iff.mpr hw1)) (rightMode_nonneg x)
      have nonnegL := mul_nonnegative (le_of_lt hw0) (leftMode_nonneg x)
      have wr0 : mul (sub one w) (rightMode x) = zero := by
        unfold disjointMixtureDensity at h0
        real_grind
      exact mul_left_cancel_of_nonzero (nonzero_of_positive (sub_positive_iff.mpr hw1))
        (wr0.trans (mul_zero _).symm)
    have hLNot : ¬(lt (neg one) (add x (selection.ofRat 2)) ∧ lt (add x (selection.ofRat 2)) one) := by
      intro hIn
      have posL : lt zero (leftMode x) := mul_positive (ofRat_pos (by decide +kernel)) (bumpRaw_pos_of_mem hIn)
      exact posL.2 (hLeftZero ▸ le_refl zero)
    have hRNot : ¬(lt (neg one) (sub x (selection.ofRat 2)) ∧ lt (sub x (selection.ofRat 2)) one) := by
      intro hIn
      have posR : lt zero (rightMode x) := mul_positive (ofRat_pos (by decide +kernel)) (bumpRaw_pos_of_mem hIn)
      exact posR.2 (hRightZero ▸ le_refl zero)
    unfold disjointMixtureDensityDeriv leftModeDeriv rightModeDeriv bumpDensityDeriv
    simp only [bumpDeriv_zero_of_not_mem hLNot, bumpDeriv_zero_of_not_mem hRNot, mul_zero, add_zero]
  · rw [mul_div_cancel _ h0]

private theorem disjointMixtureDensity_hasDerivative (w x : Carrier) :
    HasDerivative (disjointMixtureDensity w) x (disjointMixtureDensityDeriv w x) := by
  have dL : HasDerivative leftMode x (leftModeDeriv x) := by
    have comp := hasDerivative_comp (outer := bumpRaw) (inner := fun u => add u (selection.ofRat 2))
      (hasDerivative_bumpRaw (add x (selection.ofRat 2)))
      (hasDerivative_add (hasDerivative_identity x) (hasDerivative_const _ x))
    rw [add_zero, mul_one] at comp
    exact hasDerivative_smul (selection.ofRat (15 / 16)) comp
  have dR : HasDerivative rightMode x (rightModeDeriv x) := by
    have comp := hasDerivative_comp (outer := bumpRaw) (inner := fun u => sub u (selection.ofRat 2))
      (hasDerivative_bumpRaw (sub x (selection.ofRat 2)))
      (hasDerivative_sub (hasDerivative_identity x) (hasDerivative_const _ x))
    rw [sub_zero, mul_one] at comp
    exact hasDerivative_smul (selection.ofRat (15 / 16)) comp
  exact hasDerivative_add (hasDerivative_smul w dL) (hasDerivative_smul (sub one w) dR)

private theorem disjointMixtureDensity_zero_outside {w x : Carrier}
    (hOut : lt (selection.ofRat 3) (abs x)) :
    disjointMixtureDensity w x = zero := by
  have h2 : selection.ofRat 2 = add one one := by
    rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have h3 : selection.ofRat 3 = add (add one one) one := by
    rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have hOutL : ¬(lt (neg one) (add x (selection.ofRat 2)) ∧ lt (add x (selection.ofRat 2)) one) := by
    intro h
    rcases le_total zero x with hx | hx
    · rw [abs_of_nonnegative hx] at hOut; have := h.2; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
    · rw [abs_of_nonpositive hx] at hOut; have := h.1; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
  have hOutR : ¬(lt (neg one) (sub x (selection.ofRat 2)) ∧ lt (sub x (selection.ofRat 2)) one) := by
    intro h
    rcases le_total zero x with hx | hx
    · rw [abs_of_nonnegative hx] at hOut; have := h.2; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
    · rw [abs_of_nonpositive hx] at hOut; have := h.1; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
  unfold disjointMixtureDensity leftMode rightMode bumpDensity
  simp only [bumpRaw_zero_of_not_mem hOutL, bumpRaw_zero_of_not_mem hOutR, mul_zero, add_zero]

private theorem disjointMixtureDensityDeriv_zero_outside {w x : Carrier}
    (hOut : lt (selection.ofRat 3) (abs x)) :
    disjointMixtureDensityDeriv w x = zero := by
  have h2 : selection.ofRat 2 = add one one := by
    rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have h3 : selection.ofRat 3 = add (add one one) one := by
    rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have hOutL : ¬(lt (neg one) (add x (selection.ofRat 2)) ∧ lt (add x (selection.ofRat 2)) one) := by
    intro h
    rcases le_total zero x with hx | hx
    · rw [abs_of_nonnegative hx] at hOut; have := h.2; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
    · rw [abs_of_nonpositive hx] at hOut; have := h.1; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
  have hOutR : ¬(lt (neg one) (sub x (selection.ofRat 2)) ∧ lt (sub x (selection.ofRat 2)) one) := by
    intro h
    rcases le_total zero x with hx | hx
    · rw [abs_of_nonnegative hx] at hOut; have := h.2; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
    · rw [abs_of_nonpositive hx] at hOut; have := h.1; rw [h2] at this; rw [h3] at hOut; have := one_positive; real_grind
  unfold disjointMixtureDensityDeriv leftModeDeriv rightModeDeriv bumpDensityDeriv
  simp only [bumpDeriv_zero_of_not_mem hOutL, bumpDeriv_zero_of_not_mem hOutR, mul_zero, add_zero]

/-- Necessity Counterexample 1 (Disjoint-Support Multimodal Score Blindness):
dropping global positivity / connected support allows `p = μ_{1/2} ≠ μ_w = q`
to satisfy `E_q[𝒯_p φ] = 0` for EVERY `C¹` test function `φ`! -/
@[trust_claim] theorem disjointMixture_stein_vanishes {w : Carrier}
    (hw0 : lt zero w) (hw1 : lt w one)
    {φ φ' : Carrier → Carrier}
    (φDiff : ∀ x, HasDerivative φ x (φ' x))
    (φ'Cont : ∀ x, Approaches (fun d => φ' (add x d)) (φ' x))
    (φMeas : MeasurableMap borel borel φ)
    (φ'Meas : MeasurableMap borel borel φ') :
    HasRealIntegral (disjointMixture w) (steinOp1D disjointScore φ φ') zero := by
  have derivEq : ∀ x, add (mul (disjointMixtureDensityDeriv w x) (φ x))
        (mul (disjointMixtureDensity w x) (φ' x)) =
      mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x) := fun x => by
    unfold steinOp1D
    rw [disjointMixture_deriv_eq_mul_score hw0 hw1 x]
    real_grind
  have hDiff : ∀ x, HasDerivative (fun y => mul (disjointMixtureDensity w y) (φ y)) x
      (mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x)) := fun x => by
    have hd := hasDerivative_mul (disjointMixtureDensity_hasDerivative w x) (φDiff x)
    rwa [derivEq x] at hd
  have hCont : ∀ x, Approaches
      (fun d => mul (disjointMixtureDensity w (add x d)) (steinOp1D disjointScore φ φ' (add x d)))
      (mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x)) := fun x => by
    have c1 : Approaches (fun d => disjointMixtureDensity w (add x d)) (disjointMixtureDensity w x) :=
      hasDerivative_continuous (disjointMixtureDensity_hasDerivative w x)
    have c2 : Approaches (fun d => disjointMixtureDensityDeriv w (add x d)) (disjointMixtureDensityDeriv w x) := by
      unfold disjointMixtureDensityDeriv leftModeDeriv rightModeDeriv bumpDensityDeriv
      have cL : Approaches (fun d => bumpDeriv (add (add x d) (selection.ofRat 2)))
          (bumpDeriv (add x (selection.ofRat 2))) := by
        have h := bumpDeriv_continuous (add x (selection.ofRat 2))
        have eqF : (fun d => bumpDeriv (add (add x (selection.ofRat 2)) d)) =
            fun d => bumpDeriv (add (add x d) (selection.ofRat 2)) :=
          funext fun d => congrArg bumpDeriv (by real_grind)
        rwa [eqF] at h
      have cR : Approaches (fun d => bumpDeriv (sub (add x d) (selection.ofRat 2)))
          (bumpDeriv (sub x (selection.ofRat 2))) := by
        have h := bumpDeriv_continuous (sub x (selection.ofRat 2))
        have eqF : (fun d => bumpDeriv (add (sub x (selection.ofRat 2)) d)) =
            fun d => bumpDeriv (sub (add x d) (selection.ofRat 2)) :=
          funext fun d => congrArg bumpDeriv (by real_grind)
        rwa [eqF] at h
      exact approaches_add
        (approaches_mul (approaches_const w) (approaches_mul (approaches_const _) cL))
        (approaches_mul (approaches_const (sub one w)) (approaches_mul (approaches_const _) cR))
    have cPhi : Approaches (fun d => φ (add x d)) (φ x) := hasDerivative_continuous (φDiff x)
    have cComb := approaches_add (approaches_mul c2 cPhi) (approaches_mul c1 (φ'Cont x))
    have eqF : (fun d => add (mul (disjointMixtureDensityDeriv w (add x d)) (φ (add x d)))
          (mul (disjointMixtureDensity w (add x d)) (φ' (add x d)))) =
        fun d => mul (disjointMixtureDensity w (add x d)) (steinOp1D disjointScore φ φ' (add x d)) :=
      funext fun d => derivEq (add x d)
    rw [eqF, derivEq x] at cComb
    exact cComb
  have scoreMeas : MeasurableMap borel borel disjointScore := by
    unfold disjointScore scoreOfDensity1D
    have dMeas : MeasurableMap borel borel (disjointMixtureDensityDeriv (half one)) :=
      measurable_add
        (measurable_mul (MeasurableMap.constant borel borel _)
          (measurable_mul (MeasurableMap.constant borel borel _)
            (MeasurableMap.comp bumpDeriv_measurable
              (measurable_add (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))))
        (measurable_mul (MeasurableMap.constant borel borel _)
          (measurable_mul (MeasurableMap.constant borel borel _)
            (MeasurableMap.comp bumpDeriv_measurable
              (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))))
    exact fun {set} hset => measurable_div dMeas (disjointMixtureDensity_measurable (half one)) hset
  have opMeas : MeasurableMap borel borel (steinOp1D disjointScore φ φ') :=
    measurable_add (measurable_mul scoreMeas φMeas) φ'Meas
  have prodMeas : MeasurableMap borel borel
      (fun x => mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x)) :=
    measurable_mul (disjointMixtureDensity_measurable w) opMeas
  have sizeFin : ENNReal.Finite (lintegral volume (fun x =>
      ENNReal.ofReal (abs (mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x))))) := by
    have lo : lt (neg (selection.ofRat 4)) (neg (selection.ofRat 3)) := by
      rw [← ofRat_neg, ← ofRat_neg]; exact (ofRat_lt_iff (-4) (-3)).mpr (by decide +kernel)
    have hi : lt (selection.ofRat 3) (selection.ofRat 4) := (ofRat_lt_iff 3 4).mpr (by decide +kernel)
    obtain ⟨B, hB⟩ := bounded_of_continuous
      (function := fun x => mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x))
      (lower := neg (selection.ofRat 4)) (upper := selection.ofRat 4)
      (fun pt _ _ => hCont pt) lo hi
    have leInd : ∀ x, ENNReal.le
        (ENNReal.ofReal (abs (mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x))))
        (ennrealIndicator (Ioc (neg (selection.ofRat 3)) (selection.ofRat 3))
          (fun _ => ENNReal.ofReal B) x) := by
      intro x
      classical
      by_cases hx : Ioc (neg (selection.ofRat 3)) (selection.ofRat 3) x
      · rw [ennrealIndicator_of_mem hx]
        exact ENNReal.ofReal_monotone (hB x (le_of_lt hx.1) hx.2)
      · rw [ennrealIndicator_of_not_mem hx]
        have zeroAt : mul (disjointMixtureDensity w x) (steinOp1D disjointScore φ φ' x) = zero := by
          rw [← derivEq x]
          by_cases hgt : lt (selection.ofRat 3) (abs x)
          · rw [disjointMixtureDensity_zero_outside hgt, disjointMixtureDensityDeriv_zero_outside hgt,
              zero_mul, zero_mul, add_zero]
          · have hle3 : le (abs x) (selection.ofRat 3) := not_lt_iff_le.mp hgt
            have hEqNeg3 : x = neg (selection.ofRat 3) := by
              have ⟨h1, h2⟩ := abs_le.mp hle3
              have notGt : ¬ lt (neg (selection.ofRat 3)) x := fun h => hx ⟨h, h2⟩
              exact le_antisymm (not_lt_iff_le.mp notGt) h1
            subst hEqNeg3
            have h2 : selection.ofRat 2 = add one one := by
              rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
            have h3 : selection.ofRat 3 = add (add one one) one := by
              rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
            have hNL : ¬(lt (neg one) (add (neg (selection.ofRat 3)) (selection.ofRat 2)) ∧
                lt (add (neg (selection.ofRat 3)) (selection.ofRat 2)) one) := by
              intro h; have := h.1; rw [h2, h3] at this; real_grind
            have hNR : ¬(lt (neg one) (sub (neg (selection.ofRat 3)) (selection.ofRat 2)) ∧
                lt (sub (neg (selection.ofRat 3)) (selection.ofRat 2)) one) := by
              intro h; have := h.1; rw [h2, h3] at this; have := one_positive; real_grind
            unfold disjointMixtureDensity disjointMixtureDensityDeriv leftMode rightMode leftModeDeriv rightModeDeriv bumpDensity bumpDensityDeriv
            simp only [bumpRaw_zero_of_not_mem hNL, bumpRaw_zero_of_not_mem hNR,
              bumpDeriv_zero_of_not_mem hNL, bumpDeriv_zero_of_not_mem hNR,
              mul_zero, zero_mul, add_zero]
        rw [zeroAt, abs_zero, ENNReal.ofReal_zero]
        exact ENNReal.le_refl _
    refine ENNReal.finite_of_le (lintegral_mono volume leInd) ?_
    rw [lintegral_indicator volume _ (measurable_ioc (neg (selection.ofRat 3)) (selection.ofRat 3)),
      lintegral_const, Measure.restrict_apply_univ, volume_ioc]
    exact ENNReal.mul_finite (ENNReal.ofReal_finite B) (ENNReal.ofReal_finite _)
  have decay : VanishesAtInfinity (fun x => mul (disjointMixtureDensity w x) (φ x)) := fun ε hε =>
    ⟨selection.ofRat 3, ofRat_pos (by decide +kernel), fun x hx => by
      dsimp only
      rw [disjointMixtureDensity_zero_outside hx, zero_mul, abs_zero]
      exact hε⟩
  have volZero := hasRealIntegral_volume_derivative_zero hDiff hCont prodMeas sizeFin decay
  exact hasRealIntegral_withDensity_ofReal_of_mul
    (disjointMixtureDensity_nonneg (le_of_lt hw0) (le_of_lt hw1))
    (disjointMixtureDensity_measurable w) opMeas volZero

/-- Lift a 1D measure on `borel` to `Space.pi (fun _ : Fin 1 => borel)`. -/
@[expose] noncomputable def lift1D (μ : Measure borel) : Measure (Space.pi fun _ : Fin 1 => borel) :=
  μ.map vec1 (Space.pi_measurable fun _ => MeasurableMap.identity borel)

/-- Concrete disjoint-support Wenliang–Kanagawa witness: `p = μ_{1/2}` vs
`q = μ_{3/4}` are distinct probability measures (`p ≠ q`), yet `p` and `q` have
identical score functions and `KSD²(q, p) = 0` for EVERY `C¹` `DiffKernel 1`! -/
@[trust_claim] theorem disjointMixture_ksd_blindness
    (K : DiffKernel 1)
    (kMeas : MeasurableMap (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
      (fun xy => K.k xy.1 xy.2))
    (gXMeas : MeasurableMap (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
      (fun xy => K.gradX xy.1 xy.2 0))
    (gYMeas : MeasurableMap (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
      (fun xy => K.gradY xy.1 xy.2 0))
    (mDMeas : MeasurableMap (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
      (fun xy => K.mixedDiag xy.1 xy.2 0))
    (gYCont : ∀ x y, Approaches (fun d => K.gradY (vec1 x) (vec1 (add y d)) 0) (K.gradY (vec1 x) (vec1 y) 0))
    (mDCont : ∀ x y, Approaches (fun d => K.mixedDiag (vec1 x) (vec1 (add y d)) 0) (K.mixedDiag (vec1 x) (vec1 y) 0))
    (uSizeFinite : ENNReal.Finite (lintegral
      (Measure.prod (lift1D (disjointMixture (selection.ofRat (3 / 4))))
        (lift1D (disjointMixture (selection.ofRat (3 / 4))))
        (Measure.SFinite.ofFinite ((disjointMixture_isProbability
          (le_of_lt (ofRat_pos (by decide +kernel)))
          (le_of_lt (by rw [← ofRat_one]; exact (ofRat_lt_iff (3 / 4) 1).mpr (by decide +kernel)))).map
            vec1 (Space.pi_measurable fun _ => MeasurableMap.identity borel)).to_finite))
      (fun xy => ENNReal.ofReal (abs (steinKernel (fun z _ => disjointScore (z 0)) K xy.1 xy.2))))) :
    let p := lift1D (disjointMixture (half one))
    let q := lift1D (disjointMixture (selection.ofRat (3 / 4)))
    let qProb := (disjointMixture_isProbability
      (le_of_lt (ofRat_pos (by decide +kernel)))
      (le_of_lt (by rw [← ofRat_one]; exact (ofRat_lt_iff (3 / 4) 1).mpr (by decide +kernel)))).map
        vec1 (Space.pi_measurable fun _ => MeasurableMap.identity borel)
    p ≠ q ∧
    HasRealIntegral (Measure.prod q q (Measure.SFinite.ofFinite qProb.to_finite))
      (fun xy => steinKernel (fun z _ => disjointScore (z 0)) K xy.1 xy.2) zero := by
  intro p q qProb
  have hHalf0 : lt zero (half one) := half_positive one_positive
  have hHalf1 : lt (half one) one := by have := add_half one; real_grind
  have h34_0 : lt zero (selection.ofRat (3 / 4)) := ofRat_pos (by decide +kernel)
  have h34_1 : lt (selection.ofRat (3 / 4)) one := by
    rw [← ofRat_one]; exact (ofRat_lt_iff (3 / 4) 1).mpr (by decide +kernel)
  have hNeRat : half one ≠ selection.ofRat (3 / 4) := by
    intro eq
    have hHalfEq : half one = selection.ofRat (1 / 2) := by
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have hh := add_half one
      have h2m : mul (selection.ofRat 2) (selection.ofRat (1 / 2)) = one := by
        rw [← ofRat_mul, ← ofRat_one]; exact congrArg selection.ofRat (by decide +kernel)
      rw [h2] at h2m
      real_grind
    rw [hHalfEq] at eq
    have hlt := (ofRat_lt_iff (1 / 2) (3 / 4)).mpr (by decide +kernel)
    exact hlt.2 (eq ▸ le_refl _)
  have hNe : p ≠ q := by
    intro eqPQ
    have eval0 := congrArg (fun m : Measure _ => m.map (fun z => z 0)
      (Space.coordinate_measurable (fun _ : Fin 1 => borel) 0)) eqPQ
    have mapBack : ∀ μ : Measure borel,
        (lift1D μ).map (fun z => z 0) (Space.coordinate_measurable (fun _ : Fin 1 => borel) 0) = μ := fun μ => by
      have hC := Measure.map_comp μ vec1 (fun z => z 0)
        (Space.pi_measurable fun _ => MeasurableMap.identity borel)
        (Space.coordinate_measurable (fun _ : Fin 1 => borel) 0)
      have eqId : (fun x => (vec1 x) 0) = fun x => x := rfl
      exact hC.trans ((Measure.map_congr_function μ _ (MeasurableMap.identity borel) eqId).trans (Measure.map_id μ))
    rw [mapBack, mapBack] at eval0
    exact disjointMixture_ne (le_of_lt hHalf1) (le_of_lt h34_1) hNeRat eval0
  refine ⟨hNe, ?_⟩
  let s1 : (Fin 1 → Carrier) → (Fin 1 → Carrier) := fun z _ => disjointScore (z 0)
  have scoreMeas : MeasurableMap borel borel disjointScore := by
    unfold disjointScore scoreOfDensity1D
    have dMeas : MeasurableMap borel borel (disjointMixtureDensityDeriv (half one)) :=
      measurable_add
        (measurable_mul (MeasurableMap.constant borel borel _)
          (measurable_mul (MeasurableMap.constant borel borel _)
            (MeasurableMap.comp bumpDeriv_measurable
              (measurable_add (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))))
        (measurable_mul (MeasurableMap.constant borel borel _)
          (measurable_mul (MeasurableMap.constant borel borel _)
            (MeasurableMap.comp bumpDeriv_measurable
              (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)))))
    exact fun {set} hset => measurable_div dMeas (disjointMixtureDensity_measurable (half one)) hset
  have uMeas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
      (fun xy => steinKernel s1 K xy.1 xy.2) := by
    have sX : MeasurableMap
        (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
        (fun xy : (Fin 1 → Carrier) × (Fin 1 → Carrier) => disjointScore (xy.1 0)) :=
      MeasurableMap.comp scoreMeas
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin 1 => borel) 0)
          (Space.first_measurable (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)))
    have sY : MeasurableMap
        (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)) borel
        (fun xy : (Fin 1 → Carrier) × (Fin 1 → Carrier) => disjointScore (xy.2 0)) :=
      MeasurableMap.comp scoreMeas
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin 1 => borel) 0)
          (Space.second_measurable (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel)))
    have eqU : (fun xy : (Fin 1 → Carrier) × (Fin 1 → Carrier) => steinKernel s1 K xy.1 xy.2) =
        fun xy => add (add (mul (mul (disjointScore (xy.1 0)) (disjointScore (xy.2 0))) (K.k xy.1 xy.2))
              (mul (disjointScore (xy.1 0)) (K.gradY xy.1 xy.2 0)))
            (add (mul (K.gradX xy.1 xy.2 0) (disjointScore (xy.2 0))) (K.mixedDiag xy.1 xy.2 0)) := by
      funext xy
      unfold steinKernel s1
      show add (add (mul (add zero (mul (disjointScore (xy.1 0)) (disjointScore (xy.2 0)))) (K.k xy.1 xy.2))
            (add zero (mul (disjointScore (xy.1 0)) (K.gradY xy.1 xy.2 0))))
          (add (add zero (mul (K.gradX xy.1 xy.2 0) (disjointScore (xy.2 0))))
            (add zero (K.mixedDiag xy.1 xy.2 0))) = _
      real_grind
    rw [eqU]
    exact fun {set} hset => measurable_add
      (measurable_add (measurable_mul (measurable_mul sX sY) kMeas) (measurable_mul sX gYMeas))
      (measurable_add (measurable_mul gXMeas sY) mDMeas) hset
  refine steinKernel_integral_zero (Measure.SFinite.ofFinite qProb.to_finite) uMeas uSizeFinite ?_
  refine Measure.ae_of_forall fun x => ?_
  have eqVecX : vec1 (x 0) = x := by
    funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  let φ : Carrier → Carrier := fun y => steinSliceField s1 K x (vec1 y) 0
  let φ' : Carrier → Carrier := fun y => steinSliceFieldDeriv s1 K x (vec1 y) 0
  have updVec1 : ∀ y t : Carrier, updateCoord (vec1 y) 0 t = vec1 t := fun y t => by
    funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; exact updateCoord_self _ 0 t
  have φDiff : ∀ y, HasDerivative φ y (φ' y) := fun y => by
    have hp := steinSliceField_hasPartial s1 K x (vec1 y) 0
    unfold HasPartialDerivative at hp
    have eqF : (fun t => steinSliceField s1 K x (updateCoord (vec1 y) 0 t) 0) = φ :=
      funext fun t => congrArg (fun z => steinSliceField s1 K x z 0) (updVec1 y t)
    rwa [eqF] at hp
  have φ'Cont : ∀ y, Approaches (fun d => φ' (add y d)) (φ' y) := fun y => by
    unfold φ' steinSliceFieldDeriv s1
    rw [← eqVecX]
    exact approaches_add
      (approaches_mul (approaches_const _) (gYCont (x 0) y))
      (mDCont (x 0) y)
  have pairSlice : MeasurableMap borel
      (Space.product (Space.pi fun _ : Fin 1 => borel) (Space.pi fun _ : Fin 1 => borel))
      (fun y => (x, vec1 y)) :=
    Space.pair_measurable (MeasurableMap.constant borel _ x)
      (Space.pi_measurable fun _ => MeasurableMap.identity borel)
  have φMeas : MeasurableMap borel borel φ :=
    measurable_add
      (measurable_mul (MeasurableMap.constant borel borel (s1 x 0)) (MeasurableMap.comp kMeas pairSlice))
      (MeasurableMap.comp gXMeas pairSlice)
  have φ'Meas : MeasurableMap borel borel φ' :=
    measurable_add
      (measurable_mul (MeasurableMap.constant borel borel (s1 x 0)) (MeasurableMap.comp gYMeas pairSlice))
      (MeasurableMap.comp mDMeas pairSlice)
  have base1D := disjointMixture_stein_vanishes h34_0 h34_1 φDiff φ'Cont φMeas φ'Meas
  have opMeas : MeasurableMap (Space.pi fun _ : Fin 1 => borel) borel
      (steinOp s1 (steinSliceField s1 K x) (steinSliceFieldDeriv s1 K x)) := by
    have eqOp : steinOp s1 (steinSliceField s1 K x) (steinSliceFieldDeriv s1 K x) =
        fun y => steinKernel s1 K x y :=
      funext fun y => (steinKernel_eq_steinOp_right s1 K x y).symm
    rw [eqOp]
    exact fun {set} hset => MeasurableMap.comp uMeas
      (Space.pair_measurable (MeasurableMap.constant _ _ x) (MeasurableMap.identity _)) hset
  have pushed := hasRealIntegral_map (disjointMixture (selection.ofRat (3 / 4)))
    vec1 (Space.pi_measurable fun _ => MeasurableMap.identity borel) opMeas
    (base1D.congr fun y => by
      unfold steinOp1D steinOp φ φ' s1
      show add (mul (disjointScore y) (steinSliceField s1 K x (vec1 y) 0))
          (steinSliceFieldDeriv s1 K x (vec1 y) 0) =
        add (add zero (mul (disjointScore y) (steinSliceField s1 K x (vec1 y) 0)))
          (add zero (steinSliceFieldDeriv s1 K x (vec1 y) 0))
      real_grind)
  exact pushed

/-- Globally positive symmetric two-mode Gaussian mixture density:
`ρ_{Δ, w}(x) = w φ(x + Δ) + (1 - w) φ(x - Δ)` with unit-variance components. -/
@[expose] noncomputable def gaussMixDensity (Δ w x : Carrier) : Carrier :=
  add (mul w (Gaussian.density (neg Δ) one x).toReal)
      (mul (sub one w) (Gaussian.density Δ one x).toReal)

/-- Exact derivative of `gaussMixDensity Δ w`. -/
@[expose] noncomputable def gaussMixDensityDeriv (Δ w x : Carrier) : Carrier :=
  add (mul w (neg (mul (Gaussian.density (neg Δ) one x).toReal (add x Δ))))
      (mul (sub one w) (neg (mul (Gaussian.density Δ one x).toReal (sub x Δ))))

/-- Globally positive Gaussian mixture probability measure `ρ_{Δ, w} · λ`. -/
@[expose] noncomputable def gaussMixMeasure (Δ w : Carrier) : Measure borel :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussMixDensity Δ w x))

/-- Exact unnormalized score `s_{Δ, w}(x) = ρ'_{Δ, w}(x) / ρ_{Δ, w}(x)` of the
globally positive Gaussian mixture. -/
@[expose] noncomputable def gaussMixScore (Δ w x : Carrier) : Carrier :=
  scoreOfDensity1D (gaussMixDensity Δ w) (gaussMixDensityDeriv Δ w) x

/-- `gaussMixDensity Δ w` is strictly positive everywhere on `ℝ` for `w ∈ (0, 1)`. -/
@[trust_claim] theorem gaussMixDensity_pos (Δ : Carrier) {w : Carrier}
    (hw0 : lt zero w) (hw1 : lt w one) (x : Carrier) :
    lt zero (gaussMixDensity Δ w x) := by
  unfold gaussMixDensity
  have t1 := mul_positive hw0 (Gaussian.density_positive (neg Δ) one one_positive x)
  have t2 := mul_positive (sub_positive_iff.mpr hw1) (Gaussian.density_positive Δ one one_positive x)
  real_grind

private theorem gaussDensity_borel_measurable (μ : Carrier) :
    MeasurableMap borel borel (fun x => (Gaussian.density μ one x).toReal) := by
  have eqF : (fun x => (Gaussian.density μ one x).toReal) =
      fun x => ENNReal.toReal (ENNReal.finite (Gaussian.density μ one x)) := funext fun _ => rfl
  rw [eqF]
  exact fun {set} hset => MeasurableMap.comp toReal_measurable (Gaussian.density_measurable_slice μ one).measurableMap hset

private theorem gaussDensity_integral_one (μ : Carrier) :
    HasRealIntegral volume (fun x => (Gaussian.density μ one x).toReal) one := by
  refine HasRealIntegral.of_lintegral_ofReal (gaussDensity_borel_measurable μ)
    (fun x => (Gaussian.density μ one x).property) (le_of_lt one_positive) ?_
  have eqE : (fun x => ENNReal.ofReal (Gaussian.density μ one x).toReal) =
      fun x => ENNReal.finite (Gaussian.density μ one x) :=
    funext fun x => ennreal_ofReal_nnreal (Gaussian.density μ one x)
  rw [eqE, Gaussian.density_integral μ one one_positive, ENNReal.ofReal_one]

/-- Every globally positive Gaussian mixture `gaussMixMeasure Δ w` (`w ∈ (0, 1)`)
is a probability measure. -/
@[trust_claim] theorem gaussMixMeasure_isProbability (Δ : Carrier) {w : Carrier}
    (hw0 : lt zero w) (hw1 : lt w one) :
    Measure.IsProbability (gaussMixMeasure Δ w) := by
  constructor
  unfold gaussMixMeasure
  rw [Measure.withDensity_apply _ _ borel.univ, volume.restrict_univ]
  have totInt : HasRealIntegral volume (gaussMixDensity Δ w) one := by
    have s := ((gaussDensity_integral_one (neg Δ)).smul w).add
      ((gaussDensity_integral_one Δ).smul (sub one w))
    have eq1 : add (mul w one) (mul (sub one w) one) = one := by real_grind
    rwa [eq1] at s
  rw [totInt.lintegral_ofReal (fun x => le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x)), ENNReal.ofReal_one]

/-- Exact derivative of `log ρ_{Δ, w}` equals `gaussMixScore Δ w`. -/
@[trust_claim] theorem gaussMix_hasDerivative_log (Δ : Carrier) {w : Carrier}
    (hw0 : lt zero w) (hw1 : lt w one) (x : Carrier) :
    HasDerivative (fun y => logIntegral (gaussMixDensity Δ w y)) x (gaussMixScore Δ w x) := by
  have dL := Gaussian.hasDerivative_density_value (neg Δ) one x one_positive
  have dR := Gaussian.hasDerivative_density_value Δ one x one_positive
  rw [div_one, show sub x (neg Δ) = add x Δ by real_grind] at dL
  rw [div_one] at dR
  have dMix : HasDerivative (gaussMixDensity Δ w) x (gaussMixDensityDeriv Δ w x) :=
    hasDerivative_add (hasDerivative_smul w dL) (hasDerivative_smul (sub one w) dR)
  exact hasDerivative_log_density1D (gaussMixDensity_pos Δ hw0 hw1 x) dMix

/-- Macroscopic separation floor: for EVERY mode separation `Δ ≥ 1` and every
misspecified weight `w ∈ (1/2, 1)`, the probability mass on `(0, ∞)` differs by
at least `(w - 1/2) · 2 φ(1) > 0` (independent of `Δ`), so `p_Δ ≠ q_Δ`. -/
@[trust_claim] theorem gaussMix_ioi_gap {Δ w : Carrier}
    (hΔ : le one Δ) (hwHalf : lt (half one) w) (hw1 : lt w one) :
    le (mul (sub w (half one)) (mul (selection.ofRat 2) (Gaussian.density zero one one).toReal))
       (sub (ENNReal.toReal (gaussMixMeasure Δ (half one) (Ioi zero)))
            (ENNReal.toReal (gaussMixMeasure Δ w (Ioi zero)))) ∧
    gaussMixMeasure Δ w ≠ gaussMixMeasure Δ (half one) := by
  have hw0 : lt zero w := lt_trans (half_positive one_positive) hwHalf
  have hHalf0 : lt zero (half one) := half_positive one_positive
  have hHalf1 : lt (half one) one := by have := add_half one; real_grind
  have mixIoi : ∀ v, lt zero v → lt v one →
      ENNReal.toReal (gaussMixMeasure Δ v (Ioi zero)) =
        add (mul v (ENNReal.toReal (Gaussian.law (neg Δ) one (Ioi zero))))
            (mul (sub one v) (ENNReal.toReal (Gaussian.law Δ one (Ioi zero)))) := by
    intro v hv0 hv1
    unfold gaussMixMeasure
    rw [Measure.withDensity_apply _ _ (measurable_ioi zero)]
    have eqSum : (fun x => ENNReal.ofReal (gaussMixDensity Δ v x)) =
        fun x => ENNReal.add
          (ENNReal.mul (ENNReal.ofReal v) (ENNReal.finite (Gaussian.density (neg Δ) one x)))
          (ENNReal.mul (ENNReal.ofReal (sub one v)) (ENNReal.finite (Gaussian.density Δ one x))) := by
      funext x
      unfold gaussMixDensity
      rw [ENNReal.ofReal_add (mul_nonnegative (le_of_lt hv0) (nnreal_nonneg (Gaussian.density (neg Δ) one x)))
            (mul_nonnegative (le_of_lt (sub_positive_iff.mpr hv1)) (nnreal_nonneg (Gaussian.density Δ one x))),
        ofReal_mul (le_of_lt hv0) (nnreal_nonneg (Gaussian.density (neg Δ) one x)),
        ofReal_mul (le_of_lt (sub_positive_iff.mpr hv1)) (nnreal_nonneg (Gaussian.density Δ one x)),
        ennreal_ofReal_nnreal (Gaussian.density (neg Δ) one x),
        ennreal_ofReal_nnreal (Gaussian.density Δ one x)]
    rw [eqSum, lintegral_add _
      ((Gaussian.density_measurable_slice (neg Δ) one).const_mul _)
      ((Gaussian.density_measurable_slice Δ one).const_mul _),
      lintegral_smul _ _ (Gaussian.density_measurable_slice (neg Δ) one),
      lintegral_smul _ _ (Gaussian.density_measurable_slice Δ one),
      ← Gaussian.law_apply (neg Δ) one one_positive (measurable_ioi zero),
      ← Gaussian.law_apply Δ one one_positive (measurable_ioi zero)]
    have finL : ENNReal.Finite (Gaussian.law (neg Δ) one (Ioi zero)) :=
      (Gaussian.law_isProbability (neg Δ) one).to_finite.apply _
    have finR : ENNReal.Finite (Gaussian.law Δ one (Ioi zero)) :=
      (Gaussian.law_isProbability Δ one).to_finite.apply _
    rcases ENNReal.exists_finite_of_finite finL with ⟨aL, haL⟩
    rcases ENNReal.exists_finite_of_finite finR with ⟨aR, haR⟩
    rw [haL, haR, ENNReal.ofReal_of_nonnegative (le_of_lt hv0),
      ENNReal.ofReal_of_nonnegative (le_of_lt (sub_positive_iff.mpr hv1))]
    rfl
  have diffEq : sub (ENNReal.toReal (gaussMixMeasure Δ (half one) (Ioi zero)))
        (ENNReal.toReal (gaussMixMeasure Δ w (Ioi zero))) =
      mul (sub w (half one))
        (sub (ENNReal.toReal (Gaussian.law Δ one (Ioi zero)))
             (ENNReal.toReal (Gaussian.law (neg Δ) one (Ioi zero)))) := by
    rw [mixIoi (half one) hHalf0 hHalf1, mixIoi w hw0 hw1]
    real_grind
  have shiftEq : ∀ μ : Carrier,
      Gaussian.law μ one (Ioi zero) =
        lintegral (volume.restrict (Ioi (neg μ))) (fun u => ENNReal.finite (Gaussian.density zero one u)) := by
    intro μ
    rw [Gaussian.law_apply μ one one_positive (measurable_ioi zero),
      ← lintegral_indicator volume _ (measurable_ioi zero),
      ← lintegral_indicator volume _ (measurable_ioi (neg μ))]
    have hTr := lintegral_volume_translate (neg μ)
      ((Gaussian.density_measurable_slice zero one).indicator (measurable_ioi (neg μ)))
    rw [← hTr]
    refine lintegral_congr volume fun x => ?_
    classical
    have memIff : Ioi zero x ↔ Ioi (neg μ) (add (neg μ) x) := by
      show lt zero x ↔ lt (neg μ) (add (neg μ) x)
      constructor <;> (intro h; real_grind)
    have densEq : Gaussian.density μ one x = Gaussian.density zero one (add (neg μ) x) := by
      apply NNReal.ext
      rw [Gaussian.density_toReal, Gaussian.density_toReal]
      have eqSub : sub (add (neg μ) x) zero = sub x μ := by real_grind
      rw [eqSub]
    by_cases hx : Ioi zero x
    · rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem (memIff.mp hx), densEq]
    · rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem (fun h => hx (memIff.mpr h))]
  have ΔPos : lt zero Δ := lt_of_lt_of_le one_positive hΔ
  have splitMass : Gaussian.law Δ one (Ioi zero) =
      ENNReal.add (lintegral (volume.restrict (Ioc (neg Δ) Δ))
          (fun u => ENNReal.finite (Gaussian.density zero one u)))
        (Gaussian.law (neg Δ) one (Ioi zero)) := by
    rw [shiftEq Δ, shiftEq (neg Δ), neg_neg,
      ← lintegral_indicator volume _ (measurable_ioi (neg Δ)),
      ← lintegral_indicator volume _ (measurable_ioc (neg Δ) Δ),
      ← lintegral_indicator volume _ (measurable_ioi Δ),
      ← lintegral_add volume
        ((Gaussian.density_measurable_slice zero one).indicator (measurable_ioc (neg Δ) Δ))
        ((Gaussian.density_measurable_slice zero one).indicator (measurable_ioi Δ))]
    refine lintegral_congr volume fun u => ?_
    classical
    by_cases hGt : Ioi (neg Δ) u
    · by_cases hLe : le u Δ
      · have inIoc : Ioc (neg Δ) Δ u := ⟨hGt, hLe⟩
        have notIoi : ¬ Ioi Δ u := fun h => h.2 hLe
        rw [ennrealIndicator_of_mem hGt, ennrealIndicator_of_mem inIoc,
          ennrealIndicator_of_not_mem notIoi, ENNReal.add_zero]
      · have inIoi : Ioi Δ u := lt_of_not_le hLe
        have notIoc : ¬ Ioc (neg Δ) Δ u := fun h => hLe h.2
        rw [ennrealIndicator_of_mem hGt, ennrealIndicator_of_not_mem notIoc,
          ennrealIndicator_of_mem inIoi, ENNReal.zero_add]
    · have notIoc : ¬ Ioc (neg Δ) Δ u := fun h => hGt h.1
      have notIoi : ¬ Ioi Δ u := fun h => hGt (lt_trans (by show lt (neg Δ) Δ; real_grind) h)
      rw [ennrealIndicator_of_not_mem hGt, ennrealIndicator_of_not_mem notIoc,
        ennrealIndicator_of_not_mem notIoi, ENNReal.add_zero]
  have finR : ENNReal.Finite (Gaussian.law Δ one (Ioi zero)) :=
    (Gaussian.law_isProbability Δ one).to_finite.apply _
  have finL : ENNReal.Finite (Gaussian.law (neg Δ) one (Ioi zero)) :=
    (Gaussian.law_isProbability (neg Δ) one).to_finite.apply _
  have finMid : ENNReal.Finite (lintegral (volume.restrict (Ioc (neg Δ) Δ))
      (fun u => ENNReal.finite (Gaussian.density zero one u))) := by
    refine ENNReal.finite_of_le ?_ finR
    rw [splitMass]
    have hAdd := ENNReal.add_le_add_left (ENNReal.zero_le (Gaussian.law (neg Δ) one (Ioi zero)))
      (lintegral (volume.restrict (Ioc (neg Δ) Δ)) (fun u => ENNReal.finite (Gaussian.density zero one u)))
    rwa [ENNReal.add_zero] at hAdd
  have diffMid : sub (ENNReal.toReal (Gaussian.law Δ one (Ioi zero)))
        (ENNReal.toReal (Gaussian.law (neg Δ) one (Ioi zero))) =
      ENNReal.toReal (lintegral (volume.restrict (Ioc (neg Δ) Δ))
        (fun u => ENNReal.finite (Gaussian.density zero one u))) := by
    rcases ENNReal.exists_finite_of_finite finMid with ⟨mMid, hmMid⟩
    rcases ENNReal.exists_finite_of_finite finL with ⟨mL, hmL⟩
    rw [splitMass, hmMid, hmL]
    change sub (add mMid.toReal mL.toReal) mL.toReal = mMid.toReal
    real_grind
  have midLower : ENNReal.le
      (ENNReal.mul (ENNReal.finite (Gaussian.density zero one one)) (ENNReal.ofReal (selection.ofRat 2)))
      (lintegral (volume.restrict (Ioc (neg Δ) Δ))
        (fun u => ENNReal.finite (Gaussian.density zero one u))) := by
    have subSet : ENNReal.le
        (lintegral (volume.restrict (Ioc (neg one) one))
          (fun u => ENNReal.finite (Gaussian.density zero one u)))
        (lintegral (volume.restrict (Ioc (neg Δ) Δ))
          (fun u => ENNReal.finite (Gaussian.density zero one u))) := by
      rw [← lintegral_indicator volume _ (measurable_ioc (neg one) one),
        ← lintegral_indicator volume _ (measurable_ioc (neg Δ) Δ)]
      refine lintegral_mono volume fun u => ?_
      classical
      by_cases hu : Ioc (neg one) one u
      · have huΔ : Ioc (neg Δ) Δ u := ⟨lt_of_le_of_lt (neg_le_neg_iff.mpr hΔ) hu.1, le_trans hu.2 hΔ⟩
        rw [ennrealIndicator_of_mem hu, ennrealIndicator_of_mem huΔ]
        exact ENNReal.le_refl _
      · rw [ennrealIndicator_of_not_mem hu]; exact ENNReal.zero_le _
    refine ENNReal.le_trans ?_ subSet
    have ptGe : ∀ u, Ioc (neg one) one u →
        ENNReal.le (ENNReal.finite (Gaussian.density zero one one))
          (ENNReal.finite (Gaussian.density zero one u)) := by
      intro u hu
      rw [← ennreal_ofReal_nnreal (Gaussian.density zero one one),
        ← ennreal_ofReal_nnreal (Gaussian.density zero one u)]
      apply ENNReal.ofReal_monotone
      rw [Gaussian.density_toReal, Gaussian.density_toReal]
      have normPos : lt zero (Gaussian.normalizer one).toReal :=
        Gaussian.normalizer_positive one one_positive
      apply div_le_div_right normPos
      apply exp_monotone
      apply neg_le_neg_iff.mpr
      apply div_le_div_right (mul_positive ofRat_two_positive one_positive)
      rw [sub_zero, sub_zero, mul_one]
      have absLe1 : le (abs u) one := abs_le.mpr ⟨le_of_lt hu.1, hu.2⟩
      have sqEq : mul u u = mul (abs u) (abs u) := by
        rcases le_total zero u with h | h
        · rw [abs_of_nonnegative h]
        · rw [abs_of_nonpositive h, neg_mul_neg]
      rw [sqEq]
      have s1 := mul_le_mul_nonnegative_right absLe1 (abs_nonnegative u)
      have s2 : le (mul one (abs u)) one := by rw [one_mul]; exact absLe1
      exact le_trans s1 s2
    have hLow := @lintegral_mono_ae _ borel (volume.restrict (Ioc (neg one) one))
      (fun _ => ENNReal.finite (Gaussian.density zero one one))
      (fun u => ENNReal.finite (Gaussian.density zero one u))
      ((volume.ae_restrict_mem (measurable_ioc (neg one) one)).mono ptGe)
    rw [lintegral_const, Measure.restrict_apply_univ, volume_ioc] at hLow
    have h2 : sub one (neg one) = selection.ofRat 2 := by
      have eq2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      rw [eq2]; real_grind
    rwa [h2] at hLow
  have midLowerReal : le (mul (selection.ofRat 2) (Gaussian.density zero one one).toReal)
      (ENNReal.toReal (lintegral (volume.restrict (Ioc (neg Δ) Δ))
        (fun u => ENNReal.finite (Gaussian.density zero one u)))) := by
    have hToReal := (ENNReal.toReal_le_toReal_iff (ENNReal.finite_of_le midLower finMid) finMid).mpr midLower
    have lhsEq : ENNReal.toReal (ENNReal.mul (ENNReal.finite (Gaussian.density zero one one))
        (ENNReal.ofReal (selection.ofRat 2))) =
        mul (selection.ofRat 2) (Gaussian.density zero one one).toReal := by
      rw [ENNReal.ofReal_of_nonnegative (le_of_lt ofRat_two_positive)]
      change mul (Gaussian.density zero one one).toReal (selection.ofRat 2) = _
      exact mul_comm _ _
    rwa [lhsEq] at hToReal
  have gapBound : le (mul (sub w (half one)) (mul (selection.ofRat 2) (Gaussian.density zero one one).toReal))
      (sub (ENNReal.toReal (gaussMixMeasure Δ (half one) (Ioi zero)))
           (ENNReal.toReal (gaussMixMeasure Δ w (Ioi zero)))) := by
    rw [diffEq, diffMid]
    exact mul_le_mul_nonnegative_left midLowerReal (le_of_lt (sub_positive_iff.mpr hwHalf))
  refine ⟨gapBound, fun eqM => ?_⟩
  have gapPos : lt zero (mul (sub w (half one)) (mul (selection.ofRat 2) (Gaussian.density zero one one).toReal)) :=
    mul_positive (sub_positive_iff.mpr hwHalf)
      (mul_positive ofRat_two_positive (Gaussian.density_positive zero one one_positive one))
  have subZero : sub (ENNReal.toReal (gaussMixMeasure Δ (half one) (Ioi zero)))
      (ENNReal.toReal (gaussMixMeasure Δ w (Ioi zero))) = zero := by
    rw [eqM, sub_self]
  rw [subZero] at gapBound
  exact gapPos.2 gapBound

/-- Exact AM-GM pointwise exponential decay bound on the score difference of
globally positive symmetric Gaussian mixtures:
`|ρ_{Δ, w}(x) (s_{Δ, 1/2}(x) - s_{Δ, w}(x))| ≤ |2w - 1| · Δ · exp(-Δ² / 2) · φ(x)`. -/
@[trust_claim] theorem gaussMix_weighted_score_diff_le {Δ w : Carrier}
    (hΔ : lt zero Δ) (hw0 : lt zero w) (hw1 : lt w one) (x : Carrier) :
    le (abs (mul (gaussMixDensity Δ w x) (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))))
       (mul (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ))))))
            (Gaussian.density zero one x).toReal) := by
  let a := (Gaussian.density (neg Δ) one x).toReal
  let b := (Gaussian.density Δ one x).toReal
  let φ0 := (Gaussian.density zero one x).toReal
  have aPos : lt zero a := Gaussian.density_positive (neg Δ) one one_positive x
  have bPos : lt zero b := Gaussian.density_positive Δ one one_positive x
  have φ0Pos : lt zero φ0 := Gaussian.density_positive zero one one_positive x
  have abPos : lt zero (add a b) := by real_grind
  have abNe : add a b ≠ zero := nonzero_of_positive abPos
  have qPos : lt zero (gaussMixDensity Δ w x) := gaussMixDensity_pos Δ hw0 hw1 x
  have qNe : gaussMixDensity Δ w x ≠ zero := nonzero_of_positive qPos
  have hHalf0 : lt zero (half one) := half_positive one_positive
  have hHalf1 : lt (half one) one := by have := add_half one; real_grind
  have pPos : lt zero (gaussMixDensity Δ (half one) x) := gaussMixDensity_pos Δ hHalf0 hHalf1 x
  have pNe : gaussMixDensity Δ (half one) x ≠ zero := nonzero_of_positive pPos
  have h2 : selection.ofRat 2 = add one one := by
    rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have h4 : selection.ofRat 4 = mul (selection.ofRat 2) (selection.ofRat 2) := by
    rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
  have exactAlg : mul (gaussMixDensity Δ w x) (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) =
      div (mul (mul (sub (mul (selection.ofRat 2) w) one) Δ) (mul (selection.ofRat 2) (mul a b)))
          (add a b) := by
    unfold gaussMixScore scoreOfDensity1D
    rw [mul_sub, mul_div_cancel _ qNe]
    have pEq : gaussMixDensity Δ (half one) x = mul (half one) (add a b) := by
      show add (mul (half one) a) (mul (sub one (half one)) b) = mul (half one) (add a b)
      have hSub : sub one (half one) = half one := by have := add_half one; real_grind
      rw [hSub]; real_grind
    have pDerivEq : gaussMixDensityDeriv Δ (half one) x =
        mul (half one) (add (neg (mul a (add x Δ))) (neg (mul b (sub x Δ)))) := by
      show add (mul (half one) (neg (mul a (add x Δ)))) (mul (sub one (half one)) (neg (mul b (sub x Δ)))) = _
      have hSub : sub one (half one) = half one := by have := add_half one; real_grind
      rw [hSub]; real_grind
    have sPEq : div (gaussMixDensityDeriv Δ (half one) x) (gaussMixDensity Δ (half one) x) =
        div (add (neg (mul a (add x Δ))) (neg (mul b (sub x Δ)))) (add a b) := by
      rw [pEq, pDerivEq]
      exact scoreOfDensity1D_scale_invariant (pTilde := fun _ => add a b)
        (pTilde' := fun _ => add (neg (mul a (add x Δ))) (neg (mul b (sub x Δ))))
        (x := zero) hHalf0
    rw [sPEq]
    apply mul_right_cancel_of_nonzero abNe
    rw [div_mul_cancel _ abNe, sub_mul, mul_assoc, div_mul_cancel _ abNe]
    show sub (mul (add (mul w a) (mul (sub one w) b)) (add (neg (mul a (add x Δ))) (neg (mul b (sub x Δ)))))
        (mul (add (mul w (neg (mul a (add x Δ)))) (mul (sub one w) (neg (mul b (sub x Δ))))) (add a b)) = _
    rw [h2]
    real_grind
  have prodEq : mul a b = mul (exp (neg (mul Δ Δ))) (mul φ0 φ0) := by
    unfold a b φ0
    rw [Gaussian.density_toReal, Gaussian.density_toReal, Gaussian.density_toReal]
    have expMul : mul (exp (neg (div (mul (sub x (neg Δ)) (sub x (neg Δ))) (mul (selection.ofRat 2) one))))
        (exp (neg (div (mul (sub x Δ) (sub x Δ)) (mul (selection.ofRat 2) one)))) =
        mul (exp (neg (mul Δ Δ)))
          (mul (exp (neg (div (mul (sub x zero) (sub x zero)) (mul (selection.ofRat 2) one))))
               (exp (neg (div (mul (sub x zero) (sub x zero)) (mul (selection.ofRat 2) one))))) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      have twoNe : selection.ofRat 2 ≠ zero := nonzero_of_positive ofRat_two_positive
      apply mul_right_cancel_of_nonzero twoNe
      simp only [mul_one, sub_zero, add_mul, neg_mul, div_mul_cancel _ twoNe]
      rw [h2]
      real_grind
    rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
    calc
      mul (mul (exp (neg (div (mul (sub x (neg Δ)) (sub x (neg Δ))) (mul (selection.ofRat 2) one))))
            (inverse (Gaussian.normalizer one).toReal))
          (mul (exp (neg (div (mul (sub x Δ) (sub x Δ)) (mul (selection.ofRat 2) one))))
            (inverse (Gaussian.normalizer one).toReal))
          = mul (mul (exp (neg (div (mul (sub x (neg Δ)) (sub x (neg Δ))) (mul (selection.ofRat 2) one))))
                (exp (neg (div (mul (sub x Δ) (sub x Δ)) (mul (selection.ofRat 2) one)))))
              (mul (inverse (Gaussian.normalizer one).toReal) (inverse (Gaussian.normalizer one).toReal)) := by real_grind
      _ = mul (mul (exp (neg (mul Δ Δ)))
              (mul (exp (neg (div (mul (sub x zero) (sub x zero)) (mul (selection.ofRat 2) one))))
                   (exp (neg (div (mul (sub x zero) (sub x zero)) (mul (selection.ofRat 2) one))))))
            (mul (inverse (Gaussian.normalizer one).toReal) (inverse (Gaussian.normalizer one).toReal)) := by rw [expMul]
      _ = _ := by real_grind
  let r := mul (exp (neg (half (mul Δ Δ)))) φ0
  have rPos : lt zero r := mul_positive (exp_positive _) φ0Pos
  have rSq : mul r r = mul a b := by
    rw [prodEq]
    unfold r
    have hExp : mul (exp (neg (half (mul Δ Δ)))) (exp (neg (half (mul Δ Δ)))) = exp (neg (mul Δ Δ)) := by
      rw [← exp_add]
      congr 1
      have hh := add_half (mul Δ Δ)
      real_grind
    calc
      mul (mul (exp (neg (half (mul Δ Δ)))) φ0) (mul (exp (neg (half (mul Δ Δ)))) φ0)
          = mul (mul (exp (neg (half (mul Δ Δ)))) (exp (neg (half (mul Δ Δ))))) (mul φ0 φ0) := by real_grind
      _ = mul (exp (neg (mul Δ Δ))) (mul φ0 φ0) := by rw [hExp]
  have amgm : le (mul (selection.ofRat 2) r) (add a b) := by
    have sqGe : le (mul (mul (selection.ofRat 2) r) (mul (selection.ofRat 2) r))
        (mul (add a b) (add a b)) := by
      have expand : sub (mul (add a b) (add a b)) (mul (mul (selection.ofRat 2) r) (mul (selection.ofRat 2) r)) =
          mul (sub a b) (sub a b) := by
        have eq4r : mul (mul (selection.ofRat 2) r) (mul (selection.ofRat 2) r) = mul (selection.ofRat 4) (mul a b) := by
          rw [← rSq, h4]; real_grind
        rw [eq4r, h4, h2]; real_grind
      have nonnegDiff : le zero (sub (mul (add a b) (add a b))
          (mul (mul (selection.ofRat 2) r) (mul (selection.ofRat 2) r))) := by
        rw [expand]; exact mul_self_nonnegative (sub a b)
      real_grind
    have sumPos : lt zero (add (add a b) (mul (selection.ofRat 2) r)) := by
      have twoRPos := mul_positive ofRat_two_positive rPos
      real_grind
    have facNonneg : le zero (mul (sub (add a b) (mul (selection.ofRat 2) r))
        (add (add a b) (mul (selection.ofRat 2) r))) := by
      have eqSq : mul (sub (add a b) (mul (selection.ofRat 2) r))
          (add (add a b) (mul (selection.ofRat 2) r)) =
          sub (mul (add a b) (add a b)) (mul (mul (selection.ofRat 2) r) (mul (selection.ofRat 2) r)) := by real_grind
      rw [eqSq]; exact sub_nonnegative sqGe
    have diffNonneg : le zero (sub (add a b) (mul (selection.ofRat 2) r)) := by
      have scaled := mul_le_mul_nonnegative_right facNonneg (le_of_lt (inverse_of_positive_positive sumPos))
      rw [zero_mul, mul_assoc, mul_inverse_cancel (nonzero_of_positive sumPos), mul_one] at scaled
      exact scaled
    real_grind
  have ratioLe : le (div (mul (selection.ofRat 2) (mul a b)) (add a b)) r := by
    have hMul := mul_le_mul_nonnegative_left amgm (le_of_lt rPos)
    have lhsEq : mul r (mul (selection.ofRat 2) r) = mul (selection.ofRat 2) (mul a b) := by
      rw [← rSq]; real_grind
    rw [lhsEq] at hMul
    have divided := div_le_div_right abPos hMul
    have rhsDiv : div (mul r (add a b)) (add a b) = r := by
      rw [div_eq_mul_inverse, mul_assoc, mul_inverse_cancel abNe, mul_one]
    rwa [rhsDiv] at divided
  rw [exactAlg, abs_div, abs_of_nonnegative (le_of_lt abPos),
    abs_mul, abs_mul, abs_of_nonnegative (le_of_lt hΔ),
    abs_of_nonnegative (mul_nonnegative (le_of_lt ofRat_two_positive) (mul_nonnegative (le_of_lt aPos) (le_of_lt bPos))),
    div_eq_mul_inverse, mul_assoc, ← div_eq_mul_inverse]
  have coeffNonneg : le zero (mul (abs (sub (mul (selection.ofRat 2) w) one)) Δ) :=
    mul_nonnegative (abs_nonnegative _) (le_of_lt hΔ)
  have scaled := mul_le_mul_nonnegative_left ratioLe coeffNonneg
  have rhsEq : mul (mul (abs (sub (mul (selection.ofRat 2) w) one)) Δ) r =
      mul (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ)))))) φ0 := by
    unfold r; real_grind
  rwa [rhsEq] at scaled

/-- Necessity Counterexample 2a (Exponential Stein-Operator Blindness on Globally
Positive Mixtures): for ANY bounded `C¹` test function `φ` (`|φ(x)| ≤ B`),
`|E_{q_Δ}[𝒯_{p_Δ} φ]| ≤ B · |2w - 1| · Δ · exp(-Δ² / 2)`, decaying super-exponentially
in mode separation `Δ` while `p_Δ(Ioi 0) - q_Δ(Ioi 0)` stays uniformly bounded away from `0`. -/
@[trust_claim] theorem gaussMix_stein_exp_decay {Δ w B val : Carrier}
    (hΔ : lt zero Δ) (hw0 : lt zero w) (hw1 : lt w one) (hB : le zero B)
    {φ φ' : Carrier → Carrier}
    (φBound : ∀ x, le (abs (φ x)) B)
    (qSteinZero : HasRealIntegral (gaussMixMeasure Δ w) (steinOp1D (gaussMixScore Δ w) φ φ') zero)
    (pSteinVal : HasRealIntegral (gaussMixMeasure Δ w) (steinOp1D (gaussMixScore Δ (half one)) φ φ') val) :
    le (abs val)
       (mul B (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ))))))) := by
  have diffInt := pSteinVal.sub qSteinZero
  rw [sub_zero] at diffInt
  have scoreDiffInt : HasRealIntegral (gaussMixMeasure Δ w)
      (fun x => mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) (φ x)) val :=
    diffInt.congr fun x => by unfold steinOp1D; real_grind
  let nnDens : Carrier → NNReal := fun x => ⟨gaussMixDensity Δ w x, le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x)⟩
  have nnMeas : ENNRealMeasurable borel (fun x => ENNReal.finite (nnDens x)) := by
    have eqW : (fun x => ENNReal.finite (nnDens x)) = fun x => ENNReal.ofReal (gaussMixDensity Δ w x) :=
      funext fun x => (ENNReal.ofReal_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x))).symm
    rw [eqW]
    exact ofReal_measurable.comp (measurable_add
      (measurable_mul (MeasurableMap.constant borel borel w) (gaussDensity_borel_measurable (neg Δ)))
      (measurable_mul (MeasurableMap.constant borel borel (sub one w)) (gaussDensity_borel_measurable Δ)))
  have eqMeas : gaussMixMeasure Δ w = volume.withDensity (fun x => ENNReal.finite (nnDens x)) := by
    unfold gaussMixMeasure
    congr 1; funext x
    exact ENNReal.ofReal_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x))
  rw [eqMeas] at scoreDiffInt
  have volInt := scoreDiffInt.of_withDensity nnMeas
  obtain ⟨parts, same⟩ := volInt
  have absLe := parts.abs_value_le
  rw [same] at absLe
  let C := mul B (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ))))))
  have CNonneg : le zero C :=
    mul_nonnegative hB (mul_nonnegative (abs_nonnegative _)
      (mul_nonnegative (le_of_lt hΔ) (le_of_lt (exp_positive _))))
  have ptBound : ∀ x, ENNReal.le
      (ENNReal.ofReal (abs (mul (mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) (φ x))
        (nnDens x).toReal)))
      (ENNReal.mul (ENNReal.ofReal C) (ENNReal.finite (Gaussian.density zero one x))) := by
    intro x
    rw [← ennreal_ofReal_nnreal (Gaussian.density zero one x),
      ← ofReal_mul CNonneg (nnreal_nonneg (Gaussian.density zero one x))]
    apply ENNReal.ofReal_monotone
    have rearr : mul (mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) (φ x)) (nnDens x).toReal =
        mul (φ x) (mul (gaussMixDensity Δ w x) (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) := by
      show mul (mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) (φ x)) (gaussMixDensity Δ w x) = _
      real_grind
    rw [rearr, abs_mul]
    have hScore := gaussMix_weighted_score_diff_le hΔ hw0 hw1 x
    have step := le_trans (mul_le_mul_nonnegative_right (φBound x) (abs_nonnegative _))
      (mul_le_mul_nonnegative_left hScore hB)
    have rhsEq : mul B (mul (mul (abs (sub (mul (selection.ofRat 2) w) one))
          (mul Δ (exp (neg (half (mul Δ Δ)))))) (Gaussian.density zero one x).toReal) =
        mul C (Gaussian.density zero one x).toReal := by
      unfold C; real_grind
    rwa [rhsEq] at step
  have intBound := ENNReal.le_trans absLe (lintegral_mono volume ptBound)
  rw [lintegral_smul volume (ENNReal.ofReal C) (Gaussian.density_measurable_slice zero one),
    Gaussian.density_integral zero one one_positive, ENNReal.mul_one] at intBound
  have toRealBound := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) (ENNReal.ofReal_finite C)).mpr intBound
  rwa [ENNReal.toReal_ofReal (abs_nonnegative val), ENNReal.toReal_ofReal CNonneg] at toRealBound

/-- Necessity Counterexample 2b (Quadratic-Exponential KSD² Blindness on Globally
Positive Mixtures): for ANY `M`-bounded `DiffKernel 1` `K` (`|K.k x y| ≤ M`) and
any `ksdVal` equal to the score-difference KSD² integral on `q_Δ = lift1D (gaussMixMeasure Δ w)`,
`|KSD²(q_Δ, p_Δ)| ≤ M · (2w - 1)² · Δ² · exp(-Δ²)`. -/
@[trust_claim] theorem gaussMix_ksd_exp_decay {Δ w M ksdVal : Carrier}
    (hΔ : lt zero Δ) (hw0 : lt zero w) (hw1 : lt w one) (hM : le zero M)
    {K : DiffKernel 1} (kBound : ∀ x y, le (abs (K.k x y)) M)
    (diffIntegral : HasRealIntegral
      (Measure.prod (lift1D (gaussMixMeasure Δ w)) (lift1D (gaussMixMeasure Δ w))
        (Measure.SFinite.ofFinite ((gaussMixMeasure_isProbability Δ hw0 hw1).map
          vec1 (Space.pi_measurable fun _ => MeasurableMap.identity borel)).to_finite))
      (fun xy => mul (FiniteVector.dotVector
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) (xy.1 0)) (fun _ : Fin 1 => gaussMixScore Δ w (xy.1 0)))
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) (xy.2 0)) (fun _ : Fin 1 => gaussMixScore Δ w (xy.2 0))))
        (K.k xy.1 xy.2)) ksdVal) :
    le (abs ksdVal)
       (mul M (mul (mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one))
         (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))))) := by
  let q1 := gaussMixMeasure Δ w
  have q1Prob : Measure.IsProbability q1 := gaussMixMeasure_isProbability Δ hw0 hw1
  let q1SF := Measure.SFinite.ofFinite q1Prob.to_finite
  have vec1Meas : MeasurableMap borel (Space.pi fun _ : Fin 1 => borel) vec1 :=
    Space.pi_measurable fun _ => MeasurableMap.identity borel
  have prodLift : Measure.prod (lift1D q1) (lift1D q1)
        (Measure.SFinite.ofFinite (q1Prob.map vec1 vec1Meas).to_finite) =
      (Measure.prod q1 q1 q1SF).map (fun p => (vec1 p.1, vec1 p.2))
        (Space.product_map vec1Meas vec1Meas) := by
    rw [Measure.prod_map q1 q1 q1SF vec1 vec1 vec1Meas vec1Meas]
    exact Measure.prod_congr_right (lift1D q1) _ _ rfl
  rw [prodLift] at diffIntegral
  have pulled := hasRealIntegral_of_map (Measure.prod q1 q1 q1SF) _ _ diffIntegral
  obtain ⟨parts, same⟩ := pulled
  have absLe := parts.abs_value_le
  rw [same] at absLe
  let nnDens : Carrier → NNReal := fun x => ⟨gaussMixDensity Δ w x, le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x)⟩
  have nnMeas : ENNRealMeasurable borel (fun x => ENNReal.finite (nnDens x)) := by
    have eqW : (fun x => ENNReal.finite (nnDens x)) = fun x => ENNReal.ofReal (gaussMixDensity Δ w x) :=
      funext fun x => (ENNReal.ofReal_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x))).symm
    rw [eqW]
    exact ofReal_measurable.comp (measurable_add
      (measurable_mul (MeasurableMap.constant borel borel w) (gaussDensity_borel_measurable (neg Δ)))
      (measurable_mul (MeasurableMap.constant borel borel (sub one w)) (gaussDensity_borel_measurable Δ)))
  have eqQ1 : q1 = volume.withDensity (fun x => ENNReal.finite (nnDens x)) := by
    unfold q1 gaussMixMeasure
    congr 1; funext x
    exact ENNReal.ofReal_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x))
  let α := mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ)))))
  have αNonneg : le zero α :=
    mul_nonnegative (abs_nonnegative _) (mul_nonnegative (le_of_lt hΔ) (le_of_lt (exp_positive _)))
  have αSq : mul α α =
      mul (mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one))
        (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))) := by
    unfold α
    have absSq : mul (abs (sub (mul (selection.ofRat 2) w) one)) (abs (sub (mul (selection.ofRat 2) w) one)) =
        mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one) := by
      rcases le_total zero (sub (mul (selection.ofRat 2) w) one) with h | h
      · rw [abs_of_nonnegative h]
      · rw [abs_of_nonpositive h, neg_mul_neg]
    have expSq : mul (exp (neg (half (mul Δ Δ)))) (exp (neg (half (mul Δ Δ)))) = exp (neg (mul Δ Δ)) := by
      rw [← exp_add]; congr 1; have := add_half (mul Δ Δ); real_grind
    calc
      mul (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ))))))
          (mul (abs (sub (mul (selection.ofRat 2) w) one)) (mul Δ (exp (neg (half (mul Δ Δ))))))
          = mul (mul (abs (sub (mul (selection.ofRat 2) w) one)) (abs (sub (mul (selection.ofRat 2) w) one)))
              (mul (mul Δ Δ) (mul (exp (neg (half (mul Δ Δ)))) (exp (neg (half (mul Δ Δ)))))) := by real_grind
      _ = _ := by rw [absSq, expSq]
  have fMeas : MeasurableMap (Space.product borel borel) borel
      (fun pair => mul (FiniteVector.dotVector
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 pair.1) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 pair.1) 0)))
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 pair.2) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 pair.2) 0))))
        (K.k (vec1 pair.1) (vec1 pair.2))) := parts.measurable
  rw [lintegral_prod q1 q1 q1SF (abs_measurable fMeas)] at absLe
  have innerLe : ∀ x : Carrier, ENNReal.le
      (lintegral q1 (fun y => ENNReal.ofReal (abs (mul (FiniteVector.dotVector
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 x) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 x) 0)))
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 y) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 y) 0))))
        (K.k (vec1 x) (vec1 y))))))
      (ENNReal.ofReal (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α))) := by
    intro x
    have sliceMeas : ENNRealMeasurable borel (fun y => ENNReal.ofReal (abs (mul (FiniteVector.dotVector
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 x) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 x) 0)))
        (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 y) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 y) 0))))
        (K.k (vec1 x) (vec1 y))))) :=
      abs_measurable (MeasurableMap.comp fMeas
        (Space.pair_measurable (MeasurableMap.constant borel borel x) (MeasurableMap.identity borel)))
    rw [eqQ1, lintegral_withDensity volume nnMeas sliceMeas]
    have ptY : ∀ y : Carrier, ENNReal.le
        (ENNReal.mul (ENNReal.finite (nnDens y))
          (ENNReal.ofReal (abs (mul (FiniteVector.dotVector
            (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 x) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 x) 0)))
            (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 y) 0)) (fun _ : Fin 1 => gaussMixScore Δ w ((vec1 y) 0))))
            (K.k (vec1 x) (vec1 y))))))
        (ENNReal.mul
          (ENNReal.ofReal (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α)))
          (ENNReal.finite (Gaussian.density zero one y))) := by
      intro y
      rw [← ennreal_ofReal_nnreal (nnDens y),
        ← ofReal_mul (nnreal_nonneg (nnDens y)) (abs_nonnegative _),
        ← ennreal_ofReal_nnreal (Gaussian.density zero one y),
        ← ofReal_mul (mul_nonnegative hM (mul_nonnegative (abs_nonnegative _) αNonneg))
          (nnreal_nonneg (Gaussian.density zero one y))]
      apply ENNReal.ofReal_monotone
      have dotSimp : FiniteVector.dotVector
          (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 x) 0)) (fun _ => gaussMixScore Δ w ((vec1 x) 0)))
          (subVector (fun _ : Fin 1 => gaussMixScore Δ (half one) ((vec1 y) 0)) (fun _ => gaussMixScore Δ w ((vec1 y) 0))) =
          mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))
              (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y)) := by
        show add zero (mul (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))
            (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y))) = _
        rw [zero_add]
      rw [dotSimp, abs_mul, abs_mul]
      have hY := gaussMix_weighted_score_diff_le hΔ hw0 hw1 y
      have hAbsY : mul (nnDens y).toReal (abs (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y))) =
          abs (mul (gaussMixDensity Δ w y) (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y))) := by
        rw [abs_mul, abs_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 y))]
        rfl
      have rearr : mul (nnDens y).toReal
          (mul (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))
            (abs (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y)))) (abs (K.k (vec1 x) (vec1 y)))) =
          mul (abs (K.k (vec1 x) (vec1 y)))
            (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))
              (mul (nnDens y).toReal (abs (sub (gaussMixScore Δ (half one) y) (gaussMixScore Δ w y))))) := by real_grind
      rw [rearr, hAbsY]
      have s1 := mul_le_mul_nonnegative_left hY (abs_nonnegative (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))
      have s2 := le_trans (mul_le_mul_nonnegative_right (kBound (vec1 x) (vec1 y))
        (mul_nonnegative (abs_nonnegative _) (abs_nonnegative _))) (mul_le_mul_nonnegative_left s1 hM)
      have eqRhs : mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))
            (mul α (Gaussian.density zero one y).toReal)) =
          mul (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α))
            (Gaussian.density zero one y).toReal := by real_grind
      rwa [eqRhs] at s2
    refine ENNReal.le_trans (lintegral_mono volume ptY) ?_
    rw [lintegral_smul volume _ (Gaussian.density_measurable_slice zero one),
      Gaussian.density_integral zero one one_positive, ENNReal.mul_one]
    exact ENNReal.le_refl _
  have outerLe : ENNReal.le (ENNReal.ofReal (abs ksdVal))
      (ENNReal.ofReal (mul M (mul α α))) := by
    refine ENNReal.le_trans absLe (ENNReal.le_trans (lintegral_mono q1 innerLe) ?_)
    have scoreDiffMeas : MeasurableMap borel borel
        (fun x => sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)) := by
      have sMeas : ∀ v, MeasurableMap borel borel (gaussMixScore Δ v) := fun v => by
        unfold gaussMixScore scoreOfDensity1D gaussMixDensityDeriv gaussMixDensity
        exact measurable_div
          (measurable_add
            (measurable_mul (MeasurableMap.constant borel borel v)
              (MeasurableMap.comp neg_measurable (measurable_mul (gaussDensity_borel_measurable (neg Δ))
                (measurable_add (MeasurableMap.identity borel) (MeasurableMap.constant borel borel Δ)))))
            (measurable_mul (MeasurableMap.constant borel borel (sub one v))
              (MeasurableMap.comp neg_measurable (measurable_mul (gaussDensity_borel_measurable Δ)
                (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel Δ))))))
          (measurable_add
            (measurable_mul (MeasurableMap.constant borel borel v) (gaussDensity_borel_measurable (neg Δ)))
            (measurable_mul (MeasurableMap.constant borel borel (sub one v)) (gaussDensity_borel_measurable Δ)))
      exact fun {set} hset => measurable_sub (sMeas (half one)) (sMeas w) hset
    have outerMeas : ENNRealMeasurable borel (fun x =>
        ENNReal.ofReal (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α))) := by
      have eqM : (fun x => ENNReal.ofReal (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α))) =
          fun x => ENNReal.mul (ENNReal.ofReal (mul M α))
            (ENNReal.ofReal (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))) := by
        funext x
        rw [← ofReal_mul (mul_nonnegative hM αNonneg) (abs_nonnegative _)]
        congr 1; real_grind
      rw [eqM]
      exact (abs_measurable scoreDiffMeas).const_mul _
    rw [eqQ1, lintegral_withDensity volume nnMeas outerMeas]
    have ptX : ∀ x : Carrier, ENNReal.le
        (ENNReal.mul (ENNReal.finite (nnDens x))
          (ENNReal.ofReal (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α))))
        (ENNReal.mul (ENNReal.ofReal (mul M (mul α α))) (ENNReal.finite (Gaussian.density zero one x))) := by
      intro x
      rw [← ennreal_ofReal_nnreal (nnDens x),
        ← ofReal_mul (nnreal_nonneg (nnDens x)) (mul_nonnegative hM (mul_nonnegative (abs_nonnegative _) αNonneg)),
        ← ennreal_ofReal_nnreal (Gaussian.density zero one x),
        ← ofReal_mul (mul_nonnegative hM (mul_nonnegative αNonneg αNonneg))
          (nnreal_nonneg (Gaussian.density zero one x))]
      apply ENNReal.ofReal_monotone
      have hX := gaussMix_weighted_score_diff_le hΔ hw0 hw1 x
      have hAbsX : mul (nnDens x).toReal (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) =
          abs (mul (gaussMixDensity Δ w x) (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) := by
        rw [abs_mul, abs_of_nonnegative (le_of_lt (gaussMixDensity_pos Δ hw0 hw1 x))]
        rfl
      have rearr : mul (nnDens x).toReal
          (mul M (mul (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x))) α)) =
          mul (mul M α) (mul (nnDens x).toReal (abs (sub (gaussMixScore Δ (half one) x) (gaussMixScore Δ w x)))) := by
        real_grind
      rw [rearr, hAbsX]
      have scaled := mul_le_mul_nonnegative_left hX (mul_nonnegative hM αNonneg)
      have eqRhs : mul (mul M α) (mul α (Gaussian.density zero one x).toReal) =
          mul (mul M (mul α α)) (Gaussian.density zero one x).toReal := by real_grind
      rwa [eqRhs] at scaled
    refine ENNReal.le_trans (lintegral_mono volume ptX) ?_
    rw [lintegral_smul volume _ (Gaussian.density_measurable_slice zero one),
      Gaussian.density_integral zero one one_positive, ENNReal.mul_one]
    exact ENNReal.le_refl _
  rw [αSq] at outerLe
  have toRealLe := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) (ENNReal.ofReal_finite _)).mpr outerLe
  have rhsNonneg : le zero (mul M (mul (mul (sub (mul (selection.ofRat 2) w) one)
      (sub (mul (selection.ofRat 2) w) one)) (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))))) :=
    mul_nonnegative hM (mul_nonnegative (mul_self_nonnegative _)
      (mul_nonnegative (mul_self_nonnegative Δ) (le_of_lt (exp_positive _))))
  rwa [ENNReal.toReal_ofReal (abs_nonnegative ksdVal), ENNReal.toReal_ofReal rhsNonneg] at toRealLe

/-- Quantitative vanishing corollary: for EVERY tolerance `ε > 0`, kernel bound `M ≥ 0`,
and misspecified weight `w ∈ (1/2, 1)`, there exists a separation threshold `Δ₀ ≥ 1`
such that for ALL `Δ ≥ Δ₀`, the globally positive Gaussian mixtures `p_Δ` and `q_Δ`
remain macroscopically separated (`p_Δ ≠ q_Δ` with half-line gap `≥ (w - 1/2) · 2 φ(1) > 0`)
while the KSD² upper bound drops strictly below `ε`. -/
@[trust_claim] theorem gaussMix_ksd_bound_arbitrarily_small {M w ε : Carrier}
    (hM : le zero M) (hwHalf : lt (half one) w) (hw1 : lt w one) (hε : lt zero ε) :
    ∃ Δ₀ : Carrier, le one Δ₀ ∧ ∀ Δ : Carrier, le Δ₀ Δ →
      gaussMixMeasure Δ w ≠ gaussMixMeasure Δ (half one) ∧
      lt (mul M (mul (mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one))
        (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))))) ε := by
  let coeff := mul M (mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one))
  have coeffNonneg : le zero coeff := mul_nonnegative hM (mul_self_nonnegative _)
  let Δ₀ := add one (div (mul (selection.ofRat 4) coeff) ε)
  have fourPos : lt zero (selection.ofRat 4) := ofRat_pos (by decide +kernel)
  have Δ₀Ge1 : le one Δ₀ := by
    have qNonneg : le zero (div (mul (selection.ofRat 4) coeff) ε) :=
      div_nonnegative (mul_nonnegative (le_of_lt fourPos) coeffNonneg) (le_of_lt hε)
    unfold Δ₀; real_grind
  refine ⟨Δ₀, Δ₀Ge1, fun Δ hΔ => ?_⟩
  have ΔGe1 : le one Δ := le_trans Δ₀Ge1 hΔ
  have ΔPos : lt zero Δ := lt_of_lt_of_le one_positive ΔGe1
  refine ⟨(gaussMix_ioi_gap ΔGe1 hwHalf hw1).2, ?_⟩
  have expBound : le (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))) (div (selection.ofRat 4) (mul Δ Δ)) := by
    let u := half (mul Δ Δ)
    have uPos : lt zero u := half_positive (mul_positive ΔPos ΔPos)
    have tang : le u (exp u) := by have t := exp_tangent u; have := one_positive; real_grind
    have uExpLe1 : le (mul u (exp (neg u))) one := by
      have s := mul_le_mul_nonnegative_right tang (le_of_lt (exp_positive (neg u)))
      rwa [← exp_add, add_neg, exp_zero] at s
    have expLeInv : le (exp (neg u)) (inverse u) := by
      have s := mul_le_mul_nonnegative_left uExpLe1 (le_of_lt (inverse_of_positive_positive uPos))
      rwa [mul_one, ← mul_assoc, inverse_mul_cancel (nonzero_of_positive uPos), one_mul] at s
    have hProd := mul_le_mul_nonnegative_right (le_trans (mul_le_mul_nonnegative_left expLeInv (le_of_lt uPos))
      (by rw [mul_inverse_cancel (nonzero_of_positive uPos)]; exact le_refl one)) (le_of_lt (exp_positive (neg u)))
    have step1 : le (mul u (mul (exp (neg u)) (exp (neg u)))) (inverse u) := by
      have s1 := mul_le_mul_nonnegative_right uExpLe1 (le_of_lt (exp_positive (neg u)))
      rw [one_mul, mul_assoc] at s1
      exact le_trans s1 expLeInv
    have expSq : mul (exp (neg u)) (exp (neg u)) = exp (neg (mul Δ Δ)) := by
      rw [← exp_add]; congr 1; unfold u; have := add_half (mul Δ Δ); real_grind
    rw [expSq] at step1
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h4 : selection.ofRat 4 = mul (selection.ofRat 2) (selection.ofRat 2) := by
      rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
    have twoU : mul (selection.ofRat 2) u = mul Δ Δ := by
      unfold u; have := add_half (mul Δ Δ); rw [h2]; real_grind
    have invU : inverse u = div (selection.ofRat 2) (mul Δ Δ) := by
      apply mul_right_cancel_of_nonzero (nonzero_of_positive (mul_positive ΔPos ΔPos))
      rw [div_mul_cancel _ (nonzero_of_positive (mul_positive ΔPos ΔPos)), ← twoU,
        mul_comm (selection.ofRat 2), ← mul_assoc, inverse_mul_cancel (nonzero_of_positive uPos), one_mul]
    have scaled := mul_le_mul_nonnegative_left step1 (le_of_lt ofRat_two_positive)
    rw [← mul_assoc, twoU, invU] at scaled
    have eq4 : mul (selection.ofRat 2) (div (selection.ofRat 2) (mul Δ Δ)) = div (selection.ofRat 4) (mul Δ Δ) := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse, ← mul_assoc, h4]
    rwa [eq4] at scaled
  have stepA : le (mul coeff (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))))
      (div (mul (selection.ofRat 4) coeff) (mul Δ Δ)) := by
    have s := mul_le_mul_nonnegative_left expBound coeffNonneg
    have eqR : mul coeff (div (selection.ofRat 4) (mul Δ Δ)) = div (mul (selection.ofRat 4) coeff) (mul Δ Δ) := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse]; real_grind
    rwa [eqR] at s
  have ΔSqGeΔ : le Δ (mul Δ Δ) := by
    have s := mul_le_mul_nonnegative_right ΔGe1 (le_of_lt ΔPos)
    rwa [one_mul] at s
  have ΔGtRatio : lt (div (mul (selection.ofRat 4) coeff) ε) (mul Δ Δ) := by
    have h1 : lt (div (mul (selection.ofRat 4) coeff) ε) Δ₀ := by
      unfold Δ₀; have := one_positive; real_grind
    exact lt_of_lt_of_le h1 (le_trans hΔ ΔSqGeΔ)
  have stepB : lt (div (mul (selection.ofRat 4) coeff) (mul Δ Δ)) ε := by
    have m1 := mul_lt_mul_positive_left ΔGtRatio hε
    rw [mul_comm ε, div_mul_cancel _ (nonzero_of_positive hε)] at m1
    have m2 := mul_lt_mul_positive_right m1 (inverse_of_positive_positive (mul_positive ΔPos ΔPos))
    rwa [← div_eq_mul_inverse, mul_assoc, mul_inverse_cancel (nonzero_of_positive (mul_positive ΔPos ΔPos)),
      mul_one] at m2
  have lhsEq : mul M (mul (mul (sub (mul (selection.ofRat 2) w) one) (sub (mul (selection.ofRat 2) w) one))
        (mul (mul Δ Δ) (exp (neg (mul Δ Δ))))) =
      mul coeff (mul (mul Δ Δ) (exp (neg (mul Δ Δ)))) := by
    unfold coeff; real_grind
  rw [lhsEq]
  exact lt_of_le_of_lt stepA stepB

end

end Probability.Inference.Necessity.Stein
