module

public import RePPL.Execution.Error.FloatInstructionLaws
public import RePPL.Ch.Carrier.Base
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.ValueRelations

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Domain RePPL.Ch.Syntax.Type
open RePPL.Choir.Binary64
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

def RealClose (radius : Rat) (actual ideal : DomainReal) : Prop :=
  0 ≤ radius ∧
    le (Probability.Analysis.Real.abs (Dedekind.sub actual ideal)) (selection.ofRat radius)

theorem RealClose.refl (value : DomainReal) : RealClose 0 value value := by
  refine ⟨by decide, ?_⟩
  rw [sub_self, Probability.Analysis.Real.abs_zero, ofRat_zero]
  exact le_refl _

theorem RealClose.symm {radius : Rat} {actual ideal : DomainReal}
    (related : RealClose radius actual ideal) : RealClose radius ideal actual := by
  refine ⟨related.1, ?_⟩
  rw [Probability.Analysis.Real.abs_sub_comm]
  exact related.2

theorem RealClose.mono {radius larger : Rat} {actual ideal : DomainReal}
    (related : RealClose radius actual ideal) (increase : radius ≤ larger) :
    RealClose larger actual ideal :=
  ⟨Rat.le_trans related.1 increase, le_trans related.2 ((ofRat_le_iff _ _).mpr increase)⟩

@[trust_claim] theorem RealClose.trans {first second : Rat} {actual middle ideal : DomainReal}
    (head : RealClose first actual middle) (tail : RealClose second middle ideal) :
    RealClose (first + second) actual ideal := by
  refine ⟨Rat.add_nonneg head.1 tail.1, ?_⟩
  have triangle :=
    Probability.Analysis.Real.abs_add_le (Dedekind.sub actual middle) (Dedekind.sub middle ideal)
  rw [sub_add_sub] at triangle
  rw [ofRat_add]
  exact le_trans triangle (add_le_add head.2 tail.2)

@[trust_claim] theorem RealClose.add {first second : Rat} {a b x y : DomainReal}
    (left : RealClose first a x) (right : RealClose second b y) :
    RealClose (first + second) (Dedekind.add a b) (Dedekind.add x y) := by
  refine ⟨Rat.add_nonneg left.1 right.1, ?_⟩
  rw [add_sub_add_comm, ofRat_add]
  exact le_trans (Probability.Analysis.Real.abs_add_le (Dedekind.sub a x) (Dedekind.sub b y))
    (add_le_add left.2 right.2)

theorem RealClose.neg {radius : Rat} {actual ideal : DomainReal}
    (related : RealClose radius actual ideal) :
    RealClose radius (Dedekind.neg actual) (Dedekind.neg ideal) := by
  refine ⟨related.1, ?_⟩
  have difference : Dedekind.sub (Dedekind.neg actual) (Dedekind.neg ideal) =
      Dedekind.neg (Dedekind.sub actual ideal) := by
    rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add, neg_neg]
  rw [difference, Probability.Analysis.Real.abs_neg]
  exact related.2

theorem RealClose.sub {first second : Rat} {a b x y : DomainReal} (left : RealClose first a x)
    (right : RealClose second b y) :
    RealClose (first + second) (Dedekind.sub a b) (Dedekind.sub x y) := by
  simpa only [sub_eq_add_neg] using left.add right.neg

theorem RealClose.upper {radius : Rat} {actual ideal : DomainReal}
    (related : RealClose radius actual ideal) :
    le actual (Dedekind.add ideal (selection.ofRat radius)) := by
  have upper := (Probability.Analysis.Real.abs_le.mp related.2).2
  have shifted := (add_le_add_right_iff (shift := ideal)).mpr upper
  simpa only [sub_add_cancel, add_comm (selection.ofRat radius) ideal] using shifted

theorem RealClose.lower {radius : Rat} {actual ideal : DomainReal}
    (related : RealClose radius actual ideal) :
    le (Dedekind.sub ideal (selection.ofRat radius)) actual := by
  have lower := (Probability.Analysis.Real.abs_le.mp related.2).1
  have shifted := (add_le_add_right_iff (shift := ideal)).mpr lower
  rw [sub_add_cancel, add_comm (Dedekind.neg (selection.ofRat radius)) ideal] at shifted
  exact shifted

@[trust_claim] theorem RealClose.mul {first second aBound bBound : Rat} {a b x y : DomainReal}
    (left : RealClose first a x) (right : RealClose second b y) (aNonnegative : 0 ≤ aBound)
    (bNonnegative : 0 ≤ bBound)
    (xBound : le (Probability.Analysis.Real.abs x) (selection.ofRat aBound))
    (yBound : le (Probability.Analysis.Real.abs y) (selection.ofRat bBound)) :
    RealClose (first * (second + bBound) + aBound * second) (Dedekind.mul a b)
      (Dedekind.mul x y) := by
  refine ⟨Rat.add_nonneg (Rat.mul_nonneg left.1 (Rat.add_nonneg right.1 bNonnegative))
      (Rat.mul_nonneg aNonnegative right.1),
    ?_⟩
  have bSize : le (Probability.Analysis.Real.abs b) (selection.ofRat (second + bBound)) := by
    have triangle := Probability.Analysis.Real.abs_add_le (Dedekind.sub b y) y
    rw [sub_add_cancel] at triangle
    rw [ofRat_add]
    exact le_trans triangle (add_le_add right.2 yBound)
  have firstTerm := Probability.Analysis.Real.abs_mul_le_of_le left.2 bSize
  have secondTerm := Probability.Analysis.Real.abs_mul_le_of_le xBound right.2
  have difference : Dedekind.sub (Dedekind.mul a b) (Dedekind.mul x y) =
      Dedekind.add (Dedekind.mul (Dedekind.sub a x) b) (Dedekind.mul x (Dedekind.sub b y)) := by
    rw [sub_mul, mul_sub, sub_add_sub]
  rw [difference, ofRat_add, ofRat_mul, ofRat_mul]
  exact le_trans (Probability.Analysis.Real.abs_add_le _ _) (add_le_add firstTerm secondTerm)

theorem RealClose.separated_less {first second : Rat} {a b x y : DomainReal}
    (left : RealClose first a x) (right : RealClose second b y)
    (margin : lt (Dedekind.add x (selection.ofRat first))
      (Dedekind.sub y (selection.ofRat second))) : lt a b :=
  lt_of_le_of_lt left.upper (lt_of_lt_of_le margin right.lower)

theorem RealClose.separated_not_less {first second : Rat} {a b x y : DomainReal}
    (left : RealClose first a x) (right : RealClose second b y)
    (margin : le (Dedekind.add y (selection.ofRat second))
      (Dedekind.sub x (selection.ofRat first))) : ¬ lt a b := by
  have ordered : le b a := le_trans right.upper (le_trans margin left.lower)
  intro less
  exact lt_irrefl a (lt_of_lt_of_le less ordered)

theorem RealClose.rational {actual ideal radius : Rat} (nonnegative : 0 ≤ radius)
    (lower : -radius ≤ actual - ideal) (upper : actual - ideal ≤ radius) :
    RealClose radius (selection.ofRat actual) (selection.ofRat ideal) := by
  refine ⟨nonnegative, Probability.Analysis.Real.abs_le.mpr ?_⟩
  constructor
  · rw [← ofRat_sub, ← ofRat_neg]
    exact (ofRat_le_iff _ _).mpr lower
  · rw [← ofRat_sub]
    exact (ofRat_le_iff _ _).mpr upper

def ScalarError (radius : Rat) (actual : ProfileSemantics.RealWords) (ideal : DomainReal) : Prop :=
  ∃ decoded : Rat,
    actual.meaning = .finite decoded ∧ RealClose radius (selection.ofRat decoded) ideal

theorem ScalarError.exact {actual : ProfileSemantics.RealWords} {decoded : Rat}
    (represented : actual.meaning = .finite decoded) :
    ScalarError 0 actual (selection.ofRat decoded) :=
  ⟨decoded, represented, RealClose.refl _⟩

theorem ScalarError.mono {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    {radius larger : Rat} (related : ScalarError radius actual ideal) (increase : radius ≤ larger) :
    ScalarError larger actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.mono increase⟩

theorem ScalarError.zero {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    (related : ScalarError 0 actual ideal) :
    ∃ decoded : Rat, actual.meaning = .finite decoded ∧ ideal = selection.ofRat decoded := by
  obtain ⟨decoded, represented, _, bounded⟩ := related
  rw [ofRat_zero] at bounded
  have vanished := le_antisymm bounded (Probability.Analysis.Real.abs_nonnegative _)
  have equal := congrArg (fun difference => Dedekind.add difference ideal)
    (Probability.Analysis.Real.abs_eq_zero_iff.mp vanished)
  rw [sub_add_cancel, zero_add] at equal
  exact ⟨decoded, represented, equal.symm⟩

theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.Round64Finite.error {bits : UInt64}
    {exact : DomainReal} (law : FloatInstructionLaws.Round64Finite exact bits) {lower upper : Rat}
    (lowerFinite : Polar.FiniteValue lower) (upperFinite : Polar.FiniteValue upper)
    (lowerBound : le (selection.ofRat lower) exact)
    (upperBound : le exact (selection.ofRat upper)) :
    ScalarError (upper - lower) (.scalar bits) exact := by
  obtain ⟨rounded, decoded, above, below⟩ := law.enclosure lowerFinite upperFinite lowerBound upperBound
  refine ⟨rounded, decoded, ?_, Probability.Analysis.Real.abs_le.mpr ?_⟩
  · have order := (ofRat_le_iff _ _).mp (le_trans lowerBound upperBound)
    have : 0 ≤ upper - lower := by grind
    exact this
  · constructor
    · rw [ofRat_sub, neg_sub]
      simpa only [sub_eq_add_neg] using add_le_add ((ofRat_le_iff _ _).mpr above)
        (neg_le_neg_iff.mpr upperBound)
    · rw [ofRat_sub]
      simpa only [sub_eq_add_neg] using add_le_add ((ofRat_le_iff _ _).mpr below)
        (neg_le_neg_iff.mpr lowerBound)

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  split <;> grind

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  split <;> grind

private theorem rat_lt_min {c a b : Rat} (ha : c < a) (hb : c < b) : c < min a b := by
  show c < if a ≤ b then a else b
  split <;> assumption

private theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  show (if a ≤ b then b else a) ≤ c
  split <;> assumption

/-- The exponential lies above its tangent line at zero, derived from
`Polar.neg_log_bounds` below one and reciprocal-rectangle integration above one. -/
@[trust_claim] theorem exp_tangent_le (x : DomainReal) :
    le (Dedekind.add one x) (Probability.Analysis.exp x) := by
  rcases le_total (Probability.Analysis.exp x) one with below | above
  · have bounds := (Polar.neg_log_bounds (Probability.Analysis.exp_positive x) below).1
    rw [Probability.Analysis.log_exp] at bounds
    real_grind
  · have bounds := (Probability.Analysis.Logarithm.interval_bounds one
      (Probability.Analysis.exp x) one_positive above).2
    have fin := Probability.Analysis.Logarithm.interval_finite one
      (Probability.Analysis.exp x) one_positive
    rw [div_one] at bounds
    have realBound := (Probability.Real.ENNReal.le_ofReal_iff_toReal_le fin
      (sub_nonnegative above)).mp bounds
    have logEq := Probability.Analysis.Logarithm.log_difference one
      (Probability.Analysis.exp x) one_positive above
    rw [Probability.Analysis.log_exp, Probability.Analysis.Logarithm.log_one,
      zero_add] at logEq
    rw [← logEq] at realBound
    real_grind

theorem one_sub_le_exp_neg (x : DomainReal) :
    le (Dedekind.sub one x) (Probability.Analysis.exp (Dedekind.neg x)) := by
  have h := exp_tangent_le (Dedekind.neg x)
  rwa [← sub_eq_add_neg] at h

theorem exp_le_inv_one_sub {x : DomainReal} (below : lt x one) :
    le (Probability.Analysis.exp x) (Dedekind.inverse (Dedekind.sub one x)) := by
  have subPos : lt zero (Dedekind.sub one x) := sub_positive_iff.mpr below
  have inv := inverse_le_inverse_of_positive subPos (one_sub_le_exp_neg x)
  rw [Probability.Analysis.exp_neg, inverse_inverse] at inv
  exact inv

theorem exp_neg_le_inv_one_add {x : DomainReal} (above : lt (Dedekind.neg one) x) :
    le (Probability.Analysis.exp (Dedekind.neg x)) (Dedekind.inverse (Dedekind.add one x)) := by
  have addPos : lt zero (Dedekind.add one x) := by
    have shifted := (add_lt_add_left_iff (shift := one)).mpr above
    rwa [add_neg] at shifted
  have inv := inverse_le_inverse_of_positive addPos (exp_tangent_le x)
  rwa [← Probability.Analysis.exp_neg] at inv

/-- Scale-invariant rational multiplicative closeness for nonnegative reals:
`0 < lo <= 1 <= hi`, `0 <= ideal`, and `lo * ideal <= actual <= hi * ideal`.
At `ideal = 0`, this forces `actual = 0` exactly. -/
def RatioClose (lo hi : Rat) (actual ideal : DomainReal) : Prop :=
  0 < lo ∧ lo ≤ 1 ∧ 1 ≤ hi ∧
    le zero ideal ∧
    le (Dedekind.mul (selection.ofRat lo) ideal) actual ∧
    le actual (Dedekind.mul (selection.ofRat hi) ideal)

theorem RatioClose.lo_pos {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : (0 : Rat) < lo := related.1

theorem RatioClose.hi_pos {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : (0 : Rat) < hi := by
  have := related.2.2.1; grind

theorem RatioClose.ideal_nonneg {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : le zero ideal := related.2.2.2.1

theorem RatioClose.actual_nonneg {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : le zero actual := by
  have loNonneg : le zero (selection.ofRat lo) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt related.1)
  exact le_trans (mul_nonnegative loNonneg related.ideal_nonneg) related.2.2.2.2.1

theorem RatioClose.refl {value : DomainReal} (nonneg : le zero value) :
    RatioClose 1 1 value value := by
  refine ⟨by decide, by decide, by decide, nonneg, ?_, ?_⟩
  · rw [ofRat_one, one_mul]; exact le_refl _
  · rw [ofRat_one, one_mul]; exact le_refl _

theorem RatioClose.mono {lo hi lo' hi' : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) (loPos : 0 < lo') (loDec : lo' ≤ lo)
    (hiInc : hi ≤ hi') : RatioClose lo' hi' actual ideal := by
  refine ⟨loPos, Rat.le_trans loDec related.2.1, Rat.le_trans related.2.2.1 hiInc,
    related.ideal_nonneg, ?_, ?_⟩
  · exact le_trans
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr loDec) related.ideal_nonneg)
      related.2.2.2.2.1
  · exact le_trans related.2.2.2.2.2
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr hiInc) related.ideal_nonneg)

@[trust_claim] theorem RatioClose.symm {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : RatioClose hi⁻¹ lo⁻¹ ideal actual := by
  have hiPos := related.hi_pos
  have loPos := related.lo_pos
  have invHiPos : (0 : Rat) < hi⁻¹ := Rat.inv_pos.mpr hiPos
  have invHiLeOne : hi⁻¹ ≤ 1 := by
    have scaled := Rat.mul_le_mul_of_nonneg_left related.2.2.1 (Rat.le_of_lt invHiPos)
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hiPos), Rat.mul_one] at scaled
  have oneLeInvLo : 1 ≤ lo⁻¹ := by
    have invLoPos : (0 : Rat) < lo⁻¹ := Rat.inv_pos.mpr loPos
    have scaled := Rat.mul_le_mul_of_nonneg_left related.2.1 (Rat.le_of_lt invLoPos)
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt loPos), Rat.mul_one] at scaled
  refine ⟨invHiPos, invHiLeOne, oneLeInvLo, related.actual_nonneg, ?_, ?_⟩
  · have invHiPosReal : le zero (selection.ofRat hi⁻¹) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt invHiPos)
    have scaled := mul_le_mul_nonnegative_left related.2.2.2.2.2 invHiPosReal
    rw [← mul_assoc, ← ofRat_mul, Rat.inv_mul_cancel _ (Rat.ne_of_gt hiPos), ofRat_one,
      one_mul] at scaled
    exact scaled
  · have invLoPosReal : le zero (selection.ofRat lo⁻¹) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt (Rat.inv_pos.mpr loPos))
    have scaled := mul_le_mul_nonnegative_left related.2.2.2.2.1 invLoPosReal
    rw [← mul_assoc, ← ofRat_mul, Rat.inv_mul_cancel _ (Rat.ne_of_gt loPos), ofRat_one,
      one_mul] at scaled
    exact scaled

@[trust_claim] theorem RatioClose.trans {lo1 hi1 lo2 hi2 : Rat} {actual middle ideal : DomainReal}
    (head : RatioClose lo1 hi1 actual middle) (tail : RatioClose lo2 hi2 middle ideal) :
    RatioClose (lo1 * lo2) (hi1 * hi2) actual ideal := by
  have lo1Nonneg : le zero (selection.ofRat lo1) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt head.1)
  have hi1Nonneg : le zero (selection.ofRat hi1) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt head.hi_pos)
  refine ⟨Rat.mul_pos head.1 tail.1, ?_, ?_, tail.ideal_nonneg, ?_, ?_⟩
  · have h := Rat.mul_le_mul_of_nonneg_left tail.2.1 (Rat.le_of_lt head.1)
    rw [Rat.mul_one] at h
    exact Rat.le_trans h head.2.1
  · have h := Rat.mul_le_mul_of_nonneg_left tail.2.2.1 (Rat.le_of_lt head.hi_pos)
    rw [Rat.mul_one] at h
    exact Rat.le_trans head.2.2.1 h
  · rw [ofRat_mul, mul_assoc]
    exact le_trans (mul_le_mul_nonnegative_left tail.2.2.2.2.1 lo1Nonneg) head.2.2.2.2.1
  · rw [ofRat_mul, mul_assoc]
    exact le_trans head.2.2.2.2.2 (mul_le_mul_nonnegative_left tail.2.2.2.2.2 hi1Nonneg)

@[trust_claim] theorem RatioClose.zero_iff {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : actual = zero ↔ ideal = zero := by
  constructor
  · intro actualZero
    have loPosReal : lt zero (selection.ofRat lo) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr related.1
    have leZero : le (Dedekind.mul (selection.ofRat lo) ideal) zero := by
      simpa only [actualZero] using related.2.2.2.2.1
    rw [← Dedekind.mul_zero (selection.ofRat lo)] at leZero
    exact le_antisymm ((mul_le_mul_left_iff loPosReal).mp leZero) related.ideal_nonneg
  · intro idealZero
    have upper := related.2.2.2.2.2
    rw [idealZero, Dedekind.mul_zero] at upper
    exact le_antisymm upper related.actual_nonneg

@[trust_claim] theorem RatioClose.pos_iff {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) : lt zero actual ↔ lt zero ideal := by
  rw [positive_iff_nonnegative_and_nonzero, positive_iff_nonnegative_and_nonzero]
  constructor
  · rintro ⟨_, actualNe⟩
    exact ⟨related.ideal_nonneg, fun h => actualNe (related.zero_iff.mpr h)⟩
  · rintro ⟨_, idealNe⟩
    exact ⟨related.actual_nonneg, fun h => idealNe (related.zero_iff.mp h)⟩

theorem RatioClose.rational {lo hi actual ideal : Rat} (loPos : 0 < lo) (loLe : lo ≤ 1)
    (hiGe : 1 ≤ hi) (idealNonneg : 0 ≤ ideal) (lower : lo * ideal ≤ actual)
    (upper : actual ≤ hi * ideal) :
    RatioClose lo hi (selection.ofRat actual) (selection.ofRat ideal) := by
  refine ⟨loPos, loLe, hiGe, ?_, ?_, ?_⟩
  · rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr idealNonneg
  · rw [← ofRat_mul]; exact (ofRat_le_iff _ _).mpr lower
  · rw [← ofRat_mul]; exact (ofRat_le_iff _ _).mpr upper

@[trust_claim] theorem RatioClose.of_rel_error {δ : Rat} {actual ideal : DomainReal}
    (δNonneg : 0 ≤ δ) (δLtOne : δ < 1) (idealNonneg : le zero ideal)
    (bound : le (Probability.Analysis.Real.abs (Dedekind.sub actual ideal))
      (Dedekind.mul (selection.ofRat δ) ideal)) :
    RatioClose (1 - δ) (1 + δ) actual ideal := by
  have twoSided := Probability.Analysis.Real.abs_le.mp bound
  refine ⟨by grind, by grind, by grind, idealNonneg, ?_, ?_⟩
  · rw [ofRat_sub, ofRat_one]
    have h := twoSided.1
    real_grind
  · rw [ofRat_add, ofRat_one]
    have h := twoSided.2
    real_grind

/-- Scale-invariant multiplicative closure for products (`score` chains). -/
@[trust_claim] theorem RatioClose.mul {lo1 hi1 lo2 hi2 : Rat} {a b x y : DomainReal}
    (left : RatioClose lo1 hi1 a x) (right : RatioClose lo2 hi2 b y) :
    RatioClose (lo1 * lo2) (hi1 * hi2) (Dedekind.mul a b) (Dedekind.mul x y) := by
  have lo1Nonneg : le zero (selection.ofRat lo1) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt left.1)
  have lo2Nonneg : le zero (selection.ofRat lo2) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt right.1)
  have hi1Nonneg : le zero (selection.ofRat hi1) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt left.hi_pos)
  have hi2Nonneg : le zero (selection.ofRat hi2) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt right.hi_pos)
  refine ⟨Rat.mul_pos left.1 right.1, ?_, ?_, mul_nonnegative left.ideal_nonneg right.ideal_nonneg,
    ?_, ?_⟩
  · have h := Rat.mul_le_mul_of_nonneg_left right.2.1 (Rat.le_of_lt left.1)
    rw [Rat.mul_one] at h
    exact Rat.le_trans h left.2.1
  · have h := Rat.mul_le_mul_of_nonneg_left right.2.2.1 (Rat.le_of_lt left.hi_pos)
    rw [Rat.mul_one] at h
    exact Rat.le_trans left.2.2.1 h
  · rw [ofRat_mul, mul_mul_mul_comm]
    exact le_trans
      (mul_le_mul_nonnegative_right left.2.2.2.2.1 (mul_nonnegative lo2Nonneg right.ideal_nonneg))
      (mul_le_mul_nonnegative_left right.2.2.2.2.1 left.actual_nonneg)
  · rw [ofRat_mul, mul_mul_mul_comm]
    exact le_trans
      (mul_le_mul_nonnegative_right left.2.2.2.2.2 right.actual_nonneg)
      (mul_le_mul_nonnegative_left right.2.2.2.2.2 (mul_nonnegative hi1Nonneg left.ideal_nonneg))

/-- Nonnegative addition preserves relative error bounds without magnitude growth. -/
@[trust_claim] theorem RatioClose.add {lo1 hi1 lo2 hi2 : Rat} {a b x y : DomainReal}
    (left : RatioClose lo1 hi1 a x) (right : RatioClose lo2 hi2 b y) :
    RatioClose (min lo1 lo2) (max hi1 hi2) (Dedekind.add a b) (Dedekind.add x y) := by
  have loPos : 0 < min lo1 lo2 := rat_lt_min left.1 right.1
  have loLe : min lo1 lo2 ≤ 1 := Rat.le_trans (rat_min_le_left lo1 lo2) left.2.1
  have hiGe : 1 ≤ max hi1 hi2 := Rat.le_trans left.2.2.1 (rat_le_max_left hi1 hi2)
  refine ⟨loPos, loLe, hiGe, add_nonnegative left.ideal_nonneg right.ideal_nonneg, ?_, ?_⟩
  · rw [mul_add]
    have l1 := le_trans
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr (rat_min_le_left lo1 lo2))
        left.ideal_nonneg)
      left.2.2.2.2.1
    have l2 := le_trans
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr (rat_min_le_right lo1 lo2))
        right.ideal_nonneg)
      right.2.2.2.2.1
    exact add_le_add l1 l2
  · rw [mul_add]
    have u1 := le_trans left.2.2.2.2.2
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr (rat_le_max_left hi1 hi2))
        left.ideal_nonneg)
    have u2 := le_trans right.2.2.2.2.2
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr (rat_le_max_right hi1 hi2))
        right.ideal_nonneg)
    exact add_le_add u1 u2

theorem RatioClose.add_same {lo hi : Rat} {a b x y : DomainReal}
    (left : RatioClose lo hi a x) (right : RatioClose lo hi b y) :
    RatioClose lo hi (Dedekind.add a b) (Dedekind.add x y) := by
  have h := left.add right
  have minEq : min lo lo = lo := by show (if lo ≤ lo then lo else lo) = lo; split <;> rfl
  have maxEq : max hi hi = hi := by show (if hi ≤ hi then hi else hi) = hi; split <;> rfl
  rwa [minEq, maxEq] at h

/-- Any `RatioClose` bound on an ideal quantity bounded above by `B` yields an additive
`RealClose` bound `max (1 - lo) (hi - 1) * B`. -/
@[trust_claim] theorem RatioClose.toRealClose_of_le {lo hi bound : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) (boundNonneg : 0 ≤ bound)
    (idealLe : le ideal (selection.ofRat bound)) :
    RealClose (max (1 - lo) (hi - 1) * bound) actual ideal := by
  have relNonneg : 0 ≤ max (1 - lo) (hi - 1) := by
    have h1 : 0 ≤ 1 - lo := by have := related.2.1; grind
    exact Rat.le_trans h1 (rat_le_max_left _ _)
  refine ⟨Rat.mul_nonneg relNonneg boundNonneg, Probability.Analysis.Real.abs_le.mpr ?_⟩
  have loGap : le (Dedekind.sub one (selection.ofRat lo))
      (selection.ofRat (max (1 - lo) (hi - 1))) := by
    rw [← ofRat_one, ← ofRat_sub]
    exact (ofRat_le_iff _ _).mpr (rat_le_max_left _ _)
  have hiGap : le (Dedekind.sub (selection.ofRat hi) one)
      (selection.ofRat (max (1 - lo) (hi - 1))) := by
    rw [← ofRat_one, ← ofRat_sub]
    exact (ofRat_le_iff _ _).mpr (rat_le_max_right _ _)
  have relNonnegReal : le zero (selection.ofRat (max (1 - lo) (hi - 1))) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr relNonneg
  have scaled : le (Dedekind.mul (selection.ofRat (max (1 - lo) (hi - 1))) ideal)
      (selection.ofRat (max (1 - lo) (hi - 1) * bound)) := by
    rw [ofRat_mul]
    exact mul_le_mul_nonnegative_left idealLe relNonnegReal
  constructor
  · have hLo := related.2.2.2.2.1
    have hGap := mul_le_mul_nonnegative_right loGap related.ideal_nonneg
    real_grind
  · have hHi := related.2.2.2.2.2
    have hGap := mul_le_mul_nonnegative_right hiGap related.ideal_nonneg
    real_grind

/-- Posterior probability specialization (`ideal <= 1`): `RatioClose lo hi` implies
additive `RealClose (max (1 - lo) (hi - 1))`. -/
@[trust_claim] theorem RatioClose.toRealClose_unit {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) (belowOne : le ideal one) :
    RealClose (max (1 - lo) (hi - 1)) actual ideal := by
  have h := related.toRealClose_of_le (bound := 1) (by decide) (by rwa [ofRat_one])
  rwa [Rat.mul_one] at h

/-- Scale-invariant symmetric log-ratio closeness for nonnegative reals:
`0 <= radius`, `0 <= ideal`, and `exp (-radius) * ideal <= actual <= exp radius * ideal`.
At `ideal = 0`, this forces `actual = 0` exactly. -/
def LogClose (radius : Rat) (actual ideal : DomainReal) : Prop :=
  0 ≤ radius ∧
    le zero ideal ∧
    le (Dedekind.mul (Probability.Analysis.exp (Dedekind.neg (selection.ofRat radius))) ideal)
      actual ∧
    le actual (Dedekind.mul (Probability.Analysis.exp (selection.ofRat radius)) ideal)

theorem LogClose.ideal_nonneg {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) : le zero ideal := related.2.1

theorem LogClose.actual_nonneg {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) : le zero actual :=
  le_trans
    (mul_nonnegative (le_of_lt (Probability.Analysis.exp_positive _)) related.ideal_nonneg)
    related.2.2.1

theorem LogClose.refl {value : DomainReal} (nonneg : le zero value) : LogClose 0 value value := by
  refine ⟨by decide, nonneg, ?_, ?_⟩
  · rw [ofRat_zero, neg_zero, Probability.Analysis.exp_zero, one_mul]; exact le_refl _
  · rw [ofRat_zero, Probability.Analysis.exp_zero, one_mul]; exact le_refl _

theorem LogClose.mono {radius larger : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) (increase : radius ≤ larger) :
    LogClose larger actual ideal := by
  have incReal : le (selection.ofRat radius) (selection.ofRat larger) :=
    (ofRat_le_iff _ _).mpr increase
  refine ⟨Rat.le_trans related.1 increase, related.ideal_nonneg, ?_, ?_⟩
  · have expDec := Probability.Analysis.exp_monotone (neg_le_neg_iff.mpr incReal)
    exact le_trans (mul_le_mul_nonnegative_right expDec related.ideal_nonneg) related.2.2.1
  · have expInc := Probability.Analysis.exp_monotone incReal
    exact le_trans related.2.2.2 (mul_le_mul_nonnegative_right expInc related.ideal_nonneg)

@[trust_claim] theorem LogClose.symm {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) : LogClose radius ideal actual := by
  refine ⟨related.1, related.actual_nonneg, ?_, ?_⟩
  · have scaled := mul_le_mul_nonnegative_left related.2.2.2
      (le_of_lt (Probability.Analysis.exp_positive (Dedekind.neg (selection.ofRat radius))))
    rw [← mul_assoc, ← Probability.Analysis.exp_add, add_comm (neg _), add_neg,
      Probability.Analysis.exp_zero, one_mul] at scaled
    exact scaled
  · have scaled := mul_le_mul_nonnegative_left related.2.2.1
      (le_of_lt (Probability.Analysis.exp_positive (selection.ofRat radius)))
    rw [← mul_assoc, ← Probability.Analysis.exp_add, add_neg,
      Probability.Analysis.exp_zero, one_mul] at scaled
    exact scaled

@[trust_claim] theorem LogClose.trans {first second : Rat} {actual middle ideal : DomainReal}
    (head : LogClose first actual middle) (tail : LogClose second middle ideal) :
    LogClose (first + second) actual ideal := by
  refine ⟨Rat.add_nonneg head.1 tail.1, tail.ideal_nonneg, ?_, ?_⟩
  · rw [ofRat_add, neg_add, Probability.Analysis.exp_add, mul_assoc]
    exact le_trans
      (mul_le_mul_nonnegative_left tail.2.2.1
        (le_of_lt (Probability.Analysis.exp_positive _)))
      head.2.2.1
  · rw [ofRat_add, Probability.Analysis.exp_add, mul_assoc]
    exact le_trans head.2.2.2
      (mul_le_mul_nonnegative_left tail.2.2.2
        (le_of_lt (Probability.Analysis.exp_positive _)))

@[trust_claim] theorem LogClose.zero_iff {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) : actual = zero ↔ ideal = zero := by
  constructor
  · intro actualZero
    have expPos := Probability.Analysis.exp_positive (Dedekind.neg (selection.ofRat radius))
    have leZero : le (Dedekind.mul (Probability.Analysis.exp (Dedekind.neg (selection.ofRat radius))) ideal) zero := by
      simpa only [actualZero] using related.2.2.1
    rw [← Dedekind.mul_zero (Probability.Analysis.exp _)] at leZero
    exact le_antisymm ((mul_le_mul_left_iff expPos).mp leZero) related.ideal_nonneg
  · intro idealZero
    have upper := related.2.2.2
    rw [idealZero, Dedekind.mul_zero] at upper
    exact le_antisymm upper related.actual_nonneg

@[trust_claim] theorem LogClose.pos_iff {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) : lt zero actual ↔ lt zero ideal := by
  rw [positive_iff_nonnegative_and_nonzero, positive_iff_nonnegative_and_nonzero]
  constructor
  · rintro ⟨_, actualNe⟩
    exact ⟨related.ideal_nonneg, fun h => actualNe (related.zero_iff.mpr h)⟩
  · rintro ⟨_, idealNe⟩
    exact ⟨related.actual_nonneg, fun h => idealNe (related.zero_iff.mp h)⟩

/-- On strictly positive reals, `LogClose r actual ideal` is equivalent to
`|log actual - log ideal| <= r`. -/
@[trust_claim] theorem LogClose.iff_abs_log_sub {radius : Rat} {actual ideal : DomainReal}
    (nonneg : 0 ≤ radius) (actualPos : lt zero actual) (idealPos : lt zero ideal) :
    LogClose radius actual ideal ↔
      le (Probability.Analysis.Real.abs
          (Dedekind.sub (Probability.Analysis.Logarithm.logIntegral actual)
            (Probability.Analysis.Logarithm.logIntegral ideal)))
        (selection.ofRat radius) := by
  constructor
  · intro related
    apply Probability.Analysis.Real.abs_le.mpr
    have loLog := Probability.Analysis.Logarithm.log_monotone _ _
      (mul_positive (Probability.Analysis.exp_positive _) idealPos) related.2.2.1
    rw [Probability.Analysis.Logarithm.log_mul _ _
        (Probability.Analysis.exp_positive _) idealPos,
      Probability.Analysis.log_exp] at loLog
    have hiLog := Probability.Analysis.Logarithm.log_monotone _ _ actualPos related.2.2.2
    rw [Probability.Analysis.Logarithm.log_mul _ _
        (Probability.Analysis.exp_positive _) idealPos,
      Probability.Analysis.log_exp] at hiLog
    constructor <;> real_grind
  · intro bound
    have twoSided := Probability.Analysis.Real.abs_le.mp bound
    refine ⟨nonneg, le_of_lt idealPos, ?_, ?_⟩
    · have logLe : le (Dedekind.add (Dedekind.neg (selection.ofRat radius))
          (Probability.Analysis.Logarithm.logIntegral ideal))
          (Probability.Analysis.Logarithm.logIntegral actual) := by
        have h := twoSided.1; real_grind
      have expLe := Probability.Analysis.exp_monotone logLe
      rwa [Probability.Analysis.exp_add, Probability.Analysis.exp_log ideal idealPos,
        Probability.Analysis.exp_log actual actualPos] at expLe
    · have logLe : le (Probability.Analysis.Logarithm.logIntegral actual)
          (Dedekind.add (selection.ofRat radius)
            (Probability.Analysis.Logarithm.logIntegral ideal)) := by
        have h := twoSided.2; real_grind
      have expLe := Probability.Analysis.exp_monotone logLe
      rwa [Probability.Analysis.exp_add, Probability.Analysis.exp_log ideal idealPos,
        Probability.Analysis.exp_log actual actualPos] at expLe

/-- Scale-invariant multiplicative closure in log-space: products add log-error radii. -/
@[trust_claim] theorem LogClose.mul {first second : Rat} {a b x y : DomainReal}
    (left : LogClose first a x) (right : LogClose second b y) :
    LogClose (first + second) (Dedekind.mul a b) (Dedekind.mul x y) := by
  refine ⟨Rat.add_nonneg left.1 right.1, mul_nonnegative left.ideal_nonneg right.ideal_nonneg, ?_, ?_⟩
  · rw [ofRat_add, neg_add, Probability.Analysis.exp_add, mul_mul_mul_comm]
    exact le_trans
      (mul_le_mul_nonnegative_right left.2.2.1
        (mul_nonnegative (le_of_lt (Probability.Analysis.exp_positive _)) right.ideal_nonneg))
      (mul_le_mul_nonnegative_left right.2.2.1 left.actual_nonneg)
  · rw [ofRat_add, Probability.Analysis.exp_add, mul_mul_mul_comm]
    exact le_trans
      (mul_le_mul_nonnegative_right left.2.2.2 right.actual_nonneg)
      (mul_le_mul_nonnegative_left right.2.2.2
        (mul_nonnegative (le_of_lt (Probability.Analysis.exp_positive _)) left.ideal_nonneg))

/-- Nonnegative addition preserves the maximum log-error radius with zero growth. -/
@[trust_claim] theorem LogClose.add {first second : Rat} {a b x y : DomainReal}
    (left : LogClose first a x) (right : LogClose second b y) :
    LogClose (max first second) (Dedekind.add a b) (Dedekind.add x y) := by
  have left' := left.mono (rat_le_max_left first second)
  have right' := right.mono (rat_le_max_right first second)
  refine ⟨left'.1, add_nonnegative left.ideal_nonneg right.ideal_nonneg, ?_, ?_⟩
  · rw [mul_add]; exact add_le_add left'.2.2.1 right'.2.2.1
  · rw [mul_add]; exact add_le_add left'.2.2.2 right'.2.2.2

theorem LogClose.add_same {radius : Rat} {a b x y : DomainReal}
    (left : LogClose radius a x) (right : LogClose radius b y) :
    LogClose radius (Dedekind.add a b) (Dedekind.add x y) := by
  have h := left.add right
  have maxEq : max radius radius = radius := by
    show (if radius ≤ radius then radius else radius) = radius; split <;> rfl
  rwa [maxEq] at h

/-- Exponential maps additive `RealClose` exactly into multiplicative `LogClose`. -/
@[trust_claim] theorem LogClose.exp_of_realClose {radius : Rat} {actual ideal : DomainReal}
    (close : RealClose radius actual ideal) :
    LogClose radius (Probability.Analysis.exp actual) (Probability.Analysis.exp ideal) := by
  refine ⟨close.1, le_of_lt (Probability.Analysis.exp_positive ideal), ?_, ?_⟩
  · have h := Probability.Analysis.exp_monotone close.lower
    rw [sub_eq_add_neg, add_comm, Probability.Analysis.exp_add] at h
    exact h
  · have h := Probability.Analysis.exp_monotone close.upper
    rw [add_comm, Probability.Analysis.exp_add] at h
    exact h

/-- Logarithm maps positive `LogClose` back to additive `RealClose`. -/
@[trust_claim] theorem LogClose.log_to_realClose {radius : Rat} {actual ideal : DomainReal}
    (related : LogClose radius actual ideal) (idealPos : lt zero ideal) :
    RealClose radius (Probability.Analysis.Logarithm.logIntegral actual)
      (Probability.Analysis.Logarithm.logIntegral ideal) :=
  ⟨related.1, (LogClose.iff_abs_log_sub related.1 (related.pos_iff.mpr idealPos) idealPos).mp related⟩

/-- Bridge from rational `RatioClose [lo, hi]` to `LogClose` using `exp_tangent_le`. -/
@[trust_claim] theorem RatioClose.toLogClose {lo hi : Rat} {actual ideal : DomainReal}
    (related : RatioClose lo hi actual ideal) :
    LogClose (max ((1 - lo) / lo) (hi - 1)) actual ideal := by
  let eps := max ((1 - lo) / lo) (hi - 1)
  have loPos := related.lo_pos
  have leftNonneg : (0 : Rat) ≤ (1 - lo) / lo := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by have := related.2.1; grind) (Rat.le_of_lt (Rat.inv_pos.mpr loPos))
  have epsNonneg : 0 ≤ eps := Rat.le_trans leftNonneg (rat_le_max_left _ _)
  have hiLeExp : le (selection.ofRat hi) (Probability.Analysis.exp (selection.ofRat eps)) := by
    have step1 : hi ≤ 1 + eps := by
      have h := rat_le_max_right ((1 - lo) / lo) (hi - 1)
      grind
    exact le_trans ((ofRat_le_iff _ _).mpr step1)
      (by rw [ofRat_add, ofRat_one]; exact exp_tangent_le (selection.ofRat eps))
  have expNegLeLo : le (Probability.Analysis.exp (Dedekind.neg (selection.ofRat eps)))
      (selection.ofRat lo) := by
    have invLoLe : lo⁻¹ ≤ 1 + eps := by
      have h := rat_le_max_left ((1 - lo) / lo) (hi - 1)
      have cancel := Rat.mul_inv_cancel lo (Rat.ne_of_gt loPos)
      have eq : 1 + (1 - lo) / lo = lo⁻¹ := by
        rw [Rat.div_def]
        grind
      grind
    have loPosReal : lt zero (selection.ofRat lo) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr loPos
    have invLoPosReal : lt zero (selection.ofRat lo⁻¹) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (Rat.inv_pos.mpr loPos)
    have invLeExp : le (selection.ofRat lo⁻¹)
        (Probability.Analysis.exp (selection.ofRat eps)) :=
      le_trans ((ofRat_le_iff _ _).mpr invLoLe)
        (by rw [ofRat_add, ofRat_one]; exact exp_tangent_le (selection.ofRat eps))
    have inverted := inverse_le_inverse_of_positive invLoPosReal invLeExp
    rw [← Probability.Analysis.exp_neg, ofRat_inverse, inverse_inverse] at inverted
    exact inverted
  refine ⟨epsNonneg, related.ideal_nonneg, ?_, ?_⟩
  · exact le_trans (mul_le_mul_nonnegative_right expNegLeLo related.ideal_nonneg) related.2.2.2.2.1
  · exact le_trans related.2.2.2.2.2 (mul_le_mul_nonnegative_right hiLeExp related.ideal_nonneg)

@[trust_claim] theorem RatioClose.symm_toLogClose {δ : Rat} {actual ideal : DomainReal}
    (δNonneg : 0 ≤ δ) (δLtOne : δ < 1) (related : RatioClose (1 - δ) (1 + δ) actual ideal) :
    LogClose (δ / (1 - δ)) actual ideal := by
  have h := related.toLogClose
  have oneSubPos : 0 < 1 - δ := by grind
  have leftEq : (1 - (1 - δ)) / (1 - δ) = δ / (1 - δ) := by grind
  have rightEq : (1 + δ) - 1 = δ := by grind
  have rightLeLeft : δ ≤ δ / (1 - δ) := by
    apply (Probability.Analysis.Enclosure.le_div_iff_mul_le oneSubPos).mpr
    have := Rat.mul_le_mul_of_nonneg_left (show 1 - δ ≤ 1 by grind) δNonneg
    simpa only [Rat.mul_one] using this
  have maxEq : max ((1 - (1 - δ)) / (1 - δ)) ((1 + δ) - 1) = δ / (1 - δ) := by
    rw [leftEq, rightEq]
    exact rat_max_le Rat.le_refl rightLeLeft |> fun le =>
      Rat.le_antisymm le (rat_le_max_left _ _)
  rwa [maxEq] at h

/-- Bridge from `LogClose r` (with `r < 1`) to rational `RatioClose (1 - r) (1 / (1 - r))`. -/
@[trust_claim] theorem LogClose.toRatioClose {radius : Rat} {actual ideal : DomainReal}
    (small : radius < 1) (related : LogClose radius actual ideal) :
    RatioClose (1 - radius) (1 / (1 - radius)) actual ideal := by
  have oneSubPos : 0 < 1 - radius := by grind
  have hiGeOne : 1 ≤ 1 / (1 - radius) :=
    (Probability.Analysis.Enclosure.le_div_iff_mul_le oneSubPos).mpr
      (by have := related.1; grind)
  have loLeExp : le (selection.ofRat (1 - radius))
      (Probability.Analysis.exp (Dedekind.neg (selection.ofRat radius))) := by
    rw [ofRat_sub, ofRat_one]
    exact one_sub_le_exp_neg (selection.ofRat radius)
  have expLeHi : le (Probability.Analysis.exp (selection.ofRat radius))
      (selection.ofRat (1 / (1 - radius))) := by
    have belowReal : lt (selection.ofRat radius) one := by
      rw [← ofRat_one]; exact (ofRat_lt_iff _ _).mpr small
    have h := exp_le_inv_one_sub belowReal
    rw [← ofRat_one, ← ofRat_sub, ← ofRat_inverse] at h
    simpa only [Rat.div_def, Rat.one_mul] using h
  refine ⟨oneSubPos, by have := related.1; grind, hiGeOne, related.ideal_nonneg, ?_, ?_⟩
  · exact le_trans (mul_le_mul_nonnegative_right loLeExp related.ideal_nonneg) related.2.2.1
  · exact le_trans related.2.2.2 (mul_le_mul_nonnegative_right expLeHi related.ideal_nonneg)

@[trust_claim] theorem LogClose.toRealClose_of_le {radius bound : Rat} {actual ideal : DomainReal}
    (small : radius < 1) (boundNonneg : 0 ≤ bound) (idealLe : le ideal (selection.ofRat bound))
    (related : LogClose radius actual ideal) :
    RealClose (radius / (1 - radius) * bound) actual ideal := by
  have ratio := related.toRatioClose small
  have additive := ratio.toRealClose_of_le boundNonneg idealLe
  have oneSubPos : 0 < 1 - radius := by grind
  have leftEq : 1 - (1 - radius) = radius := by grind
  have rightEq : 1 / (1 - radius) - 1 = radius / (1 - radius) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    have cancel := Rat.mul_inv_cancel (1 - radius) (Rat.ne_of_gt oneSubPos)
    grind
  have leftLeRight : radius ≤ radius / (1 - radius) := by
    apply (Probability.Analysis.Enclosure.le_div_iff_mul_le oneSubPos).mpr
    have := Rat.mul_le_mul_of_nonneg_left (show 1 - radius ≤ 1 by have := related.1; grind) related.1
    simpa only [Rat.mul_one] using this
  have maxEq : max (1 - (1 - radius)) (1 / (1 - radius) - 1) = radius / (1 - radius) := by
    rw [leftEq, rightEq]
    exact Rat.le_antisymm (rat_max_le leftLeRight Rat.le_refl) (rat_le_max_right _ _)
  rwa [maxEq] at additive

@[trust_claim] theorem LogClose.toRealClose_unit {radius : Rat} {actual ideal : DomainReal}
    (small : radius < 1) (belowOne : le ideal one) (related : LogClose radius actual ideal) :
    RealClose (radius / (1 - radius)) actual ideal := by
  have h := related.toRealClose_of_le (bound := 1) small (by decide) (by rwa [ofRat_one])
  rwa [Rat.mul_one] at h

/-- Scale-invariant multiplicative error on a profile real word (scalar or `WideWeight`). -/
def ScalarRatioError (lo hi : Rat) (actual : ProfileSemantics.RealWords) (ideal : DomainReal) :
    Prop :=
  ∃ decoded : Rat,
    actual.meaning = .finite decoded ∧ RatioClose lo hi (selection.ofRat decoded) ideal

theorem ScalarRatioError.exact {actual : ProfileSemantics.RealWords} {decoded : Rat}
    (represented : actual.meaning = .finite decoded) (nonneg : 0 ≤ decoded) :
    ScalarRatioError 1 1 actual (selection.ofRat decoded) :=
  ⟨decoded, represented,
    RatioClose.refl (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr nonneg)⟩

theorem ScalarRatioError.mono {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    {lo hi lo' hi' : Rat} (related : ScalarRatioError lo hi actual ideal)
    (loPos : 0 < lo') (loDec : lo' ≤ lo) (hiInc : hi ≤ hi') :
    ScalarRatioError lo' hi' actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.mono loPos loDec hiInc⟩

theorem ScalarRatioError.decoded {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    {lo hi value : Rat} (related : ScalarRatioError lo hi actual ideal)
    (read : actual.meaning = .finite value) :
    RatioClose lo hi (selection.ofRat value) ideal := by
  obtain ⟨found, represented, close⟩ := related
  have same := Polar.Value.finite.inj (represented.symm.trans read)
  subst found
  exact close

theorem ScalarRatioError.toScalarError_of_le {lo hi bound : Rat}
    {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    (related : ScalarRatioError lo hi actual ideal) (boundNonneg : 0 ≤ bound)
    (idealLe : le ideal (selection.ofRat bound)) :
    ScalarError (max (1 - lo) (hi - 1) * bound) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.toRealClose_of_le boundNonneg idealLe⟩

theorem ScalarRatioError.toScalarError_unit {lo hi : Rat}
    {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    (related : ScalarRatioError lo hi actual ideal) (belowOne : le ideal one) :
    ScalarError (max (1 - lo) (hi - 1)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.toRealClose_unit belowOne⟩

/-- Scale-invariant log-ratio error on a profile real word (scalar or `WideWeight`). -/
def ScalarLogError (radius : Rat) (actual : ProfileSemantics.RealWords) (ideal : DomainReal) :
    Prop :=
  ∃ decoded : Rat,
    actual.meaning = .finite decoded ∧ LogClose radius (selection.ofRat decoded) ideal

theorem ScalarLogError.exact {actual : ProfileSemantics.RealWords} {decoded : Rat}
    (represented : actual.meaning = .finite decoded) (nonneg : 0 ≤ decoded) :
    ScalarLogError 0 actual (selection.ofRat decoded) :=
  ⟨decoded, represented,
    LogClose.refl (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr nonneg)⟩

theorem ScalarLogError.mono {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    {radius larger : Rat} (related : ScalarLogError radius actual ideal)
    (increase : radius ≤ larger) : ScalarLogError larger actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.mono increase⟩

theorem ScalarLogError.decoded {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    {radius value : Rat} (related : ScalarLogError radius actual ideal)
    (read : actual.meaning = .finite value) :
    LogClose radius (selection.ofRat value) ideal := by
  obtain ⟨found, represented, close⟩ := related
  have same := Polar.Value.finite.inj (represented.symm.trans read)
  subst found
  exact close

theorem ScalarRatioError.toLog {lo hi : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : DomainReal} (related : ScalarRatioError lo hi actual ideal) :
    ScalarLogError (max ((1 - lo) / lo) (hi - 1)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.toLogClose⟩

theorem ScalarLogError.toRatio {radius : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : DomainReal} (small : radius < 1) (related : ScalarLogError radius actual ideal) :
    ScalarRatioError (1 - radius) (1 / (1 - radius)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.toRatioClose small⟩

theorem ScalarLogError.toScalarError_unit {radius : Rat}
    {actual : ProfileSemantics.RealWords} {ideal : DomainReal}
    (small : radius < 1) (belowOne : le ideal one)
    (related : ScalarLogError radius actual ideal) :
    ScalarError (radius / (1 - radius)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ⟨decoded, represented, close.toRealClose_unit small belowOne⟩

/-- Hyperbolic tangent on the sealed real carrier: `(exp x - exp (-x)) / (exp x + exp (-x))`. -/
noncomputable def realTanh (x : DomainReal) : DomainReal :=
  Dedekind.div
    (Dedekind.sub (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x)))
    (Dedekind.add (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x)))

@[trust_claim] theorem realTanh_abs_lt_one (x : DomainReal) :
    lt (Probability.Analysis.Real.abs (realTanh x)) one := by
  have ep := Probability.Analysis.exp_positive x
  have em := Probability.Analysis.exp_positive (Dedekind.neg x)
  have denomPos := add_positive ep em
  apply Probability.Analysis.Real.abs_lt.mpr
  unfold realTanh
  have denomNe := nonzero_of_positive denomPos
  constructor
  · have h : lt (Dedekind.mul (Dedekind.neg one)
        (Dedekind.add (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x))))
        (Dedekind.sub (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x))) := by
      real_grind
    have scaled := mul_lt_mul_positive_right h (inverse_of_positive_positive denomPos)
    rw [mul_assoc, mul_inverse_cancel_of_positive denomPos, mul_one, ← div_eq_mul_inverse] at scaled
    exact scaled
  · have h : lt (Dedekind.sub (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x)))
        (Dedekind.mul one
          (Dedekind.add (Probability.Analysis.exp x) (Probability.Analysis.exp (Dedekind.neg x)))) := by
      real_grind
    have scaled := mul_lt_mul_positive_right h (inverse_of_positive_positive denomPos)
    rw [mul_assoc, mul_inverse_cancel_of_positive denomPos, mul_one, ← div_eq_mul_inverse] at scaled
    exact scaled

/-- Exact real semantics of `FloatBinaryOp`. -/
noncomputable def _root_.RePPL.Execution.Error.FloatInstructionLaws.FloatBinaryOp.evalReal :
    FloatInstructionLaws.FloatBinaryOp → DomainReal → DomainReal → DomainReal
  | .add, x, y => Dedekind.add x y
  | .sub, x, y => Dedekind.sub x y
  | .mul, x, y => Dedekind.mul x y
  | .div, x, y => Dedekind.div x y

/-- Exact real semantics of `FloatUnaryOp`. -/
noncomputable def _root_.RePPL.Execution.Error.FloatInstructionLaws.FloatUnaryOp.evalReal :
    FloatInstructionLaws.FloatUnaryOp → DomainReal → DomainReal
  | .sqrt, x => Domain.realSqrt x
  | .exp, x => Probability.Analysis.exp x
  | .log, x => Probability.Analysis.Logarithm.logIntegral x
  | .log1p, x => Probability.Analysis.Logarithm.logIntegral (Dedekind.add one x)
  | .sin, x => Probability.Analysis.sin x
  | .cos, x => Probability.Analysis.cos x
  | .atan, x => Probability.Analysis.atan x
  | .tanh, x => realTanh x
  | .normalCdf, x => Probability.Analysis.Gaussian.cdf x

/-- Bridge from `OpErrorModel.Holds` (`k`-ULP or `(delta, eta)`) to additive `RealClose`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.OpErrorModel.Holds.toRealClose
    {spec : Format.FloatSpec} {model : FloatInstructionLaws.OpErrorModel}
    {exact : DomainReal} {rounded bound : Rat}
    (holds : model.Holds spec exact rounded)
    (noOverflow : lt (Probability.Analysis.Real.abs exact)
      (selection.ofRat spec.overflowThreshold))
    (boundNonneg : 0 ≤ bound)
    (exactBound : le (Probability.Analysis.Real.abs exact) (selection.ofRat bound)) :
    RealClose (model.relError spec * bound + model.absError spec) (selection.ofRat rounded) exact := by
  have relNonneg := model.relError_nonneg spec
  have absNonneg := model.absError_nonneg spec
  refine ⟨Rat.add_nonneg (Rat.mul_nonneg relNonneg boundNonneg) absNonneg, ?_⟩
  have h := holds.relAbs_bound noOverflow
  have scaled : le (Dedekind.mul (selection.ofRat (model.relError spec))
        (Probability.Analysis.Real.abs exact))
      (Dedekind.mul (selection.ofRat (model.relError spec)) (selection.ofRat bound)) :=
    mul_le_mul_nonnegative_left exactBound
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr relNonneg)
  have total := le_trans h (add_le_add scaled (le_refl _))
  simpa only [ofRat_add, ofRat_mul] using total

/-- Bridge from normal-range `k`-ULP rounding on a nonnegative real to `RatioClose`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.OpErrorModel.Holds.toRatioClose
    {spec : Format.FloatSpec} {ulpBound : Rat} {nonneg : 0 ≤ ulpBound}
    {exact : DomainReal} {rounded : Rat}
    (holds : (FloatInstructionLaws.OpErrorModel.ulp ulpBound nonneg).Holds spec exact rounded)
    (normal : le (selection.ofRat spec.minNormal) exact)
    (noOverflow : lt exact (selection.ofRat spec.overflowThreshold))
    (relLtOne : ulpBound * spec.machineEpsilon < 1) :
    RatioClose (1 - ulpBound * spec.machineEpsilon) (1 + ulpBound * spec.machineEpsilon)
      (selection.ofRat rounded) exact := by
  have minPos : lt zero (selection.ofRat spec.minNormal) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr spec.minNormal_pos
  have exactNonneg : le zero exact := le_trans minPos.1 normal
  have absEq : Probability.Analysis.Real.abs exact = exact :=
    Probability.Analysis.Real.abs_of_nonnegative exactNonneg
  have relBound := holds.normal_rel_bound (by rwa [absEq]) (by rwa [absEq])
  rw [absEq] at relBound
  exact RatioClose.of_rel_error
    (Rat.mul_nonneg nonneg (Rat.le_of_lt spec.machineEpsilon_pos)) relLtOne exactNonneg relBound

/-- Bridge from normal-range `k`-ULP rounding on a nonnegative real to `LogClose`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.OpErrorModel.Holds.toLogClose
    {spec : Format.FloatSpec} {ulpBound : Rat} {nonneg : 0 ≤ ulpBound}
    {exact : DomainReal} {rounded : Rat}
    (holds : (FloatInstructionLaws.OpErrorModel.ulp ulpBound nonneg).Holds spec exact rounded)
    (normal : le (selection.ofRat spec.minNormal) exact)
    (noOverflow : lt exact (selection.ofRat spec.overflowThreshold))
    (relLtOne : ulpBound * spec.machineEpsilon < 1) :
    LogClose ((ulpBound * spec.machineEpsilon) / (1 - ulpBound * spec.machineEpsilon))
      (selection.ofRat rounded) exact :=
  (holds.toRatioClose normal noOverflow relLtOne).symm_toLogClose
    (Rat.mul_nonneg nonneg (Rat.le_of_lt spec.machineEpsilon_pos)) relLtOne

/-- Nonnegative real domains that admit scale-invariant multiplicative/log-ratio budgets. -/
inductive NonnegDomain : Domain → Type where
  | nonneg : NonnegDomain .nonneg
  | positive : NonnegDomain .positive
  | unitInterval : NonnegDomain .unitInterval
  deriving DecidableEq, Repr

theorem NonnegDomain.holds_nonneg {domain : Domain} (kind : NonnegDomain domain)
    {x : DomainReal} (holds : domain.Holds x) : le zero x := by
  cases kind with
  | nonneg => exact holds
  | positive => exact le_of_lt holds
  | unitInterval => exact holds.1

inductive ErrorBudget : Ty → Type where
  | unit : ErrorBudget .unit
  | bool : ErrorBudget .bool
  | nat : ErrorBudget .nat
  | index (shape : Shape) : ErrorBudget (.index shape)
  | real (domain : Domain) (radius : Rat) : ErrorBudget (.real domain)
  | ratio {domain : Domain} (kind : NonnegDomain domain) (lo hi : Rat) :
    ErrorBudget (.real domain)
  | log {domain : Domain} (kind : NonnegDomain domain) (radius : Rat) :
    ErrorBudget (.real domain)
  | product {left right : Ty} : ErrorBudget left → ErrorBudget right → ErrorBudget (.product left right)
  | inl {left right : Ty} : ErrorBudget left → ErrorBudget (.sum left right)
  | inr {left right : Ty} : ErrorBudget right → ErrorBudget (.sum left right)
  | tensor {element : Ty} (shape : Shape) :
    (Shape.Index shape → ErrorBudget element) → ErrorBudget (.tensor shape element)
  | uniformTensor {element : Ty} (shape : Shape) :
    ErrorBudget element → ErrorBudget (.tensor shape element)

inductive ExactValueRel (profile : Identity.ProfileKey) :
    {ty : Ty} → ProfileSemantics.ProfileValue profile ty → ty.denote Carrier.Base.base → Prop where
  | unit : ExactValueRel profile (ty := .unit) () ()
  | bool (value : Bool) : ExactValueRel profile (ty := .bool) value value
  | nat {actual : UInt64} {ideal : Nat} : actual.toNat = ideal →
    ExactValueRel profile (ty := .nat) actual ideal
  | index {shape : Shape} (value : Shape.Index shape) : ExactValueRel profile (ty := .index shape) value value
  | real {domain : Domain} {actual : ProfileSemantics.RealWords} {decoded : Rat} {ideal : (Ty.real domain).denote Carrier.Base.base} :
    actual.meaning = .finite decoded → domain.HoldsRat decoded = true → ideal.val = selection.ofRat decoded →
    ExactValueRel profile (ty := .real domain) actual ideal
  | product {left right : Ty} {a : ProfileSemantics.ProfileValue profile left} {b : ProfileSemantics.ProfileValue profile right}
      {x : left.denote Carrier.Base.base} {y : right.denote Carrier.Base.base} :
    ExactValueRel profile a x → ExactValueRel profile b y →
    ExactValueRel profile (ty := .product left right) (a, b) (x, y)
  | inl {left right : Ty} {actual : ProfileSemantics.ProfileValue profile left} {ideal : left.denote Carrier.Base.base} :
    ExactValueRel profile actual ideal → ExactValueRel profile (ty := .sum left right) (.inl actual) (.inl ideal)
  | inr {left right : Ty} {actual : ProfileSemantics.ProfileValue profile right} {ideal : right.denote Carrier.Base.base} :
    ExactValueRel profile actual ideal → ExactValueRel profile (ty := .sum left right) (.inr actual) (.inr ideal)
  | tensor {shape : Shape} {element : Ty} {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)}
      {ideal : (Ty.tensor shape element).denote Carrier.Base.base} :
    (∀ index, ExactValueRel profile (actual index) (ideal index)) → ExactValueRel profile actual ideal

inductive BoundedValueRel (profile : Identity.ProfileKey) :
    {ty : Ty} → ErrorBudget ty → ProfileSemantics.ProfileValue profile ty → ty.denote Carrier.Base.base → Prop where
  | unit : BoundedValueRel profile .unit () ()
  | bool (value : Bool) : BoundedValueRel profile .bool value value
  | nat {actual : UInt64} {ideal : Nat} : actual.toNat = ideal → BoundedValueRel profile .nat actual ideal
  | index {shape : Shape} (value : Shape.Index shape) : BoundedValueRel profile (.index shape) value value
  | real {domain : Domain} {radius : Rat} {actual : ProfileSemantics.RealWords} {decoded : Rat}
      {ideal : (Ty.real domain).denote Carrier.Base.base} :
    actual.meaning = .finite decoded → domain.HoldsRat decoded = true →
    RealClose radius (selection.ofRat decoded) ideal.val →
    BoundedValueRel profile (.real domain radius) actual ideal
  | ratio {domain : Domain} {kind : NonnegDomain domain} {lo hi : Rat}
      {actual : ProfileSemantics.RealWords} {decoded : Rat}
      {ideal : (Ty.real domain).denote Carrier.Base.base} :
    actual.meaning = .finite decoded → domain.HoldsRat decoded = true →
    RatioClose lo hi (selection.ofRat decoded) ideal.val →
    BoundedValueRel profile (.ratio kind lo hi) actual ideal
  | log {domain : Domain} {kind : NonnegDomain domain} {radius : Rat}
      {actual : ProfileSemantics.RealWords} {decoded : Rat}
      {ideal : (Ty.real domain).denote Carrier.Base.base} :
    actual.meaning = .finite decoded → domain.HoldsRat decoded = true →
    LogClose radius (selection.ofRat decoded) ideal.val →
    BoundedValueRel profile (.log kind radius) actual ideal
  | product {left right : Ty} {first : ErrorBudget left} {second : ErrorBudget right}
      {a : ProfileSemantics.ProfileValue profile left} {b : ProfileSemantics.ProfileValue profile right}
      {x : left.denote Carrier.Base.base} {y : right.denote Carrier.Base.base} :
    BoundedValueRel profile first a x → BoundedValueRel profile second b y →
    BoundedValueRel profile (.product first second) (a, b) (x, y)
  | inl {left right : Ty} {budget : ErrorBudget left} {actual : ProfileSemantics.ProfileValue profile left}
      {ideal : left.denote Carrier.Base.base} :
    BoundedValueRel profile budget actual ideal →
    BoundedValueRel profile (ty := .sum left right) (.inl budget) (.inl actual) (.inl ideal)
  | inr {left right : Ty} {budget : ErrorBudget right} {actual : ProfileSemantics.ProfileValue profile right}
      {ideal : right.denote Carrier.Base.base} :
    BoundedValueRel profile budget actual ideal →
    BoundedValueRel profile (ty := .sum left right) (.inr budget) (.inr actual) (.inr ideal)
  | tensor {shape : Shape} {element : Ty} {budgets : Shape.Index shape → ErrorBudget element}
      {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)} {ideal : (Ty.tensor shape element).denote Carrier.Base.base} :
    (∀ index, BoundedValueRel profile (budgets index) (actual index) (ideal index)) →
    BoundedValueRel profile (.tensor shape budgets) actual ideal
  | uniformTensor {shape : Shape} {element : Ty} {budget : ErrorBudget element}
      {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)} {ideal : (Ty.tensor shape element).denote Carrier.Base.base} :
    (∀ index, BoundedValueRel profile budget (actual index) (ideal index)) →
    BoundedValueRel profile (.uniformTensor shape budget) actual ideal

inductive Accuracy (ty : Ty) where
  | exact
  | bounded (budget : ErrorBudget ty)

def ValueRel (profile : Identity.ProfileKey) {ty : Ty} (accuracy : Accuracy ty)
    (actual : ProfileSemantics.ProfileValue profile ty) (ideal : ty.denote Carrier.Base.base) :
    Prop :=
  match accuracy with
  | .exact => ExactValueRel profile actual ideal
  | .bounded budget => BoundedValueRel profile budget actual ideal

def EnvRel (profile : Identity.ProfileKey) {context : Ctx}
    (accuracy : {ty : Ty} → Var context ty → Accuracy ty)
    (actual : ProfileSemantics.ProfileEnv profile context) (ideal : Env Carrier.Base.base context) :
    Prop :=
  ∀ {ty : Ty} (bound : Var context ty),
    ValueRel profile (accuracy bound) (actual bound) (bound.get Carrier.Base.base ideal)

theorem ValueRel.select {profile : Identity.ProfileKey} {ty : Ty} (condition : Bool)
    {yesAccuracy noAccuracy : Accuracy ty} {yes no : ProfileSemantics.ProfileValue profile ty}
    {yesIdeal noIdeal : ty.denote Carrier.Base.base}
    (yesRelated : ValueRel profile yesAccuracy yes yesIdeal)
    (noRelated : ValueRel profile noAccuracy no noIdeal) :
    ValueRel profile (if condition then yesAccuracy else noAccuracy) (if condition then yes else no)
      (if condition then yesIdeal else noIdeal) := by
  cases condition <;> assumption

theorem BoundedValueRel.ratio_to_log {profile : Identity.ProfileKey} {domain : Domain}
    {kind : NonnegDomain domain} {lo hi : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : (Ty.real domain).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.ratio kind lo hi) actual ideal) :
    BoundedValueRel profile (.log kind (max ((1 - lo) / lo) (hi - 1))) actual ideal := by
  cases related with
  | ratio represented holds close =>
      exact BoundedValueRel.log represented holds close.toLogClose

theorem BoundedValueRel.log_to_ratio {profile : Identity.ProfileKey} {domain : Domain}
    {kind : NonnegDomain domain} {radius : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : (Ty.real domain).denote Carrier.Base.base} (small : radius < 1)
    (related : BoundedValueRel profile (.log kind radius) actual ideal) :
    BoundedValueRel profile (.ratio kind (1 - radius) (1 / (1 - radius))) actual ideal := by
  cases related with
  | log represented holds close =>
      exact BoundedValueRel.ratio represented holds (close.toRatioClose small)

@[trust_claim] theorem BoundedValueRel.unit_ratio_to_real {profile : Identity.ProfileKey}
    {lo hi : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : (Ty.real .unitInterval).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.ratio .unitInterval lo hi) actual ideal) :
    BoundedValueRel profile (.real .unitInterval (max (1 - lo) (hi - 1))) actual ideal := by
  cases related with
  | ratio represented holds close =>
      exact BoundedValueRel.real represented holds (close.toRealClose_unit ideal.property.2)

@[trust_claim] theorem BoundedValueRel.unit_log_to_real {profile : Identity.ProfileKey}
    {radius : Rat} {actual : ProfileSemantics.RealWords}
    {ideal : (Ty.real .unitInterval).denote Carrier.Base.base} (small : radius < 1)
    (related : BoundedValueRel profile (.log .unitInterval radius) actual ideal) :
    BoundedValueRel profile (.real .unitInterval (radius / (1 - radius))) actual ideal := by
  cases related with
  | log represented holds close =>
      exact BoundedValueRel.real represented holds (close.toRealClose_unit small ideal.property.2)

/-- Extract the element-level relation at any coordinate from a uniform tensor budget. -/
theorem BoundedValueRel.uniformTensor_at {profile : Identity.ProfileKey} {shape : Shape}
    {element : Ty} {budget : ErrorBudget element}
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)}
    {ideal : (Ty.tensor shape element).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.uniformTensor shape budget) actual ideal)
    (index : Shape.Index shape) :
    BoundedValueRel profile budget (actual index) (ideal index) := by
  cases related with
  | uniformTensor entries => exact entries index

/-- Convert an `O(1)`-size uniform tensor budget to the general indexed tensor budget. -/
@[trust_claim] theorem BoundedValueRel.uniformTensor_to_tensor {profile : Identity.ProfileKey}
    {shape : Shape} {element : Ty} {budget : ErrorBudget element}
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)}
    {ideal : (Ty.tensor shape element).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.uniformTensor shape budget) actual ideal) :
    BoundedValueRel profile (.tensor shape (fun _ => budget)) actual ideal := by
  cases related with
  | uniformTensor entries => exact BoundedValueRel.tensor entries

/-- Compress a constant indexed tensor budget to an `O(1)`-size uniform tensor budget. -/
@[trust_claim] theorem BoundedValueRel.tensor_const_to_uniform {profile : Identity.ProfileKey}
    {shape : Shape} {element : Ty} {budget : ErrorBudget element}
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)}
    {ideal : (Ty.tensor shape element).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.tensor shape (fun _ => budget)) actual ideal) :
    BoundedValueRel profile (.uniformTensor shape budget) actual ideal := by
  cases related with
  | tensor entries => exact BoundedValueRel.uniformTensor entries

/-- Map any elementwise budget conversion across a uniform tensor in `O(1)` proof size. -/
@[trust_claim] theorem BoundedValueRel.uniformTensor_map {profile : Identity.ProfileKey}
    {shape : Shape} {element : Ty} {first second : ErrorBudget element}
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape element)}
    {ideal : (Ty.tensor shape element).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.uniformTensor shape first) actual ideal)
    (convert : ∀ a x, BoundedValueRel profile first a x → BoundedValueRel profile second a x) :
    BoundedValueRel profile (.uniformTensor shape second) actual ideal := by
  cases related with
  | uniformTensor entries =>
      exact BoundedValueRel.uniformTensor fun index => convert _ _ (entries index)

/-- Convert a uniform `[0, 1]` multiplicative ratio tensor budget to a uniform `L∞` additive
tensor budget without unfolding coordinates. -/
@[trust_claim] theorem BoundedValueRel.uniformTensor_unit_ratio_to_real
    {profile : Identity.ProfileKey} {shape : Shape} {lo hi : Rat}
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape (.real .unitInterval))}
    {ideal : (Ty.tensor shape (.real .unitInterval)).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.uniformTensor shape (.ratio .unitInterval lo hi))
      actual ideal) :
    BoundedValueRel profile (.uniformTensor shape (.real .unitInterval (max (1 - lo) (hi - 1))))
      actual ideal :=
  related.uniformTensor_map fun _ _ entry => entry.unit_ratio_to_real

/-- Convert a uniform `[0, 1]` log-ratio tensor budget to a uniform `L∞` additive tensor budget
without unfolding coordinates. -/
@[trust_claim] theorem BoundedValueRel.uniformTensor_unit_log_to_real
    {profile : Identity.ProfileKey} {shape : Shape} {radius : Rat} (small : radius < 1)
    {actual : ProfileSemantics.ProfileValue profile (.tensor shape (.real .unitInterval))}
    {ideal : (Ty.tensor shape (.real .unitInterval)).denote Carrier.Base.base}
    (related : BoundedValueRel profile (.uniformTensor shape (.log .unitInterval radius))
      actual ideal) :
    BoundedValueRel profile (.uniformTensor shape (.real .unitInterval (radius / (1 - radius))))
      actual ideal :=
  related.uniformTensor_map fun _ _ entry => entry.unit_log_to_real small

end RePPL.Execution.Error.ValueRelations
