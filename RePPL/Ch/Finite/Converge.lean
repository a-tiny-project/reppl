import RePPL.Ch.Finite.Term
import Trust.Claim

/-! # Enclosures converge

A term's enclosure at precision `bits` shrinks to its real as `bits` grows,
provided the term never asks an operation at the edge of its domain: every
divisor and every clamped value is nonzero, and every `log` and `sqrt`
argument is positive. `Regular` names that condition, and
`encloseAt_converges` proves the enclosures then exist from some precision on
and become as narrow as any positive rational.

The proof goes by induction on the term, from Problib's width bounds for each
operation. A product needs bounds on its factors' sizes, and these come from
any one enclosure: a narrower interval holding the same real lies within one
of it. A divisor's enclosure leaves zero once it is narrower than the
divisor's distance from zero.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite.Term

open Problib.Real Problib.Measure.Real Problib.Real.Construction
open Problib.Analysis.Enclosure

/-- The terms whose enclosures converge: no operation sits at the edge of its
domain. -/
def Regular : Term → Prop
  | rat _ | pi => True
  | add left right | sub left right | mul left right => Regular left ∧ Regular right
  | div left right => Regular left ∧ Regular right ∧ right.denote ≠ Dedekind.zero
  | neg value | exp value => Regular value
  | clamp value => Regular value ∧ value.denote ≠ Dedekind.zero
  | log value | sqrt value => Regular value ∧ Dedekind.lt Dedekind.zero value.denote
  | symbol _ _ => False

/-- A property of precisions that holds from some precision on. -/
def Eventually (property : Nat → Prop) : Prop :=
  ∃ start, ∀ bits, start ≤ bits → property bits

theorem Eventually.and {first second : Nat → Prop} :
    Eventually first → Eventually second → Eventually fun bits => first bits ∧ second bits
  | ⟨left, holds⟩, ⟨right, also⟩ =>
      ⟨max left right, fun bits above =>
        ⟨holds bits (Nat.le_trans (Nat.le_max_left _ _) above),
          also bits (Nat.le_trans (Nat.le_max_right _ _) above)⟩⟩

theorem Eventually.mono {first second : Nat → Prop}
    (implies : ∀ bits, first bits → second bits) :
    Eventually first → Eventually second
  | ⟨start, holds⟩ => ⟨start, fun bits above => implies bits (holds bits above)⟩

/-- The enclosures of a term exist from some precision on and become narrower
than any positive rational. -/
def Shrinks (term : Term) : Prop :=
  ∀ tolerance : Rat, 0 < tolerance →
    Eventually fun bits => ∃ enclosure, encloseAt bits term = some enclosure ∧
      enclosure.width < tolerance

/-! ### Rational facts -/

private theorem div_positive {numerator denominator : Rat} (numeratorPositive : 0 < numerator)
    (denominatorPositive : 0 < denominator) : 0 < numerator / denominator := by
  rw [Rat.div_def]
  exact Rat.mul_pos numeratorPositive (Rat.inv_pos.mpr denominatorPositive)

/-- A width below `tolerance / (bound + 1)` times a size at most `bound` is
below the tolerance. -/
private theorem product_small {width size bound tolerance : Rat} (widthNonnegative : 0 ≤ width)
    (sizeBound : size ≤ bound) (boundNonnegative : 0 ≤ bound)
    (narrow : width < tolerance / (bound + 1)) : width * size < tolerance := by
  have positive : (0 : Rat) < bound + 1 := by grind
  have scaled := (Rat.lt_div_iff positive).mp narrow
  have grown := Rat.mul_le_mul_of_nonneg_left (show size ≤ bound + 1 by grind) widthNonnegative
  grind

/-- Every rational lies below some natural. -/
private theorem nat_above (value : Rat) : ∃ count : Nat, value ≤ count := by
  refine ⟨value.ceil.toNat, ?_⟩
  have ceiling := @Rat.le_ceil value
  have counted : (value.ceil : Rat) ≤ ((value.ceil.toNat : Int) : Rat) := by
    exact_mod_cast Int.self_le_toNat _
  have cast : ((value.ceil.toNat : Int) : Rat) = (value.ceil.toNat : Rat) := Rat.intCast_natCast _
  exact Rat.le_trans ceiling (cast ▸ counted)

/-- A grid step times a constant is eventually below any positive rational. -/
@[trust_claim] theorem grid_small (constant : Rat) {tolerance : Rat} (positive : 0 < tolerance) :
    Eventually fun bits => constant / scale bits < tolerance := by
  obtain ⟨count, counted⟩ := nat_above (constant / tolerance)
  refine ⟨count, fun bits above => ?_⟩
  have scalePositive := scale_positive bits
  apply (Rat.div_lt_iff scalePositive).mpr
  have counts : (count : Rat) ≤ (bits : Rat) := Rat.natCast_le_natCast.mpr above
  have power : (bits : Rat) < scale bits := by
    unfold scale
    exact_mod_cast Nat.lt_two_pow_self
  have quotient : constant / tolerance < scale bits := by grind
  have product := (Rat.div_lt_iff positive).mp quotient
  grind

/-! ### Sizes and distances from zero -/

/-- An interval no wider than one that holds the same real as `reference` lies
within one of the reference's endpoints. -/
@[trust_claim] theorem magnitude_le {reference enclosure : Interval} {value : Carrier}
    (inReference : reference.Contains value) (inside : enclosure.Contains value)
    (narrow : enclosure.width ≤ 1) : enclosure.magnitude ≤ reference.magnitude + 1 := by
  have below : enclosure.lo ≤ reference.hi :=
    (Dedekind.ofRat_le_iff _ _).mp (Dedekind.le_trans inside.1 inReference.2)
  have above : reference.lo ≤ enclosure.hi :=
    (Dedekind.ofRat_le_iff _ _).mp (Dedekind.le_trans inReference.1 inside.2)
  have := enclosure.ordered
  have := reference.ordered
  unfold Interval.magnitude
  unfold Interval.width at narrow
  grind

/-- A term whose enclosures shrink has enclosures of bounded size once they
are at most one wide. -/
@[trust_claim] theorem Shrinks.bounded {term : Term} (shrinks : Shrinks term) :
    ∃ bound : Rat, 0 ≤ bound ∧ ∀ bits enclosure, encloseAt bits term = some enclosure →
      enclosure.width ≤ 1 → enclosure.magnitude ≤ bound := by
  obtain ⟨start, holds⟩ := shrinks 1 (by decide)
  obtain ⟨reference, found, _⟩ := holds start (Nat.le_refl _)
  refine ⟨reference.magnitude + 1, by have := reference.magnitude_nonnegative; grind,
    fun bits enclosure enclosed narrow => ?_⟩
  exact magnitude_le (encloseAt_sound start term found) (encloseAt_sound bits term enclosed)
    narrow

/-- A nonzero real is a positive rational away from zero. -/
@[trust_claim] theorem away_from_zero {value : Carrier} (nonzero : value ≠ Dedekind.zero) :
    ∃ gap : Rat, 0 < gap ∧ (Dedekind.lt (Dedekind.selection.ofRat gap) value ∨
      Dedekind.lt value (Dedekind.selection.ofRat (-gap))) := by
  rcases Dedekind.le_total value Dedekind.zero with nonpositive | nonnegative
  · have negative : Dedekind.lt value Dedekind.zero := Dedekind.lt_of_not_le fun reverse =>
      nonzero (Dedekind.le_antisymm nonpositive reverse)
    rw [← Dedekind.ofRat_zero] at negative
    obtain ⟨rational, below, above⟩ := Dedekind.exists_rational_between negative
    have : rational < 0 := (Dedekind.ofRat_lt_iff _ _).mp above
    exact ⟨-rational, by grind, .inr (by rwa [Rat.neg_neg])⟩
  · have positive : Dedekind.lt Dedekind.zero value := Dedekind.lt_of_not_le fun reverse =>
      nonzero (Dedekind.le_antisymm reverse nonnegative)
    rw [← Dedekind.ofRat_zero] at positive
    obtain ⟨rational, below, above⟩ := Dedekind.exists_rational_between positive
    exact ⟨rational, (Dedekind.ofRat_lt_iff _ _).mp below, .inl above⟩

/-- An interval narrower than half a positive gap that holds a real above the
gap lies above half the gap. -/
theorem lo_above {enclosure : Interval} {value : Carrier} {gap : Rat}
    (inside : enclosure.Contains value) (above : Dedekind.lt (Dedekind.selection.ofRat gap) value)
    (narrow : enclosure.width < gap / 2) : gap / 2 < enclosure.lo := by
  have : gap < enclosure.hi :=
    (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_lt_of_le above inside.2)
  unfold Interval.width at narrow
  grind

/-- An interval narrower than half a positive gap that holds a real below the
negated gap lies below the negated half gap. -/
theorem hi_below {enclosure : Interval} {value : Carrier} {gap : Rat}
    (inside : enclosure.Contains value)
    (below : Dedekind.lt value (Dedekind.selection.ofRat (-gap)))
    (narrow : enclosure.width < gap / 2) : enclosure.hi < -(gap / 2) := by
  have : enclosure.lo < -gap :=
    (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_le_of_lt inside.1 below)
  unfold Interval.width at narrow
  grind

/-! ### Each operation -/

private theorem three_positive : (0 : Rat) < 3 := by decide
private theorem two_positive : (0 : Rat) < 2 := by decide

theorem shrinks_rat (value : Rat) : Shrinks (rat value) := fun _ positive =>
  ⟨0, fun _ _ => ⟨_, rfl, by rw [Interval.width_point]; exact positive⟩⟩

theorem shrinks_pi : Shrinks pi := fun tolerance positive =>
  (grid_small 3 positive).mono fun bits grid =>
    ⟨_, rfl, by have := Interval.width_pi_le bits; grind⟩

theorem shrinks_neg {value : Term} (shrinks : Shrinks value) : Shrinks (neg value) :=
  fun tolerance positive =>
    (shrinks tolerance positive).mono fun bits ⟨enclosure, found, narrow⟩ =>
    ⟨enclosure.neg, by simp only [encloseAt, found]; rfl,
      by rw [Interval.width_neg]; exact narrow⟩

theorem shrinks_add {left right : Term} (leftShrinks : Shrinks left)
    (rightShrinks : Shrinks right) : Shrinks (add left right) := by
  intro tolerance positive
  have third := div_positive positive three_positive
  refine ((leftShrinks _ third).and ((rightShrinks _ third).and (grid_small 2 third))).mono ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [encloseAt, firstFound, secondFound]; rfl, ?_⟩
  have rounded := Interval.width_round_le bits (first.add second)
  rw [Interval.width_add] at rounded
  grind

theorem shrinks_sub {left right : Term} (leftShrinks : Shrinks left)
    (rightShrinks : Shrinks right) : Shrinks (sub left right) := by
  intro tolerance positive
  have third := div_positive positive three_positive
  refine ((leftShrinks _ third).and ((rightShrinks _ third).and (grid_small 2 third))).mono ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [encloseAt, firstFound, secondFound]; rfl, ?_⟩
  have rounded := Interval.width_round_le bits (first.sub second)
  rw [Interval.width_sub] at rounded
  grind

/-- The rounded product of two intervals is narrow when each is narrow against
the other's size bound. -/
private theorem product_narrow {first second : Interval} {firstBound secondBound tolerance : Rat}
    (bits : Nat) (firstNonnegative : 0 ≤ firstBound) (secondNonnegative : 0 ≤ secondBound)
    (firstSize : first.magnitude ≤ firstBound) (secondSize : second.magnitude ≤ secondBound)
    (firstNarrow : first.width < tolerance / 3 / (secondBound + 1))
    (secondNarrow : second.width < tolerance / 3 / (firstBound + 1))
    (grid : 2 / scale bits < tolerance / 3) :
    ((first.mul second).round bits).width < tolerance := by
  have rounded := Interval.width_round_le bits (first.mul second)
  have product := Interval.width_mul_le first second
  have one := product_small first.width_nonnegative secondSize secondNonnegative firstNarrow
  have other := product_small second.width_nonnegative firstSize firstNonnegative secondNarrow
  grind

private theorem min_positive {first second : Rat} (firstPositive : 0 < first)
    (secondPositive : 0 < second) : 0 < min first second := by
  grind

theorem shrinks_mul {left right : Term} (leftShrinks : Shrinks left)
    (rightShrinks : Shrinks right) : Shrinks (mul left right) := by
  intro tolerance positive
  obtain ⟨leftBound, leftNonnegative, leftSized⟩ := leftShrinks.bounded
  obtain ⟨rightBound, rightNonnegative, rightSized⟩ := rightShrinks.bounded
  have third := div_positive positive three_positive
  have leftTolerance := min_positive (show (0 : Rat) < 1 by decide)
    (div_positive third (show (0 : Rat) < rightBound + 1 by grind))
  have rightTolerance := min_positive (show (0 : Rat) < 1 by decide)
    (div_positive third (show (0 : Rat) < leftBound + 1 by grind))
  refine ((leftShrinks _ leftTolerance).and ((rightShrinks _ rightTolerance).and
    (grid_small 2 third))).mono ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [encloseAt, firstFound, secondFound]; rfl, ?_⟩
  exact product_narrow bits leftNonnegative rightNonnegative
    (leftSized bits first firstFound (by grind)) (rightSized bits second secondFound (by grind))
    (by grind) (by grind) grid

/-- A divisor's inverse enclosures exist from some precision on, are of bounded
size, and become narrower than any positive rational. -/
private theorem inverse_shrinks {divisor : Term} (shrinks : Shrinks divisor)
    (nonzero : divisor.denote ≠ Dedekind.zero) :
    ∃ bound : Rat, 0 ≤ bound ∧ ∀ tolerance : Rat, 0 < tolerance →
      Eventually fun bits => ∃ enclosure inverse, encloseAt bits divisor = some enclosure ∧
        enclosure.inv? = some inverse ∧ inverse.width < tolerance ∧
        inverse.magnitude ≤ bound := by
  obtain ⟨gap, gapPositive, side⟩ := away_from_zero nonzero
  have half : 0 < gap / 2 := div_positive gapPositive two_positive
  have floor : 0 < gap / 2 * (gap / 2) := Rat.mul_pos half half
  -- From any enclosure narrower than half the gap, the inverse exists and its
  -- width times `(gap / 2)^2` is at most the enclosure's width.
  have inverts : ∀ bits enclosure, encloseAt bits divisor = some enclosure →
      enclosure.width < gap / 2 → ∃ inverse, enclosure.inv? = some inverse ∧
        inverse.width * (gap / 2 * (gap / 2)) ≤ enclosure.width := by
    intro bits enclosure found narrow
    have inside := encloseAt_sound bits divisor found
    have ordered := enclosure.ordered
    cases computed : enclosure.inv? with
    | none =>
        exfalso
        unfold Interval.inv? at computed
        rcases side with above | below
        · have := lo_above inside above narrow
          rw [dite_eq_left (by grind)] at computed
          cases computed
        · have := hi_below inside below narrow
          rw [dite_eq_right (by grind), dite_eq_left (by grind)] at computed
          cases computed
    | some inverse =>
        refine ⟨inverse, rfl, ?_⟩
        have exact := Interval.width_inv computed
        have widthNonnegative := inverse.width_nonnegative
        have bounded : gap / 2 * (gap / 2) ≤ enclosure.lo * enclosure.hi := by
          rcases side with above | below
          · have low := lo_above inside above narrow
            have first := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt low) (Rat.le_of_lt half)
            have second := Rat.mul_le_mul_of_nonneg_left (show gap / 2 ≤ enclosure.hi by grind)
              (show 0 ≤ enclosure.lo by grind)
            grind
          · have high := hi_below inside below narrow
            have first := Rat.mul_le_mul_of_nonneg_right (show gap / 2 ≤ -enclosure.lo by grind)
              (Rat.le_of_lt half)
            have second := Rat.mul_le_mul_of_nonneg_left (show gap / 2 ≤ -enclosure.hi by grind)
              (show 0 ≤ -enclosure.lo by grind)
            grind
        have scaled := Rat.mul_le_mul_of_nonneg_left bounded widthNonnegative
        grind
  -- A reference inverse bounds the size of every narrower one.
  obtain ⟨start, holds⟩ := shrinks (gap / 2) half
  obtain ⟨reference, referenceFound, referenceNarrow⟩ := holds start (Nat.le_refl _)
  obtain ⟨referenceInverse, referenceComputed, _⟩ :=
    inverts start reference referenceFound referenceNarrow
  have referenceInside := Interval.Contains.inv referenceComputed
    (encloseAt_sound start divisor referenceFound)
  refine ⟨referenceInverse.magnitude + 1,
    by have := referenceInverse.magnitude_nonnegative; grind, fun tolerance positive => ?_⟩
  have target := min_positive (show (0 : Rat) < 1 by decide) positive
  refine (shrinks (min (gap / 2) (min 1 tolerance * (gap / 2 * (gap / 2))))
    (min_positive half (Rat.mul_pos target floor))).mono ?_
  rintro bits ⟨enclosure, found, narrow⟩
  obtain ⟨inverse, computed, scaled⟩ := inverts bits enclosure found (by grind)
  have smaller : inverse.width * (gap / 2 * (gap / 2)) < min 1 tolerance * (gap / 2 * (gap / 2)) :=
    by grind
  have narrowInverse := Rat.lt_of_mul_lt_mul_right smaller (Rat.le_of_lt floor)
  refine ⟨enclosure, inverse, found, computed, by grind, ?_⟩
  exact magnitude_le referenceInside
    (Interval.Contains.inv computed (encloseAt_sound bits divisor found)) (by grind)

theorem shrinks_div {left right : Term} (leftShrinks : Shrinks left)
    (rightShrinks : Shrinks right) (nonzero : right.denote ≠ Dedekind.zero) :
    Shrinks (div left right) := by
  intro tolerance positive
  obtain ⟨leftBound, leftNonnegative, leftSized⟩ := leftShrinks.bounded
  obtain ⟨inverseBound, inverseNonnegative, inverses⟩ := inverse_shrinks rightShrinks nonzero
  have third := div_positive positive three_positive
  have leftTolerance := min_positive (show (0 : Rat) < 1 by decide)
    (div_positive third (show (0 : Rat) < inverseBound + 1 by grind))
  have inverseTolerance := div_positive third (show (0 : Rat) < leftBound + 1 by grind)
  refine ((leftShrinks _ leftTolerance).and ((inverses _ inverseTolerance).and
    (grid_small 2 third))).mono ?_
  rintro bits ⟨⟨first, firstFound, firstNarrow⟩,
    ⟨second, inverse, secondFound, computed, inverseNarrow, inverseSize⟩, grid⟩
  refine ⟨(first.mul inverse).round bits, ?_, ?_⟩
  · simp only [encloseAt, firstFound, secondFound, bind, Option.bind, Interval.div?, computed]
    rfl
  exact product_narrow bits leftNonnegative inverseNonnegative
    (leftSized bits first firstFound (by grind)) inverseSize (by grind) inverseNarrow grid

theorem shrinks_clamp {value : Term} (shrinks : Shrinks value)
    (nonzero : value.denote ≠ Dedekind.zero) : Shrinks (clamp value) := by
  intro tolerance positive
  obtain ⟨gap, gapPositive, side⟩ := away_from_zero nonzero
  have half : 0 < gap / 2 := div_positive gapPositive two_positive
  refine (shrinks _ (min_positive half positive)).mono ?_
  rintro bits ⟨enclosure, found, narrow⟩
  have inside := encloseAt_sound bits value found
  have ordered := enclosure.ordered
  rcases side with above | below
  · have low := lo_above inside above (by grind)
    refine ⟨enclosure, ?_, by grind⟩
    simp only [encloseAt, found, bind, Option.bind]
    rw [ite_eq_left (by grind)]
  · have high := hi_below inside below (by grind)
    refine ⟨Interval.point 0, ?_, by rw [Interval.width_point]; exact positive⟩
    simp only [encloseAt, found, bind, Option.bind]
    rw [ite_eq_right (by grind), ite_eq_left (by grind)]

/-- A positive real is above a positive rational. -/
private theorem positive_gap {value : Carrier} (positive : Dedekind.lt Dedekind.zero value) :
    ∃ gap : Rat, 0 < gap ∧ Dedekind.lt (Dedekind.selection.ofRat gap) value := by
  rw [← Dedekind.ofRat_zero] at positive
  obtain ⟨gap, below, above⟩ := Dedekind.exists_rational_between positive
  exact ⟨gap, (Dedekind.ofRat_lt_iff _ _).mp below, above⟩

theorem shrinks_log {value : Term} (shrinks : Shrinks value)
    (positive : Dedekind.lt Dedekind.zero value.denote) : Shrinks (log value) := by
  intro tolerance tolerancePositive
  obtain ⟨gap, gapPositive, above⟩ := positive_gap positive
  have half : 0 < gap / 2 := div_positive gapPositive two_positive
  have halfTolerance := div_positive tolerancePositive two_positive
  refine ((shrinks _ (min_positive half (Rat.mul_pos halfTolerance half))).and
    (grid_small 3 halfTolerance)).mono ?_
  rintro bits ⟨⟨enclosure, found, narrow⟩, grid⟩
  have inside := encloseAt_sound bits value found
  have low := lo_above inside above (by grind)
  have lowPositive : 0 < enclosure.lo := by grind
  cases computed : enclosure.log? bits with
  | none =>
      exfalso
      unfold Interval.log? at computed
      rw [dite_eq_left lowPositive] at computed
      cases computed
  | some result =>
      refine ⟨result, by simp only [encloseAt, found, Option.bind, computed], ?_⟩
      have bound := Interval.width_log_le computed
      have grown := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt low)
        (Rat.le_of_lt halfTolerance)
      have quotient : enclosure.width / enclosure.lo < tolerance / 2 :=
        (Rat.div_lt_iff lowPositive).mpr (by grind)
      grind

theorem shrinks_sqrt {value : Term} (shrinks : Shrinks value)
    (positive : Dedekind.lt Dedekind.zero value.denote) : Shrinks (sqrt value) := by
  intro tolerance tolerancePositive
  obtain ⟨gap, gapPositive, above⟩ := positive_gap positive
  have half : 0 < gap / 2 := div_positive gapPositive two_positive
  have third := div_positive tolerancePositive three_positive
  have square : 0 < tolerance / 3 * (tolerance / 3) / 2 :=
    div_positive (Rat.mul_pos third third) two_positive
  obtain ⟨start, fine⟩ := grid_small 2 square
  refine ((shrinks _ (min_positive half square)).and (grid_small 2 third)).and
    ⟨start, fun bits above => fine (2 * bits) (by omega)⟩ |>.mono ?_
  rintro bits ⟨⟨⟨enclosure, found, narrow⟩, grid⟩, fourth⟩
  have inside := encloseAt_sound bits value found
  have low := lo_above inside above (by grind)
  cases computed : enclosure.sqrt? bits with
  | none =>
      exfalso
      unfold Interval.sqrt? at computed
      rw [ite_eq_left (by grind)] at computed
      cases computed
  | some result =>
      refine ⟨result, by simp only [encloseAt, found, Option.bind, computed], ?_⟩
      have power : ((4 ^ bits : Nat) : Rat) = scale (2 * bits) := by
        unfold scale
        rw [Nat.pow_mul]
      have bound := Interval.width_sqrt_le computed (Rat.le_of_lt third)
        (bound := tolerance / 3) (by rw [power]; grind)
      grind

theorem shrinks_exp {value : Term} (shrinks : Shrinks value) : Shrinks (exp value) := by
  intro tolerance positive
  obtain ⟨bound, nonnegative, sized⟩ := shrinks.bounded
  obtain ⟨ceiling, exceeds⟩ := Dedekind.exists_nat_upper
    (Problib.Analysis.exp (Dedekind.selection.ofRat bound))
  have halfTolerance := div_positive positive two_positive
  have share := div_positive halfTolerance (show (0 : Rat) < ceiling + 1 by grind)
  have quarter := div_positive share two_positive
  refine ((shrinks _ (min_positive (show (0 : Rat) < 1 by decide) quarter)).and
    ((grid_small 1 quarter).and (grid_small 2 halfTolerance))).mono ?_
  rintro bits ⟨⟨enclosure, found, narrow⟩, step, grid⟩
  refine ⟨_, by simp only [encloseAt, found]; rfl, ?_⟩
  have scalePositive := scale_positive bits
  have stepPositive : 0 < 1 / scale bits := div_positive (by decide) scalePositive
  have high : enclosure.hi ≤ bound := by
    have := sized bits enclosure found (by grind)
    unfold Interval.magnitude at this
    grind
  have growth : Dedekind.le (Problib.Analysis.exp (Dedekind.selection.ofRat enclosure.hi))
      (Dedekind.selection.ofRat (ceiling : Rat)) :=
    Dedekind.le_trans (Problib.Analysis.exp_monotone ((Dedekind.ofRat_le_iff _ _).mpr high))
      exceeds
  have spread : Dedekind.le Dedekind.zero
      (Dedekind.selection.ofRat (enclosure.width + 1 / scale bits)) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff _ _).mpr (by have := enclosure.width_nonnegative; grind)
  have real := Dedekind.le_trans (Interval.width_exp_le bits enclosure)
    (Dedekind.add_le_add (Dedekind.mul_le_mul_nonnegative_right growth spread)
      (Dedekind.le_refl _))
  rw [← Dedekind.ofRat_mul, ← Dedekind.ofRat_add] at real
  have rational := (Dedekind.ofRat_le_iff _ _).mp real
  have product := product_small (size := (ceiling : Rat)) (bound := (ceiling : Rat))
    (tolerance := tolerance / 2)
    (show 0 ≤ enclosure.width + 1 / scale bits by have := enclosure.width_nonnegative; grind)
    Rat.le_refl (by exact_mod_cast Nat.zero_le _) (by grind)
  grind

/-- The enclosures of a regular term exist from some precision on and become
narrower than any positive rational. -/
@[trust_claim] theorem encloseAt_converges : (term : Term) → Regular term → Shrinks term
  | rat value, _ => shrinks_rat value
  | pi, _ => shrinks_pi
  | add left right, ⟨leftRegular, rightRegular⟩ =>
      shrinks_add (encloseAt_converges left leftRegular) (encloseAt_converges right rightRegular)
  | sub left right, ⟨leftRegular, rightRegular⟩ =>
      shrinks_sub (encloseAt_converges left leftRegular) (encloseAt_converges right rightRegular)
  | mul left right, ⟨leftRegular, rightRegular⟩ =>
      shrinks_mul (encloseAt_converges left leftRegular) (encloseAt_converges right rightRegular)
  | div left right, ⟨leftRegular, rightRegular, nonzero⟩ =>
      shrinks_div (encloseAt_converges left leftRegular) (encloseAt_converges right rightRegular)
        nonzero
  | neg value, regular => shrinks_neg (encloseAt_converges value regular)
  | exp value, regular => shrinks_exp (encloseAt_converges value regular)
  | clamp value, ⟨regular, nonzero⟩ => shrinks_clamp (encloseAt_converges value regular) nonzero
  | log value, ⟨regular, positive⟩ => shrinks_log (encloseAt_converges value regular) positive
  | sqrt value, ⟨regular, positive⟩ => shrinks_sqrt (encloseAt_converges value regular) positive
  | symbol _ _, irregular => irregular.elim

/-! ### Deciding regularity -/

/-- Whether an enclosure at the evaluator's precision lies strictly on one side
of zero. -/
def apartFromZero? (term : Term) : Bool :=
  match enclose? term with
  | some enclosure => decide (0 < enclosure.lo) || decide (enclosure.hi < 0)
  | none => false

/-- Whether an enclosure at the evaluator's precision lies strictly above zero. -/
def aboveZero? (term : Term) : Bool :=
  match enclose? term with
  | some enclosure => decide (0 < enclosure.lo)
  | none => false

/-- A sufficient check of `Regular`: every divisor and clamped value has an
enclosure apart from zero, and every `log` and `sqrt` argument one above it. -/
def regular? : Term → Bool
  | rat _ | pi => true
  | add left right | sub left right | mul left right => regular? left && regular? right
  | div left right => regular? left && regular? right && apartFromZero? right
  | neg value | exp value => regular? value
  | clamp value => regular? value && apartFromZero? value
  | log value | sqrt value => regular? value && aboveZero? value
  | symbol _ _ => false

theorem apartFromZero?_sound {term : Term} (apart : apartFromZero? term = true) :
    term.denote ≠ Dedekind.zero := by
  unfold apartFromZero? at apart
  split at apart
  · rename_i enclosure found
    have inside := enclose?_sound term found
    intro zero
    rw [zero] at inside
    rcases Bool.or_eq_true_iff.mp apart with positive | negative
    · have below := (Dedekind.ofRat_lt_iff _ _).mpr (of_decide_eq_true positive)
      rw [Dedekind.ofRat_zero] at below
      exact Dedekind.not_le_of_lt below inside.1
    · have above := (Dedekind.ofRat_lt_iff _ _).mpr (of_decide_eq_true negative)
      rw [Dedekind.ofRat_zero] at above
      exact Dedekind.not_le_of_lt above inside.2
  · cases apart

theorem aboveZero?_sound {term : Term} (above : aboveZero? term = true) :
    Dedekind.lt Dedekind.zero term.denote := by
  unfold aboveZero? at above
  split at above
  · rename_i enclosure found
    have inside := enclose?_sound term found
    have below := (Dedekind.ofRat_lt_iff _ _).mpr (of_decide_eq_true above)
    rw [Dedekind.ofRat_zero] at below
    exact Dedekind.lt_of_lt_of_le below inside.1
  · cases above

@[trust_claim] theorem regular?_sound : (term : Term) → regular? term = true → Regular term
  | rat _, _ | pi, _ => trivial
  | add left right, checked | sub left right, checked | mul left right, checked => by
      have both := Bool.and_eq_true_iff.mp checked
      exact ⟨regular?_sound left both.1, regular?_sound right both.2⟩
  | div left right, checked => by
      have all := Bool.and_eq_true_iff.mp checked
      have both := Bool.and_eq_true_iff.mp all.1
      exact ⟨regular?_sound left both.1, regular?_sound right both.2,
        apartFromZero?_sound all.2⟩
  | neg value, checked | exp value, checked => regular?_sound value checked
  | clamp value, checked => by
      have both := Bool.and_eq_true_iff.mp checked
      exact ⟨regular?_sound value both.1, apartFromZero?_sound both.2⟩
  | log value, checked | sqrt value, checked => by
      have both := Bool.and_eq_true_iff.mp checked
      exact ⟨regular?_sound value both.1, aboveZero?_sound both.2⟩
  | symbol _ _, checked => by cases checked

end RePPL.Ch.Finite.Term
