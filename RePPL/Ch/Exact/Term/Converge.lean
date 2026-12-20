module

public import RePPL.Ch.Exact.Term
meta import Trust.Claim

@[expose] public section

/-! # Enclosures converge

A term's enclosure at precision `bits` shrinks to its real as `bits` grows,
provided the term never asks an operation at the edge of its domain: every
divisor and every clamped value is nonzero, and every `log` and `sqrt`
argument is positive. `Regular` names that condition, and
`encloseAt_converges` proves the enclosures then exist from some precision on
and become as narrow as any positive rational.

The proof goes by induction on the term, from Probability's width bounds for each
operation. A product needs bounds on its factors' sizes, and these come from
any one enclosure: a narrower interval holding the same real lies within one
of it. A divisor's enclosure leaves zero once it is narrower than the
divisor's distance from zero.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite.Expression

open Probability.Real Probability.Measure.Real Probability.Real.Construction
open Probability.Analysis.Enclosure

/-- The terms whose enclosures converge: no operation sits at the edge of its
domain. -/
def _root_.RePPL.Ch.Exact.Term.Expression.Regular : Exact.Term.Expression → Prop
  | Exact.Term.Expression.rat _ | Exact.Term.Expression.pi => True
  | Exact.Term.Expression.add left right | Exact.Term.Expression.sub left right | Exact.Term.Expression.mul left right =>
      Regular left ∧ Regular right
  | Exact.Term.Expression.div left right =>
      Regular left ∧ Regular right ∧ right.denote ≠ Dedekind.zero
  | Exact.Term.Expression.neg value | Exact.Term.Expression.exp value => Regular value
  | Exact.Term.Expression.clamp value => Regular value ∧ value.denote ≠ Dedekind.zero
  | Exact.Term.Expression.log value | Exact.Term.Expression.sqrt value =>
      Regular value ∧ Dedekind.lt Dedekind.zero value.denote
  | Exact.Term.Expression.symbol _ _ => False

/-- A property of precisions that holds from some precision on. -/
def _root_.RePPL.Ch.Exact.Term.Expression.Eventually (property : Nat → Prop) : Prop :=
  ∃ start, ∀ bits, start ≤ bits → property bits

theorem _root_.RePPL.Ch.Exact.Term.Expression.Eventually.and {first second : Nat → Prop} :
    Exact.Term.Expression.Eventually first →
      Exact.Term.Expression.Eventually second →
      Exact.Term.Expression.Eventually fun bits => first bits ∧ second bits
  | ⟨left, holds⟩, ⟨right, also⟩ =>
      ⟨max left right,
        fun bits above =>
          ⟨holds bits (Nat.le_trans (Nat.le_max_left _ _) above),
            also bits (Nat.le_trans (Nat.le_max_right _ _) above)⟩⟩

theorem _root_.RePPL.Ch.Exact.Term.Expression.Eventually.mono {first second : Nat → Prop}
    (implies : ∀ bits, first bits → second bits) :
    Exact.Term.Expression.Eventually first → Exact.Term.Expression.Eventually second
  | ⟨start, holds⟩ => ⟨start, fun bits above => implies bits (holds bits above)⟩

/-- The enclosures of a term exist from some precision on and become narrower
than any positive rational. -/
def _root_.RePPL.Ch.Exact.Term.Expression.Shrinks (term : Exact.Term.Expression) : Prop :=
  ∀ tolerance : Rat,
    0 < tolerance → Exact.Term.Expression.Eventually fun bits =>
      ∃ enclosure,
        Exact.Term.Expression.encloseAt bits term = some enclosure ∧ enclosure.width < tolerance

/-! ### Rational facts -/

private theorem _root_.RePPL.Ch.Exact.Term.Expression.div_positive {numerator denominator : Rat}
    (numeratorPositive : 0 < numerator) (denominatorPositive : 0 < denominator) :
    0 < numerator / denominator := by
  rw [Rat.div_def]
  exact Rat.mul_pos numeratorPositive (Rat.inv_pos.mpr denominatorPositive)

/-- A width below `tolerance / (bound + 1)` times a size at most `bound` is
below the tolerance. -/
private theorem _root_.RePPL.Ch.Exact.Term.Expression.product_small
    {width size bound tolerance : Rat} (widthNonnegative : 0 ≤ width) (sizeBound : size ≤ bound)
    (boundNonnegative : 0 ≤ bound) (narrow : width < tolerance / (bound + 1)) :
    width * size < tolerance := by
  have positive : (0 : Rat) < bound + 1 := by grind
  have scaled := (Rat.lt_div_iff positive).mp narrow
  have grown := Rat.mul_le_mul_of_nonneg_left (show size ≤ bound + 1 by grind) widthNonnegative
  grind

/-- Every rational lies below some natural. -/
private theorem _root_.RePPL.Ch.Exact.Term.Expression.nat_above (value : Rat) :
    ∃ count : Nat, value ≤ count := by
  refine ⟨value.ceil.toNat, ?_⟩
  have ceiling := @Rat.le_ceil value
  have counted : (value.ceil : Rat) ≤ ((value.ceil.toNat : Int) : Rat) := by
    exact_mod_cast Int.self_le_toNat _
  have cast : ((value.ceil.toNat : Int) : Rat) = (value.ceil.toNat : Rat) := Rat.intCast_natCast _
  exact Rat.le_trans ceiling (cast ▸ counted)

/-- A grid step times a constant is eventually below any positive rational. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.Expression.grid_small (constant : Rat)
    {tolerance : Rat} (positive : 0 < tolerance) :
    Exact.Term.Expression.Eventually fun bits => constant / scale bits < tolerance := by
  obtain ⟨count, counted⟩ := Exact.Term.Expression.nat_above (constant / tolerance)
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
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.Expression.magnitude_le
    {reference enclosure : Interval} {value : Carrier} (inReference : reference.Contains value)
    (inside : enclosure.Contains value) (narrow : enclosure.width ≤ 1) :
    enclosure.magnitude ≤ reference.magnitude + 1 := by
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
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.Expression.Shrinks.bounded
    {term : Exact.Term.Expression} (shrinks : Exact.Term.Expression.Shrinks term) :
    ∃ bound : Rat,
      0 ≤ bound ∧
        ∀ bits enclosure,
          Exact.Term.Expression.encloseAt bits term = some enclosure →
            enclosure.width ≤ 1 →
            enclosure.magnitude ≤ bound := by
  obtain ⟨start, holds⟩ := shrinks 1 (by decide)
  obtain ⟨reference, found, _⟩ := holds start (Nat.le_refl _)
  refine ⟨reference.magnitude + 1,
    by have := reference.magnitude_nonnegative; grind, fun bits enclosure enclosed narrow => ?_⟩
  exact Exact.Term.Expression.magnitude_le (Exact.Term.Expression.encloseAt_sound start term found)
    (Exact.Term.Expression.encloseAt_sound bits term enclosed) narrow

/-- A nonzero real is a positive rational away from zero. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.Expression.away_from_zero {value : Carrier}
    (nonzero : value ≠ Dedekind.zero) :
    ∃ gap : Rat,
      0 < gap ∧
        (Dedekind.lt (Dedekind.selection.ofRat gap) value ∨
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
theorem _root_.RePPL.Ch.Exact.Term.Expression.lo_above {enclosure : Interval} {value : Carrier}
    {gap : Rat} (inside : enclosure.Contains value)
    (above : Dedekind.lt (Dedekind.selection.ofRat gap) value)
    (narrow : enclosure.width < gap / 2) : gap / 2 < enclosure.lo := by
  have : gap < enclosure.hi :=
    (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_lt_of_le above inside.2)
  unfold Interval.width at narrow
  grind

/-- An interval narrower than half a positive gap that holds a real below the
negated gap lies below the negated half gap. -/
theorem _root_.RePPL.Ch.Exact.Term.Expression.hi_below {enclosure : Interval} {value : Carrier}
    {gap : Rat} (inside : enclosure.Contains value)
    (below : Dedekind.lt value (Dedekind.selection.ofRat (-gap)))
    (narrow : enclosure.width < gap / 2) : enclosure.hi < -(gap / 2) := by
  have : enclosure.lo < -gap :=
    (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_le_of_lt inside.1 below)
  unfold Interval.width at narrow
  grind

/-! ### Each operation -/

private theorem _root_.RePPL.Ch.Exact.Term.Expression.three_positive : (0 : Rat) < 3 := by
  decide
private theorem _root_.RePPL.Ch.Exact.Term.Expression.two_positive : (0 : Rat) < 2 := by
  decide

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_rat (value : Rat) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.rat value) :=
  fun _ positive => ⟨0, fun _ _ => ⟨_, rfl, by rw [Interval.width_point]; exact positive⟩⟩

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_pi :
    Exact.Term.Expression.Shrinks Exact.Term.Expression.pi :=
  fun tolerance positive =>
    (Exact.Term.Expression.grid_small 3 positive).mono fun bits grid =>
      ⟨_, rfl, by have := Interval.width_pi_le bits; grind⟩

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_neg {value : Exact.Term.Expression}
    (shrinks : Exact.Term.Expression.Shrinks value) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.neg value) :=
  fun tolerance positive =>
    (shrinks tolerance positive).mono fun bits ⟨enclosure, found, narrow⟩ =>
      ⟨enclosure.neg,
        by simp only [Exact.Term.Expression.encloseAt, found]; rfl,
        by rw [Interval.width_neg]; exact narrow⟩

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_add {left right : Exact.Term.Expression}
    (leftShrinks : Exact.Term.Expression.Shrinks left)
    (rightShrinks : Exact.Term.Expression.Shrinks right) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.add left right) := by
  intro tolerance positive
  have third := Exact.Term.Expression.div_positive positive Exact.Term.Expression.three_positive
  refine ((leftShrinks _ third).and
      ((rightShrinks _ third).and (Exact.Term.Expression.grid_small 2 third))).mono
    ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [Exact.Term.Expression.encloseAt, firstFound, secondFound]; rfl, ?_⟩
  have rounded := Interval.width_round_le bits (first.add second)
  rw [Interval.width_add] at rounded
  grind

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_sub {left right : Exact.Term.Expression}
    (leftShrinks : Exact.Term.Expression.Shrinks left)
    (rightShrinks : Exact.Term.Expression.Shrinks right) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.sub left right) := by
  intro tolerance positive
  have third := Exact.Term.Expression.div_positive positive Exact.Term.Expression.three_positive
  refine ((leftShrinks _ third).and
      ((rightShrinks _ third).and (Exact.Term.Expression.grid_small 2 third))).mono
    ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [Exact.Term.Expression.encloseAt, firstFound, secondFound]; rfl, ?_⟩
  have rounded := Interval.width_round_le bits (first.sub second)
  rw [Interval.width_sub] at rounded
  grind

/-- The rounded product of two intervals is narrow when each is narrow against
the other's size bound. -/
private theorem _root_.RePPL.Ch.Exact.Term.Expression.product_narrow {first second : Interval}
    {firstBound secondBound tolerance : Rat} (bits : Nat) (firstNonnegative : 0 ≤ firstBound)
    (secondNonnegative : 0 ≤ secondBound) (firstSize : first.magnitude ≤ firstBound)
    (secondSize : second.magnitude ≤ secondBound)
    (firstNarrow : first.width < tolerance / 3 / (secondBound + 1))
    (secondNarrow : second.width < tolerance / 3 / (firstBound + 1))
    (grid : 2 / scale bits < tolerance / 3) :
    ((first.mul second).round bits).width < tolerance := by
  have rounded := Interval.width_round_le bits (first.mul second)
  have product := Interval.width_mul_le first second
  have one := Exact.Term.Expression.product_small first.width_nonnegative secondSize
    secondNonnegative firstNarrow
  have other := Exact.Term.Expression.product_small second.width_nonnegative firstSize
    firstNonnegative secondNarrow
  grind

private theorem _root_.RePPL.Ch.Exact.Term.Expression.min_positive {first second : Rat}
    (firstPositive : 0 < first) (secondPositive : 0 < second) : 0 < min first second := by
  grind

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_mul {left right : Exact.Term.Expression}
    (leftShrinks : Exact.Term.Expression.Shrinks left)
    (rightShrinks : Exact.Term.Expression.Shrinks right) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.mul left right) := by
  intro tolerance positive
  obtain ⟨leftBound, leftNonnegative, leftSized⟩ := leftShrinks.bounded
  obtain ⟨rightBound, rightNonnegative, rightSized⟩ := rightShrinks.bounded
  have third := Exact.Term.Expression.div_positive positive Exact.Term.Expression.three_positive
  have leftTolerance := Exact.Term.Expression.min_positive (show (0 : Rat) < 1 by decide)
    (Exact.Term.Expression.div_positive third (show (0 : Rat) < rightBound + 1 by grind))
  have rightTolerance := Exact.Term.Expression.min_positive (show (0 : Rat) < 1 by decide)
    (Exact.Term.Expression.div_positive third (show (0 : Rat) < leftBound + 1 by grind))
  refine ((leftShrinks _ leftTolerance).and
      ((rightShrinks _ rightTolerance).and (Exact.Term.Expression.grid_small 2 third))).mono
    ?_
  rintro bits
    ⟨⟨first, firstFound, firstNarrow⟩, ⟨second, secondFound, secondNarrow⟩, grid⟩
  refine ⟨_, by simp only [Exact.Term.Expression.encloseAt, firstFound, secondFound]; rfl, ?_⟩
  exact Exact.Term.Expression.product_narrow bits leftNonnegative rightNonnegative
    (leftSized bits first firstFound
      (by grind)) (rightSized bits second secondFound (by grind)) (by grind) (by grind) grid

/-- A divisor's inverse enclosures exist from some precision on, are of bounded
size, and become narrower than any positive rational. -/
private theorem _root_.RePPL.Ch.Exact.Term.Expression.inverse_shrinks
    {divisor : Exact.Term.Expression} (shrinks : Exact.Term.Expression.Shrinks divisor)
    (nonzero : divisor.denote ≠ Dedekind.zero) :
    ∃ bound : Rat,
      0 ≤ bound ∧
        ∀ tolerance : Rat,
          0 < tolerance → Exact.Term.Expression.Eventually fun bits =>
            ∃ enclosure inverse,
              Exact.Term.Expression.encloseAt bits divisor = some enclosure ∧
                enclosure.inv? = some inverse ∧
                inverse.width < tolerance ∧
                inverse.magnitude ≤ bound := by
  obtain ⟨gap, gapPositive, side⟩ := Exact.Term.Expression.away_from_zero nonzero
  have half : 0 < gap / 2 :=
    Exact.Term.Expression.div_positive gapPositive Exact.Term.Expression.two_positive
  have floor : 0 < gap / 2 * (gap / 2) := Rat.mul_pos half half
  -- From any enclosure narrower than half the gap, the inverse exists and its
  -- width times `(gap / 2)^2` is at most the enclosure's width.
  have inverts : ∀ bits enclosure,
      Exact.Term.Expression.encloseAt bits divisor = some enclosure →
        enclosure.width < gap / 2 →
        ∃ inverse,
          enclosure.inv? = some inverse ∧
            inverse.width * (gap / 2 * (gap / 2)) ≤ enclosure.width := by
    intro bits enclosure found narrow
    have inside := Exact.Term.Expression.encloseAt_sound bits divisor found
    have ordered := enclosure.ordered
    cases computed : enclosure.inv? with
    | none =>
        exfalso
        unfold Interval.inv? at computed
        rcases side with above | below
        · have := Exact.Term.Expression.lo_above inside above narrow
          rw [dite_eq_left (by grind)] at computed
          cases computed
        · have := Exact.Term.Expression.hi_below inside below narrow
          rw [dite_eq_right (by grind), dite_eq_left (by grind)] at computed
          cases computed
    | some inverse =>
        refine ⟨inverse, rfl, ?_⟩
        have exact := Interval.width_inv computed
        have widthNonnegative := inverse.width_nonnegative
        have bounded : gap / 2 * (gap / 2) ≤ enclosure.lo * enclosure.hi := by
          rcases side with above | below
          · have low := Exact.Term.Expression.lo_above inside above narrow
            have first := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt low) (Rat.le_of_lt half)
            have second := Rat.mul_le_mul_of_nonneg_left (show gap / 2 ≤ enclosure.hi by grind)
              (show 0 ≤ enclosure.lo by grind)
            grind
          · have high := Exact.Term.Expression.hi_below inside below narrow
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
    (Exact.Term.Expression.encloseAt_sound start divisor referenceFound)
  refine ⟨referenceInverse.magnitude + 1,
    by have := referenceInverse.magnitude_nonnegative; grind, fun tolerance positive => ?_⟩
  have target := Exact.Term.Expression.min_positive (show (0 : Rat) < 1 by decide) positive
  refine (shrinks (min (gap / 2) (min 1 tolerance * (gap / 2 * (gap / 2))))
      (Exact.Term.Expression.min_positive half (Rat.mul_pos target floor))).mono
    ?_
  rintro bits ⟨enclosure, found, narrow⟩
  obtain ⟨inverse, computed, scaled⟩ := inverts bits enclosure found (by grind)
  have smaller : inverse.width * (gap / 2 * (gap / 2)) <
      min 1 tolerance * (gap / 2 * (gap / 2)) := by grind
  have narrowInverse := Rat.lt_of_mul_lt_mul_right smaller (Rat.le_of_lt floor)
  refine ⟨enclosure, inverse, found, computed, by grind, ?_⟩
  exact Exact.Term.Expression.magnitude_le referenceInside
    (Interval.Contains.inv computed (Exact.Term.Expression.encloseAt_sound bits divisor found))
    (by grind)

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_div {left right : Exact.Term.Expression}
    (leftShrinks : Exact.Term.Expression.Shrinks left)
    (rightShrinks : Exact.Term.Expression.Shrinks right) (nonzero : right.denote ≠ Dedekind.zero) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.div left right) := by
  intro tolerance positive
  obtain ⟨leftBound, leftNonnegative, leftSized⟩ := leftShrinks.bounded
  obtain ⟨inverseBound, inverseNonnegative, inverses⟩ := Exact.Term.Expression.inverse_shrinks rightShrinks nonzero
  have third := Exact.Term.Expression.div_positive positive Exact.Term.Expression.three_positive
  have leftTolerance := Exact.Term.Expression.min_positive (show (0 : Rat) < 1 by decide)
    (Exact.Term.Expression.div_positive third (show (0 : Rat) < inverseBound + 1 by grind))
  have inverseTolerance :=
    Exact.Term.Expression.div_positive third (show (0 : Rat) < leftBound + 1 by grind)
  refine ((leftShrinks _ leftTolerance).and
      ((inverses _ inverseTolerance).and (Exact.Term.Expression.grid_small 2 third))).mono
    ?_
  rintro bits ⟨⟨first, firstFound, firstNarrow⟩,
    ⟨second, inverse, secondFound, computed, inverseNarrow, inverseSize⟩, grid⟩
  refine ⟨(first.mul inverse).round bits, ?_, ?_⟩
  · simp only [Exact.Term.Expression.encloseAt, firstFound, secondFound, bind, Option.bind,
      Interval.div?, computed]
    rfl
  exact Exact.Term.Expression.product_narrow bits leftNonnegative inverseNonnegative
    (leftSized bits first firstFound (by grind)) inverseSize (by grind) inverseNarrow grid

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_clamp {value : Exact.Term.Expression}
    (shrinks : Exact.Term.Expression.Shrinks value) (nonzero : value.denote ≠ Dedekind.zero) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.clamp value) := by
  intro tolerance positive
  obtain ⟨gap, gapPositive, side⟩ := Exact.Term.Expression.away_from_zero nonzero
  have half : 0 < gap / 2 :=
    Exact.Term.Expression.div_positive gapPositive Exact.Term.Expression.two_positive
  refine (shrinks _ (Exact.Term.Expression.min_positive half positive)).mono ?_
  rintro bits ⟨enclosure, found, narrow⟩
  have inside := Exact.Term.Expression.encloseAt_sound bits value found
  have ordered := enclosure.ordered
  rcases side with above | below
  · have low := Exact.Term.Expression.lo_above inside above (by grind)
    refine ⟨enclosure, ?_, by grind⟩
    simp only [Exact.Term.Expression.encloseAt, found, bind, Option.bind]
    rw [ite_eq_left (by grind)]
  · have high := Exact.Term.Expression.hi_below inside below (by grind)
    refine ⟨Interval.point 0, ?_, by rw [Interval.width_point]; exact positive⟩
    simp only [Exact.Term.Expression.encloseAt, found, bind, Option.bind]
    rw [ite_eq_right (by grind), ite_eq_left (by grind)]

/-- A positive real is above a positive rational. -/
private theorem _root_.RePPL.Ch.Exact.Term.Expression.positive_gap {value : Carrier}
    (positive : Dedekind.lt Dedekind.zero value) :
    ∃ gap : Rat, 0 < gap ∧ Dedekind.lt (Dedekind.selection.ofRat gap) value := by
  rw [← Dedekind.ofRat_zero] at positive
  obtain ⟨gap, below, above⟩ := Dedekind.exists_rational_between positive
  exact ⟨gap, (Dedekind.ofRat_lt_iff _ _).mp below, above⟩

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_log {value : Exact.Term.Expression}
    (shrinks : Exact.Term.Expression.Shrinks value)
    (positive : Dedekind.lt Dedekind.zero value.denote) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.log value) := by
  intro tolerance tolerancePositive
  obtain ⟨gap, gapPositive, above⟩ := Exact.Term.Expression.positive_gap positive
  have half : 0 < gap / 2 :=
    Exact.Term.Expression.div_positive gapPositive Exact.Term.Expression.two_positive
  have halfTolerance :=
    Exact.Term.Expression.div_positive tolerancePositive Exact.Term.Expression.two_positive
  refine ((shrinks _ (Exact.Term.Expression.min_positive half (Rat.mul_pos halfTolerance half))).and
      (Exact.Term.Expression.grid_small 3 halfTolerance)).mono
    ?_
  rintro bits ⟨⟨enclosure, found, narrow⟩, grid⟩
  have inside := Exact.Term.Expression.encloseAt_sound bits value found
  have low := Exact.Term.Expression.lo_above inside above (by grind)
  have lowPositive : 0 < enclosure.lo := by grind
  cases computed : enclosure.log? bits with
  | none =>
      exfalso
      unfold Interval.log? at computed
      rw [dite_eq_left lowPositive] at computed
      cases computed
  | some result =>
      refine ⟨result,
        by simp only [Exact.Term.Expression.encloseAt, found, Option.bind, computed], ?_⟩
      have bound := Interval.width_log_le computed
      have grown := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt low) (Rat.le_of_lt halfTolerance)
      have quotient : enclosure.width / enclosure.lo < tolerance / 2 :=
        (Rat.div_lt_iff lowPositive).mpr (by grind)
      grind

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_sqrt {value : Exact.Term.Expression}
    (shrinks : Exact.Term.Expression.Shrinks value)
    (positive : Dedekind.lt Dedekind.zero value.denote) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.sqrt value) := by
  intro tolerance tolerancePositive
  obtain ⟨gap, gapPositive, above⟩ := Exact.Term.Expression.positive_gap positive
  have half : 0 < gap / 2 :=
    Exact.Term.Expression.div_positive gapPositive Exact.Term.Expression.two_positive
  have third :=
    Exact.Term.Expression.div_positive tolerancePositive Exact.Term.Expression.three_positive
  have square : 0 < tolerance / 3 * (tolerance / 3) / 2 :=
    Exact.Term.Expression.div_positive (Rat.mul_pos third third) Exact.Term.Expression.two_positive
  obtain ⟨start, fine⟩ := Exact.Term.Expression.grid_small 2 square
  refine ((shrinks _ (Exact.Term.Expression.min_positive half square)).and
        (Exact.Term.Expression.grid_small 2 third)).and
      ⟨start, fun bits above => fine (2 * bits) (by omega)⟩ |>.mono
    ?_
  rintro bits ⟨⟨⟨enclosure, found, narrow⟩, grid⟩, fourth⟩
  have inside := Exact.Term.Expression.encloseAt_sound bits value found
  have low := Exact.Term.Expression.lo_above inside above (by grind)
  cases computed : enclosure.sqrt? bits with
  | none =>
      exfalso
      unfold Interval.sqrt? at computed
      rw [ite_eq_left (by grind)] at computed
      cases computed
  | some result =>
      refine ⟨result,
        by simp only [Exact.Term.Expression.encloseAt, found, Option.bind, computed], ?_⟩
      have power : ((4 ^ bits : Nat) : Rat) = scale (2 * bits) := by
        unfold scale
        rw [Nat.pow_mul]
      have bound :=
        Interval.width_sqrt_le computed (Rat.le_of_lt third) (bound := tolerance / 3)
          (by rw [power]; grind)
      grind

theorem _root_.RePPL.Ch.Exact.Term.Expression.shrinks_exp {value : Exact.Term.Expression}
    (shrinks : Exact.Term.Expression.Shrinks value) :
    Exact.Term.Expression.Shrinks (Exact.Term.Expression.exp value) := by
  intro tolerance positive
  obtain ⟨bound, nonnegative, sized⟩ := shrinks.bounded
  obtain ⟨ceiling, exceeds⟩ := Dedekind.exists_nat_upper
    (Probability.Analysis.exp (Dedekind.selection.ofRat bound))
  have halfTolerance :=
    Exact.Term.Expression.div_positive positive Exact.Term.Expression.two_positive
  have share :=
    Exact.Term.Expression.div_positive halfTolerance (show (0 : Rat) < ceiling + 1 by grind)
  have quarter := Exact.Term.Expression.div_positive share Exact.Term.Expression.two_positive
  refine ((shrinks _
        (Exact.Term.Expression.min_positive (show (0 : Rat) < 1 by decide) quarter)).and
      ((Exact.Term.Expression.grid_small 1 quarter).and
        (Exact.Term.Expression.grid_small 2 halfTolerance))).mono
    ?_
  rintro bits ⟨⟨enclosure, found, narrow⟩, step, grid⟩
  refine ⟨_, by simp only [Exact.Term.Expression.encloseAt, found]; rfl, ?_⟩
  have scalePositive := scale_positive bits
  have stepPositive : 0 < 1 / scale bits :=
    Exact.Term.Expression.div_positive (by decide) scalePositive
  have high : enclosure.hi ≤ bound := by
    have := sized bits enclosure found (by grind)
    unfold Interval.magnitude at this
    grind
  have growth : Dedekind.le (Probability.Analysis.exp (Dedekind.selection.ofRat enclosure.hi))
      (Dedekind.selection.ofRat (ceiling : Rat)) :=
    Dedekind.le_trans (Probability.Analysis.exp_monotone ((Dedekind.ofRat_le_iff _ _).mpr high))
      exceeds
  have spread : Dedekind.le Dedekind.zero
      (Dedekind.selection.ofRat (enclosure.width + 1 / scale bits)) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff _ _).mpr (by have := enclosure.width_nonnegative; grind)
  have real := Dedekind.le_trans (Interval.width_exp_le bits enclosure)
    (Dedekind.add_le_add (Dedekind.mul_le_mul_nonnegative_right growth spread) (Dedekind.le_refl _))
  rw [← Dedekind.ofRat_mul, ← Dedekind.ofRat_add] at real
  have rational := (Dedekind.ofRat_le_iff _ _).mp real
  have product :=
    Exact.Term.Expression.product_small (size := (ceiling : Rat)) (bound := (ceiling : Rat))
      (tolerance := tolerance / 2)
      (show 0 ≤ enclosure.width + 1 / scale bits by have := enclosure.width_nonnegative; grind)
      Rat.le_refl (by exact_mod_cast Nat.zero_le _) (by grind)
  grind

/-- The enclosures of a regular term exist from some precision on and become
narrower than any positive rational. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.Expression.encloseAt_converges :
    (term : Exact.Term.Expression) →
      Exact.Term.Expression.Regular term →
      Exact.Term.Expression.Shrinks term
  | Exact.Term.Expression.rat value, _ => Exact.Term.Expression.shrinks_rat value
  | Exact.Term.Expression.pi, _ => Exact.Term.Expression.shrinks_pi
  | Exact.Term.Expression.add left right, ⟨leftRegular, rightRegular⟩ =>
      Exact.Term.Expression.shrinks_add (encloseAt_converges left leftRegular)
        (encloseAt_converges right rightRegular)
  | Exact.Term.Expression.sub left right, ⟨leftRegular, rightRegular⟩ =>
      Exact.Term.Expression.shrinks_sub (encloseAt_converges left leftRegular)
        (encloseAt_converges right rightRegular)
  | Exact.Term.Expression.mul left right, ⟨leftRegular, rightRegular⟩ =>
      Exact.Term.Expression.shrinks_mul (encloseAt_converges left leftRegular)
        (encloseAt_converges right rightRegular)
  | Exact.Term.Expression.div left right, ⟨leftRegular, rightRegular, nonzero⟩ =>
      Exact.Term.Expression.shrinks_div (encloseAt_converges left leftRegular)
        (encloseAt_converges right rightRegular) nonzero
  | Exact.Term.Expression.neg value, regular =>
      Exact.Term.Expression.shrinks_neg (encloseAt_converges value regular)
  | Exact.Term.Expression.exp value, regular =>
      Exact.Term.Expression.shrinks_exp (encloseAt_converges value regular)
  | Exact.Term.Expression.clamp value, ⟨regular, nonzero⟩ =>
      Exact.Term.Expression.shrinks_clamp (encloseAt_converges value regular) nonzero
  | Exact.Term.Expression.log value, ⟨regular, positive⟩ =>
      Exact.Term.Expression.shrinks_log (encloseAt_converges value regular) positive
  | Exact.Term.Expression.sqrt value, ⟨regular, positive⟩ =>
      Exact.Term.Expression.shrinks_sqrt (encloseAt_converges value regular) positive
  | Exact.Term.Expression.symbol _ _, irregular => irregular.elim

/-! ### Deciding regularity -/

end RePPL.Ch.Finite.Expression
