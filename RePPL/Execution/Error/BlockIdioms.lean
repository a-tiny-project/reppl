module

public import RePPL.Execution.Error.TensorBounds
public import Probability.Analysis.Sqrt
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # Block-level enclosures for correlated idioms and compact affine forms

Proves scale- and shift-respecting block-level error enclosures parameterized by
`FloatSpec` and `OpULPSpec` for:

- Max-shifted `logsumexp` (`m + log (∑_i exp (x_i - m))`), exploiting exact shift
  invariance so `m` cancels identically, `x_i - m ≤ 0` avoids overflow, and the
  shifted sum sits at least at `1` (both scale-free `LogClose` and subnormal-tolerant
  `OpULPSpec` variants).
- Max-shifted `softmax` (`exp (x_i - m) / ∑_j exp (x_j - m)`), combining exact
  shift invariance with floor-free `LogClose` / `RatioClose` quotient laws to
  produce both multiplicative and uniform `[0, 1]` `L∞` additive enclosures.
- `RMSNorm` (`x_i / sqrt (mean (x^2) + eps)`) and `LayerNorm`
  (`(x_i - μ) / sqrt (var (x) + eps)`), exploiting the explicit `eps > 0` floor
  and a rational `RatioClose.sqrt` lemma for `O(1)`-size `L∞` bounds whenever
  variance rounding stays below `eps`.
- Compact `AffineForm` arithmetic over finite noise-symbol lists, proving exact
  `x - x` correlation cancellation up to rounding slack. -/

set_option autoImplicit false

namespace RePPL.Execution.Error.BlockIdioms

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Domain
open RePPL.Choir.Binary64 RePPL.Choir.Binary64.Format
open RePPL.Execution.Identity RePPL.Execution.ProfileSemantics
open RePPL.Execution.Error.FloatInstructionLaws
open RePPL.Execution.Error.ValueRelations
open RePPL.Execution.Error.CombineTrees
open RePPL.Execution.Error.QuotientBounds
open RePPL.Execution.Error.TensorBounds
open Probability.Real Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Real

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_max_nonneg {a b : Rat} (ha : 0 ≤ a) : 0 ≤ max a b :=
  Rat.le_trans ha (rat_le_max_left a b)

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-! ### List-sum algebra helpers -/

/-- Factor a constant multiplier out of a Dedekind `listSum`. -/
@[trust_claim] theorem listSum_scale (c : DomainReal) : ∀ xs : List DomainReal,
    additiveLaws.listSum (xs.map (Dedekind.mul c)) = Dedekind.mul c (additiveLaws.listSum xs)
  | [] => by
      simp only [List.map_nil, additiveLaws.listSum_nil, mul_zero]
  | head :: tail => by
      simp only [List.map_cons, additiveLaws.listSum_cons, listSum_scale c tail, mul_add]

/-- A sum of nonnegative Dedekind reals is nonnegative. -/
@[trust_claim] theorem listSum_nonneg : ∀ xs : List DomainReal,
    (∀ x ∈ xs, le zero x) → le zero (additiveLaws.listSum xs)
  | [], _ => le_refl zero
  | head :: tail, nonneg => by
      simp only [additiveLaws.listSum_cons]
      have hHead := nonneg head (List.Mem.head tail)
      have hTail := listSum_nonneg tail fun y mem => nonneg y (List.Mem.tail head mem)
      have sum := add_le_add hHead hTail
      rwa [add_zero] at sum

/-- Every member of a list of nonnegative reals lies at or below its sum. -/
@[trust_claim] theorem le_listSum_of_mem : ∀ {x : DomainReal} {xs : List DomainReal},
    x ∈ xs → (∀ y ∈ xs, le zero y) → le x (additiveLaws.listSum xs)
  | _, [], mem, _ => nomatch mem
  | x, head :: tail, mem, nonneg => by
      simp only [additiveLaws.listSum_cons]
      rcases List.mem_cons.mp mem with rfl | tailMem
      · have hTail := listSum_nonneg tail fun y hy => nonneg y (List.Mem.tail x hy)
        have raised := add_le_add (le_refl x) hTail
        rwa [add_zero] at raised
      · have hHead := nonneg head (List.Mem.head tail)
        have hTail := le_listSum_of_mem tailMem fun y hy => nonneg y (List.Mem.tail head hy)
        have raised := add_le_add hHead hTail
        rwa [zero_add] at raised

/-- A list of nonnegative reals with a positive member has a strictly positive sum. -/
@[trust_claim] theorem listSum_pos_of_mem {x : DomainReal} {xs : List DomainReal}
    (mem : x ∈ xs) (xPos : lt zero x) (nonneg : ∀ y ∈ xs, le zero y) :
    lt zero (additiveLaws.listSum xs) :=
  lt_of_lt_of_le xPos (le_listSum_of_mem mem nonneg)

/-- Upper bound for a list sum whose elements are all at most `bound`. -/
@[trust_claim] theorem listSum_le_uniform {α : Type} (entries : List α)
    (f : α → DomainReal) {bound : Rat}
    (each : ∀ a ∈ entries, le (f a) (selection.ofRat bound)) :
    le (additiveLaws.listSum (entries.map f))
      (selection.ofRat ((entries.length : Rat) * bound)) := by
  induction entries with
  | nil =>
      simp only [List.map_nil, additiveLaws.listSum_nil, List.length_nil,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, ofRat_zero]
      exact le_refl zero
  | cons head tail ih =>
      simp only [List.map_cons, additiveLaws.listSum_cons, List.length_cons]
      have step := add_le_add (each head (List.Mem.head tail))
        (ih fun a mem => each a (List.Mem.tail head mem))
      have ratEq : bound + (tail.length : Rat) * bound =
          ((tail.length + 1 : Nat) : Rat) * bound := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rw [← ofRat_add, ratEq] at step
      exact step

/-! ### Ratio bounds for floored positive quantities and square roots -/

/-- Any additive `RealClose δ a x` on a value bounded below by `floor > 0` with `δ < floor`
immediately yields a rational multiplicative `RatioClose`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RatioClose.of_realClose_floor
    {δ floor : Rat} {a x : DomainReal}
    (close : RealClose δ a x) (floorPos : 0 < floor) (aboveFloor : le (selection.ofRat floor) x)
    (margin : δ < floor) :
    RatioClose (1 - δ / floor) (1 + δ / floor) a x := by
  have ratioNonneg : 0 ≤ δ / floor := rat_div_nonneg close.1 floorPos
  have ratioLtOne : δ / floor < 1 :=
    (Rat.div_lt_iff floorPos).mpr (by rw [Rat.one_mul]; exact margin)
  have loPos : 0 < 1 - δ / floor := by grind
  have loLeOne : 1 - δ / floor ≤ 1 := by grind
  have hiGeOne : 1 ≤ 1 + δ / floor := by grind
  have floorPosReal : lt zero (selection.ofRat floor) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr floorPos
  have xNonneg : le zero x := le_of_lt (lt_of_lt_of_le floorPosReal aboveFloor)
  have ratioNonnegReal : le zero (selection.ofRat (δ / floor)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr ratioNonneg
  have scaledFloor : selection.ofRat δ =
      Dedekind.mul (selection.ofRat (δ / floor)) (selection.ofRat floor) := by
    rw [← ofRat_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel floor (by grind), Rat.mul_one]
  have deltaLeScaled : le (selection.ofRat δ) (Dedekind.mul (selection.ofRat (δ / floor)) x) := by
    rw [scaledFloor]
    exact mul_le_mul_nonnegative_left aboveFloor ratioNonnegReal
  refine ⟨loPos, loLeOne, hiGeOne, xNonneg, ?_, ?_⟩
  · have low := close.lower
    have eqLhs : Dedekind.mul (selection.ofRat (1 - δ / floor)) x =
        Dedekind.sub x (Dedekind.mul (selection.ofRat (δ / floor)) x) := by
      rw [ofRat_sub, ofRat_one, sub_mul, one_mul]
    rw [eqLhs]
    real_grind
  · have high := close.upper
    have eqRhs : Dedekind.mul (selection.ofRat (1 + δ / floor)) x =
        Dedekind.add x (Dedekind.mul (selection.ofRat (δ / floor)) x) := by
      rw [ofRat_add, ofRat_one, add_mul, one_mul]
    rw [eqRhs]
    real_grind

/-- Square roots preserve rational `RatioClose` bounds without irrational error radii:
since `lo^2 ≤ lo` for `0 < lo ≤ 1` and `hi ≤ ((1 + hi) / 2)^2` for `1 ≤ hi`,
`RatioClose lo hi a x` implies `RatioClose lo ((1 + hi) / 2) (√a) (√x)`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RatioClose.sqrt
    {lo hi : Rat} {a x : DomainReal} (close : RatioClose lo hi a x) :
    RatioClose lo ((1 + hi) / 2)
      (sqrt (NNReal.ofReal a)).val (sqrt (NNReal.ofReal x)).val := by
  have loPos := close.1
  have loLeOne := close.2.1
  have hiGeOne := close.2.2.1
  have hiHalfGeOne : 1 ≤ (1 + hi) / 2 := by
    apply (Probability.Analysis.Enclosure.le_div_iff_mul_le (by decide : (0 : Rat) < 2)).mpr
    grind
  have loSqLe : lo * lo ≤ lo := by
    have h := Rat.mul_le_mul_of_nonneg_right loLeOne (Rat.le_of_lt loPos)
    rwa [Rat.one_mul] at h
  have hiLeSq : hi ≤ ((1 + hi) / 2) * ((1 + hi) / 2) := by
    have sqNonneg : (0 : Rat) ≤ (hi - 1) * (hi - 1) := by
      rcases @Rat.le_total 0 (hi - 1) with h | h
      · exact Rat.mul_nonneg h h
      · have negNonneg : 0 ≤ -(hi - 1) := by grind
        have prod := Rat.mul_nonneg negNonneg negNonneg
        have eq : (-(hi - 1)) * (-(hi - 1)) = (hi - 1) * (hi - 1) := by grind
        rwa [eq] at prod
    have diffEq : ((1 + hi) / 2) * ((1 + hi) / 2) - hi = ((hi - 1) * (hi - 1)) / 4 := by
      have h4 : (4 : Rat) ≠ 0 := by decide
      rw [Rat.div_def, Rat.div_def]
      have inv2 : (2 : Rat)⁻¹ * (2 : Rat)⁻¹ = (4 : Rat)⁻¹ := by decide +kernel
      calc
        (1 + hi) * 2⁻¹ * ((1 + hi) * 2⁻¹) - hi
            = (1 + hi) * (1 + hi) * (2⁻¹ * 2⁻¹) - hi * (4 * 4⁻¹) := by
                rw [Rat.mul_inv_cancel 4 h4, Rat.mul_one]; grind
        _ = ((1 + hi) * (1 + hi) - 4 * hi) * 4⁻¹ := by rw [inv2]; grind
        _ = (hi - 1) * (hi - 1) * 4⁻¹ := by grind
    have nonnegDiv : 0 ≤ ((hi - 1) * (hi - 1)) / 4 := rat_div_nonneg sqNonneg (by decide)
    grind
  let aNN : NNReal := NNReal.ofReal a
  let xNN : NNReal := NNReal.ofReal x
  have aVal : aNN.val = a := NNReal.toReal_ofReal close.actual_nonneg
  have xVal : xNN.val = x := NNReal.toReal_ofReal close.ideal_nonneg
  let loNN : NNReal := ⟨selection.ofRat lo, by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt loPos)⟩
  let hiNN : NNReal := ⟨selection.ofRat ((1 + hi) / 2), by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_trans (by decide) hiHalfGeOne)⟩
  refine ⟨loPos, loLeOne, hiHalfGeOne, (Probability.Analysis.sqrt xNN).property, ?_, ?_⟩
  · change NNReal.le (NNReal.mul loNN (Probability.Analysis.sqrt xNN))
      (Probability.Analysis.sqrt aNN)
    apply (square_le_iff _ _).mp
    rw [sqrt_square]
    change le (Dedekind.mul (Dedekind.mul (selection.ofRat lo)
        (Probability.Analysis.sqrt xNN).val)
        (Dedekind.mul (selection.ofRat lo) (Probability.Analysis.sqrt xNN).val)) aNN.val
    have sqEq : Dedekind.mul (Dedekind.mul (selection.ofRat lo)
        (Probability.Analysis.sqrt xNN).val)
        (Dedekind.mul (selection.ofRat lo) (Probability.Analysis.sqrt xNN).val) =
        Dedekind.mul (selection.ofRat (lo * lo)) x := by
      rw [ofRat_mul, mul_mul_mul_comm]
      have sx := congrArg Subtype.val (sqrt_square xNN)
      change Dedekind.mul (Probability.Analysis.sqrt xNN).val
        (Probability.Analysis.sqrt xNN).val = xNN.val at sx
      rw [sx, xVal]
    rw [sqEq, aVal]
    exact le_trans (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr loSqLe) close.ideal_nonneg)
      close.2.2.2.2.1
  · change NNReal.le (Probability.Analysis.sqrt aNN)
      (NNReal.mul hiNN (Probability.Analysis.sqrt xNN))
    apply (square_le_iff _ _).mp
    rw [sqrt_square]
    change le aNN.val (Dedekind.mul (Dedekind.mul (selection.ofRat ((1 + hi) / 2))
        (Probability.Analysis.sqrt xNN).val)
      (Dedekind.mul (selection.ofRat ((1 + hi) / 2)) (Probability.Analysis.sqrt xNN).val))
    have sqEq : Dedekind.mul (Dedekind.mul (selection.ofRat ((1 + hi) / 2))
        (Probability.Analysis.sqrt xNN).val)
      (Dedekind.mul (selection.ofRat ((1 + hi) / 2)) (Probability.Analysis.sqrt xNN).val) =
        Dedekind.mul (selection.ofRat (((1 + hi) / 2) * ((1 + hi) / 2))) x := by
      rw [ofRat_mul, mul_mul_mul_comm]
      have sx := congrArg Subtype.val (sqrt_square xNN)
      change Dedekind.mul (Probability.Analysis.sqrt xNN).val
        (Probability.Analysis.sqrt xNN).val = xNN.val at sx
      rw [sx, xVal]
    rw [sqEq, aVal]
    exact le_trans close.2.2.2.2.2
      (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr hiLeSq) close.ideal_nonneg)

/-- Divide a signed `RealClose` numerator by a positive `RatioClose` denominator bounded
below by `sFloor > 0`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RealClose.div_of_ratioClose
    {epsNum mNum loS hiS sFloor : Rat} {a b x y : DomainReal}
    (numClose : RealClose epsNum a x)
    (denClose : RatioClose loS hiS b y)
    (sFloorPos : 0 < sFloor) (aboveFloor : le (selection.ofRat sFloor) y)
    (mNumNonneg : 0 ≤ mNum) (numBound : le (abs x) (selection.ofRat mNum)) :
    RealClose
      (epsNum / (loS * sFloor) + (mNum / sFloor) * max (1 / loS - 1) (1 - 1 / hiS))
      (Dedekind.div a b) (Dedekind.div x y) := by
  have loPos := denClose.1
  have loLeOne := denClose.2.1
  have hiGeOne := denClose.2.2.1
  have hiPos := denClose.hi_pos
  have invLoGeOne : 1 ≤ 1 / loS :=
    (Probability.Analysis.Enclosure.le_div_iff_mul_le loPos).mpr
      (by rw [Rat.one_mul]; exact loLeOne)
  have invHiLeOne : 1 / hiS ≤ 1 :=
    (Probability.Analysis.Enclosure.div_le_iff_le_mul hiPos).mpr
      (by rw [Rat.one_mul]; exact hiGeOne)
  have maxNonneg : 0 ≤ max (1 / loS - 1) (1 - 1 / hiS) :=
    rat_max_nonneg (by grind)
  have sFloorPosReal : lt zero (selection.ofRat sFloor) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr sFloorPos
  have yPos : lt zero y := lt_of_lt_of_le sFloorPosReal aboveFloor
  have bPos : lt zero b := denClose.pos_iff.mpr yPos
  have yNz := nonzero_of_positive yPos
  have bNz := nonzero_of_positive bPos
  have loSFloorPos : 0 < loS * sFloor := Rat.mul_pos loPos sFloorPos
  have loSFloorPosReal : lt zero (selection.ofRat (loS * sFloor)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr loSFloorPos
  have bAbove : le (selection.ofRat (loS * sFloor)) b := by
    rw [ofRat_mul]
    exact le_trans (mul_le_mul_nonnegative_left aboveFloor
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt loPos)))
      denClose.2.2.2.2.1
  have decomp : Dedekind.sub (Dedekind.div a b) (Dedekind.div x y) =
      Dedekind.add (Dedekind.div (Dedekind.sub a x) b)
        (Dedekind.mul (Dedekind.div x y) (Dedekind.sub (Dedekind.div y b) one)) := by
    rw [sub_div, mul_sub, mul_one]
    have prodEq : Dedekind.mul (Dedekind.div x y) (Dedekind.div y b) = Dedekind.div x b := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse, mul_assoc,
        ← mul_assoc (inverse y), inverse_mul_cancel yNz, one_mul]
    rw [prodEq]
    real_grind
  have term1 : le (abs (Dedekind.div (Dedekind.sub a x) b))
      (selection.ofRat (epsNum / (loS * sFloor))) := by
    rw [abs_div, abs_of_nonnegative (le_of_lt bPos), ofRat_div]
    exact le_trans (div_le_div_right bPos numClose.2)
      (div_le_div_of_positive
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr numClose.1) loSFloorPosReal bAbove)
  have xyBound : le (abs (Dedekind.div x y)) (selection.ofRat (mNum / sFloor)) := by
    rw [abs_div, abs_of_nonnegative (le_of_lt yPos), ofRat_div]
    exact le_trans (div_le_div_right yPos numBound)
      (div_le_div_of_positive
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr mNumNonneg) sFloorPosReal aboveFloor)
  have ybBounds : le (selection.ofRat (1 / hiS)) (Dedekind.div y b) ∧
      le (Dedekind.div y b) (selection.ofRat (1 / loS)) := by
    have loPosReal : lt zero (selection.ofRat loS) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr loPos
    have hiPosReal : lt zero (selection.ofRat hiS) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr hiPos
    constructor
    · have step := div_le_div_right (mul_positive hiPosReal bPos) denClose.2.2.2.2.2
      have lhsEq : Dedekind.div b (Dedekind.mul (selection.ofRat hiS) b) =
          selection.ofRat (1 / hiS) := by
        rw [ofRat_div, ofRat_one, div_eq_mul_inverse, div_eq_mul_inverse,
          inverse_mul (nonzero_of_positive hiPosReal) bNz,
          mul_comm (inverse (selection.ofRat hiS)), ← mul_assoc, mul_inverse_cancel bNz]
      have rhsEq : Dedekind.div (Dedekind.mul (selection.ofRat hiS) y)
          (Dedekind.mul (selection.ofRat hiS) b) = Dedekind.div y b := by
        rw [div_eq_mul_inverse, div_eq_mul_inverse,
          inverse_mul (nonzero_of_positive hiPosReal) bNz, mul_mul_mul_comm,
          mul_inverse_cancel (nonzero_of_positive hiPosReal), one_mul]
      rwa [lhsEq, rhsEq] at step
    · have step := div_le_div_right (mul_positive loPosReal bPos) denClose.2.2.2.2.1
      have lhsEq : Dedekind.div (Dedekind.mul (selection.ofRat loS) y)
          (Dedekind.mul (selection.ofRat loS) b) = Dedekind.div y b := by
        rw [div_eq_mul_inverse, div_eq_mul_inverse,
          inverse_mul (nonzero_of_positive loPosReal) bNz, mul_mul_mul_comm,
          mul_inverse_cancel (nonzero_of_positive loPosReal), one_mul]
      have rhsEq : Dedekind.div b (Dedekind.mul (selection.ofRat loS) b) =
          selection.ofRat (1 / loS) := by
        rw [ofRat_div, ofRat_one, div_eq_mul_inverse, div_eq_mul_inverse,
          inverse_mul (nonzero_of_positive loPosReal) bNz,
          mul_comm (inverse (selection.ofRat loS)), ← mul_assoc, mul_inverse_cancel bNz]
      rwa [lhsEq, rhsEq] at step
  have ratioDev : le (abs (Dedekind.sub (Dedekind.div y b) one))
      (selection.ofRat (max (1 / loS - 1) (1 - 1 / hiS))) := by
    apply abs_le.mpr
    constructor
    · have h1 : -(max (1 / loS - 1) (1 - 1 / hiS)) ≤ 1 / hiS - 1 := by
        have := rat_le_max_right (1 / loS - 1) (1 - 1 / hiS); grind
      have h1r := (ofRat_le_iff _ _).mpr h1
      rw [ofRat_neg, ofRat_sub, ofRat_one] at h1r
      have := ybBounds.1
      real_grind
    · have h2 : 1 / loS - 1 ≤ max (1 / loS - 1) (1 - 1 / hiS) :=
        rat_le_max_left (1 / loS - 1) (1 - 1 / hiS)
      have h2r := (ofRat_le_iff _ _).mpr h2
      rw [ofRat_sub, ofRat_one] at h2r
      have := ybBounds.2
      real_grind
  have term2 : le (abs (Dedekind.mul (Dedekind.div x y) (Dedekind.sub (Dedekind.div y b) one)))
      (selection.ofRat ((mNum / sFloor) * max (1 / loS - 1) (1 - 1 / hiS))) := by
    rw [ofRat_mul]
    exact abs_mul_le_of_le xyBound ratioDev
  refine ⟨Rat.add_nonneg (rat_div_nonneg numClose.1 loSFloorPos)
      (Rat.mul_nonneg (rat_div_nonneg mNumNonneg sFloorPos) maxNonneg),
    ?_⟩
  rw [decomp, ofRat_add]
  exact le_trans (abs_add_le _ _) (add_le_add term1 term2)

/-! ### Correlated Idiom 1: `logsumexp` (exact shift invariance + block enclosures) -/

/-- Exact exponential sum `∑_i exp (x_i)` over a tensor shape. -/
noncomputable def exactExpSum (shape : Shape) (x : Shape.Index shape → DomainReal) : DomainReal :=
  Shape.fold Dedekind.add zero fun index => exp (x index)

/-- Exact `logsumexp` `log (∑_i exp (x_i))` over a tensor shape. -/
noncomputable def exactLogSumExp (shape : Shape) (x : Shape.Index shape → DomainReal) : DomainReal :=
  Logarithm.logIntegral (exactExpSum shape x)

/-- For any nonempty shape (witnessed by an index), `exactExpSum` is strictly positive. -/
@[trust_claim] theorem exactExpSum_positive (shape : Shape) (x : Shape.Index shape → DomainReal)
    (witness : Shape.Index shape) : lt zero (exactExpSum shape x) := by
  unfold exactExpSum
  rw [Shape.fold_eq_listSum additiveLaws]
  refine listSum_pos_of_mem (x := exp (x witness)) ?_ (exp_positive _) ?_
  · exact List.mem_map.mpr ⟨witness, Shape.mem_enumerate shape witness, rfl⟩
  · intro y hy
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hy
    exact le_of_lt (exp_positive (x index))

/-- Exact scaling identity: shifting logits by `shift` factors `exp shift` out of `exactExpSum`. -/
@[trust_claim] theorem exactExpSum_eq_shifted (shape : Shape)
    (x : Shape.Index shape → DomainReal) (shift : DomainReal) :
    exactExpSum shape x =
      Dedekind.mul (exp shift) (exactExpSum shape fun index => Dedekind.sub (x index) shift) := by
  unfold exactExpSum
  rw [Shape.fold_eq_listSum additiveLaws, Shape.fold_eq_listSum additiveLaws,
    ← listSum_scale, List.map_map]
  congr 1
  apply List.map_congr_left
  intro index _
  change exp (x index) = Dedekind.mul (exp shift) (exp (Dedekind.sub (x index) shift))
  rw [← exp_add, add_sub_cancel]

/-- In exact arithmetic the shifted formula for `logsumexp` gives the same
result for every shift, including the floating-point maximum `mHat`. Choosing
this shift introduces no error in the ideal computation. -/
@[trust_claim] theorem exactLogSumExp_eq_shifted (shape : Shape)
    (x : Shape.Index shape → DomainReal) (witness : Shape.Index shape) (shift : DomainReal) :
    exactLogSumExp shape x =
      Dedekind.add shift
        (Logarithm.logIntegral (exactExpSum shape fun index => Dedekind.sub (x index) shift)) := by
  unfold exactLogSumExp
  rw [exactExpSum_eq_shifted shape x shift,
    Logarithm.log_mul (exp shift) _ (exp_positive shift)
      (exactExpSum_positive shape _ witness),
    log_exp]

/-- When `shift` dominates every entry `x_i ≤ shift` and equals `x iMax`, every shifted
exponential stays in `(0, 1]` and the shifted sum sits cleanly in `[1, shapeSize shape]`. -/
@[trust_claim] theorem shifted_expSum_bounds {shape : Shape}
    {x : Shape.Index shape → DomainReal} {shift : DomainReal} {iMax : Shape.Index shape}
    (isMax : ∀ index, le (x index) shift) (attained : x iMax = shift) :
    (∀ index, lt zero (exp (Dedekind.sub (x index) shift)) ∧
        le (exp (Dedekind.sub (x index) shift)) one) ∧
      le one (exactExpSum shape fun index => Dedekind.sub (x index) shift) ∧
      le (exactExpSum shape fun index => Dedekind.sub (x index) shift)
        (selection.ofRat (shapeSize shape)) := by
  have eachLe : ∀ index, le (exp (Dedekind.sub (x index) shift)) one := by
    intro index
    have nonpos : le (Dedekind.sub (x index) shift) zero := by
      have := isMax index; real_grind
    rw [← exp_zero]
    exact exp_monotone nonpos
  refine ⟨fun index => ⟨exp_positive _, eachLe index⟩, ?_, ?_⟩
  · unfold exactExpSum
    rw [Shape.fold_eq_listSum additiveLaws]
    have memOne : one ∈ (Shape.enumerate shape).map
        (fun index => exp (Dedekind.sub (x index) shift)) := by
      refine List.mem_map.mpr ⟨iMax, Shape.mem_enumerate shape iMax, ?_⟩
      rw [attained, sub_self, exp_zero]
    exact le_listSum_of_mem memOne fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact le_of_lt (exp_positive _)
  · unfold exactExpSum
    rw [Shape.fold_eq_listSum additiveLaws]
    have bound := listSum_le_uniform (Shape.enumerate shape)
      (fun index => exp (Dedekind.sub (x index) shift)) (bound := 1)
      (fun index _ => by rw [ofRat_one]; exact eachLe index)
    rwa [Rat.mul_one, ← shapeSize_eq_length_enumerate] at bound

/-- Scale-free block enclosure for max-shifted `logsumexp` using `LogClose` / `NonnegLogSumTree`:
given input error `epsX`, shift-subtraction rounding `epsSub`, per-entry `exp` log-error `rExp`,
depth-`d` nonnegative sum tree log-error `rAdd`, `log` additive error `epsLog`, and final
addition error `epsAdd`, the output additive error is `O(1)` in shape size and completely
independent of logit magnitude (e.g., `x_i ≈ 500`). -/
@[trust_claim] theorem logSumExp_block_enclosure {shape : Shape}
    {epsX epsSub rExp rAdd epsLog epsAdd : Rat} {depth : Nat}
    {xHat x shifted expHat : Shape.Index shape → DomainReal}
    {mHat sumHat logHat out : DomainReal}
    (witness : Shape.Index shape)
    (rExpNonneg : 0 ≤ rExp) (rAddNonneg : 0 ≤ rAdd)
    (inputClose : TensorInfClose shape epsX xHat x)
    (shiftSub : ∀ index, RealClose epsSub (shifted index) (Dedekind.sub (xHat index) mHat))
    (expRounded : ∀ index, LogClose rExp (expHat index) (exp (shifted index)))
    (sumTree : NonnegLogSumTree rAdd depth ((Shape.enumerate shape).map expHat) sumHat)
    (logRounded : RealClose epsLog logHat (Logarithm.logIntegral sumHat))
    (addRounded : RealClose epsAdd out (Dedekind.add mHat logHat)) :
    RealClose (epsAdd + (epsLog + ((depth : Rat) * rAdd + (rExp + (epsSub + epsX)))))
      out (exactLogSumExp shape x) := by
  have epsSubNonneg : 0 ≤ epsSub := (shiftSub witness).1
  have expEachClose : TensorLogClose shape (rExp + (epsSub + epsX)) expHat
      (fun index => exp (Dedekind.sub (x index) mHat)) := by
    refine ⟨Rat.add_nonneg rExpNonneg (Rat.add_nonneg epsSubNonneg inputClose.1), fun index => ?_⟩
    have argClose : RealClose (epsSub + epsX) (shifted index) (Dedekind.sub (x index) mHat) :=
      (shiftSub index).trans ((inputClose.2 index).sub (RealClose.refl mHat) |> fun h => by
        simpa only [Rat.add_zero] using h)
    exact (expRounded index).trans (LogClose.exp_of_realClose argClose)
  have sumClose : LogClose ((depth : Rat) * rAdd + (rExp + (epsSub + epsX))) sumHat
      (exactExpSum shape fun index => Dedekind.sub (x index) mHat) :=
    tensorReduceSum_log_bound rAddNonneg expEachClose sumTree
  have logIdealClose : RealClose ((depth : Rat) * rAdd + (rExp + (epsSub + epsX)))
      (Logarithm.logIntegral sumHat)
      (Logarithm.logIntegral (exactExpSum shape fun index => Dedekind.sub (x index) mHat)) :=
    sumClose.log_to_realClose (exactExpSum_positive shape _ witness)
  have logTotal := logRounded.trans logIdealClose
  have shiftedTotal := addRounded.trans ((RealClose.refl mHat).add logTotal |> fun h => by
    simpa only [Rat.zero_add] using h)
  rwa [← exactLogSumExp_eq_shifted shape x witness mHat] at shiftedTotal

/-- Subnormal-tolerant `OpULPSpec` block enclosure for max-shifted `logsumexp`, supporting
formats where strongly negative shifted logits (`x_i - mHat ≪ 0`) flush to zero with
additive slack `η_exp`: because the maximizer contributes `exp(x_{iMax} - mHat) ≥ 1 - epsX`,
the shifted sum stays strictly above `1 - epsX > 0`. -/
@[trust_claim] theorem logSumExp_op_enclosure {shape : Shape} {ops : OpULPSpec}
    {epsX epsSub : Rat} {depth : Nat}
    {xHat x shifted : Shape.Index shape → DomainReal}
    {expOut : Shape.Index shape → Rat} {mHat sumHat : DomainReal} {logOut out : Rat}
    {iMax : Shape.Index shape}
    (epsSubNonneg : 0 ≤ epsSub) (epsSubLtOne : epsSub < 1)
    (inputClose : TensorInfClose shape epsX xHat x)
    (epsXLtOne : epsX < 1)
    (domMax : ∀ index, le (xHat index) mHat)
    (attainedMax : xHat iMax = mHat)
    (shiftSub : ∀ index, RealClose epsSub (shifted index) (Dedekind.sub (xHat index) mHat))
    (expNoOverflow : (1 / (1 - epsSub)) < ops.format.overflowThreshold)
    (expLaws : ∀ index, OpUnaryRoundLaw ops .exp (exp (shifted index)) (expOut index))
    (smallAddDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (sumTree : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth
      ((Shape.enumerate shape).map fun index => selection.ofRat (expOut index)) sumHat)
    (sumErrLtFloor :
      let expCeil : Rat := 1 / (1 - epsSub)
      let expErr : Rat := (ops.unary .exp).relError ops.format * expCeil +
        (ops.unary .exp).absError ops.format +
        ((epsSub + epsX) / (1 - (epsSub + epsX))) * (1 / (1 - epsX))
      let sumErr : Rat := reduceSumError ((ops.binary .add).relError ops.format)
        ((ops.binary .add).absError ops.format) depth (shapeSize shape)
        expErr (1 / (1 - epsX))
      epsSub + epsX < 1 ∧ sumErr < 1 - epsX)
    (logBound : Rat) (logBoundNonneg : 0 ≤ logBound)
    (logNoOverflow : logBound < ops.format.overflowThreshold)
    (logInRange : le (abs (Logarithm.logIntegral sumHat)) (selection.ofRat logBound))
    (logLaw : OpUnaryRoundLaw ops .log (Logarithm.logIntegral sumHat) logOut)
    (outBound : Rat) (outBoundNonneg : 0 ≤ outBound)
    (outNoOverflow : outBound < ops.format.overflowThreshold)
    (outInRange : le (abs (Dedekind.add mHat (selection.ofRat logOut))) (selection.ofRat outBound))
    (addLaw : OpBinaryRoundLaw ops .add (Dedekind.add mHat (selection.ofRat logOut)) out) :
    let expCeil : Rat := 1 / (1 - epsSub)
    let expErr : Rat := (ops.unary .exp).relError ops.format * expCeil +
      (ops.unary .exp).absError ops.format +
      ((epsSub + epsX) / (1 - (epsSub + epsX))) * (1 / (1 - epsX))
    let sumErr : Rat := reduceSumError ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth (shapeSize shape)
      expErr (1 / (1 - epsX))
    let zFloor : Rat := 1 - epsX
    let logInputErr : Rat := max ((sumErr / zFloor) / (1 - sumErr / zFloor)) (sumErr / zFloor)
    let logRoundErr : Rat := (ops.unary .log).relError ops.format * logBound +
      (ops.unary .log).absError ops.format
    let addRoundErr : Rat := (ops.binary .add).relError ops.format * outBound +
      (ops.binary .add).absError ops.format
    RealClose (addRoundErr + (logRoundErr + logInputErr))
      (selection.ofRat out) (exactLogSumExp shape x) := by
  intro expCeil expErr sumErr zFloor logInputErr logRoundErr addRoundErr
  have sumSmall := sumErrLtFloor.1
  have sumMargin := sumErrLtFloor.2
  have zFloorPos : 0 < zFloor := by dsimp only [zFloor]; grind
  have expCeilPos : 0 < expCeil := by
    dsimp only [expCeil]; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by grind)
  have idealExpCeilPos : 0 < 1 / (1 - epsX) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by grind)
  have idealExpBound : TensorInfBound shape (1 / (1 - epsX))
      (fun index => exp (Dedekind.sub (x index) mHat)) := by
    refine ⟨Rat.le_of_lt idealExpCeilPos, fun index => ?_⟩
    rw [abs_of_nonnegative (le_of_lt (exp_positive _))]
    have xLe : le (Dedekind.sub (x index) mHat) (selection.ofRat epsX) := by
      have := (inputClose.2 index).symm.upper
      have := domMax index
      real_grind
    have expLe : le (exp (Dedekind.sub (x index) mHat)) (exp (selection.ofRat epsX)) :=
      exp_monotone xLe
    have tang := exp_tangent_le (Dedekind.neg (selection.ofRat epsX))
    rw [exp_neg] at tang
    have subPos : lt zero (selection.ofRat (1 - epsX)) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr zFloorPos
    have tangEq : Dedekind.add one (Dedekind.neg (selection.ofRat epsX)) =
        selection.ofRat (1 - epsX) := by
      rw [ofRat_sub, ofRat_one, sub_eq_add_neg]
    rw [tangEq] at tang
    have invBound := inverse_le_inverse_of_positive subPos tang
    rw [inverse_inverse] at invBound
    rw [ofRat_div, ofRat_one, div_eq_mul_inverse, one_mul]
    exact le_trans expLe invBound
  have expEachClose : TensorInfClose shape expErr
      (fun index => selection.ofRat (expOut index))
      (fun index => exp (Dedekind.sub (x index) mHat)) := by
    have expErrNonneg : 0 ≤ expErr := by
      dsimp only [expErr]
      exact Rat.add_nonneg
        (Rat.add_nonneg
          (Rat.mul_nonneg ((ops.unary .exp).relError_nonneg ops.format) (Rat.le_of_lt expCeilPos))
          ((ops.unary .exp).absError_nonneg ops.format))
        (Rat.mul_nonneg (rat_div_nonneg (Rat.add_nonneg epsSubNonneg inputClose.1) (by grind))
          (Rat.le_of_lt idealExpCeilPos))
    refine ⟨expErrNonneg, fun index => ?_⟩
    have shiftedLe : le (shifted index) (selection.ofRat epsSub) := by
      have := (shiftSub index).upper
      have := domMax index
      real_grind
    have shiftedExpLe : le (exp (shifted index)) (selection.ofRat expCeil) := by
      have expLe := exp_monotone shiftedLe
      have tang := exp_tangent_le (Dedekind.neg (selection.ofRat epsSub))
      rw [exp_neg] at tang
      have subPos : lt zero (selection.ofRat (1 - epsSub)) := by
        rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (by grind)
      have tangEq : Dedekind.add one (Dedekind.neg (selection.ofRat epsSub)) =
          selection.ofRat (1 - epsSub) := by
        rw [ofRat_sub, ofRat_one, sub_eq_add_neg]
      rw [tangEq] at tang
      have invBound := inverse_le_inverse_of_positive subPos tang
      rw [inverse_inverse] at invBound
      dsimp only [expCeil]
      rw [ofRat_div, ofRat_one, div_eq_mul_inverse, one_mul]
      exact le_trans expLe invBound
    have absShiftedExp : le (abs (exp (shifted index))) (selection.ofRat expCeil) := by
      rw [abs_of_nonnegative (le_of_lt (exp_positive _))]
      exact shiftedExpLe
    have roundClose := (expLaws index).toRealClose
      (lt_of_le_of_lt absShiftedExp ((ofRat_lt_iff _ _).mpr expNoOverflow))
      (Rat.le_of_lt expCeilPos) absShiftedExp
    have argClose : RealClose (epsSub + epsX) (shifted index) (Dedekind.sub (x index) mHat) :=
      (shiftSub index).trans ((inputClose.2 index).sub (RealClose.refl mHat) |> fun h => by
        simpa only [Rat.add_zero] using h)
    have idealPosBound : le (exp (Dedekind.sub (x index) mHat)) (selection.ofRat (1 / (1 - epsX))) := by
      have h := idealExpBound.2 index
      rwa [abs_of_nonnegative (le_of_lt (exp_positive _))] at h
    have expPerturb := (LogClose.exp_of_realClose argClose).toRealClose_of_le sumSmall
      (Rat.le_of_lt idealExpCeilPos) idealPosBound
    exact roundClose.trans expPerturb
  have sumClose : RealClose sumErr sumHat
      (exactExpSum shape fun index => Dedekind.sub (x index) mHat) :=
    tensorReduceSum_higham_bound ((ops.binary .add).relError_nonneg ops.format)
      ((ops.binary .add).absError_nonneg ops.format) smallAddDepth
      expEachClose idealExpBound sumTree
  have zAboveFloor : le (selection.ofRat zFloor)
      (exactExpSum shape fun index => Dedekind.sub (x index) mHat) := by
    have maxSubGe : le (Dedekind.neg (selection.ofRat epsX)) (Dedekind.sub (x iMax) mHat) := by
      have := (inputClose.2 iMax).symm.lower
      rw [attainedMax] at this
      real_grind
    have maxExpGe : le (selection.ofRat zFloor) (exp (Dedekind.sub (x iMax) mHat)) := by
      have tang := exp_tangent_le (Dedekind.neg (selection.ofRat epsX))
      have tangEq : Dedekind.add one (Dedekind.neg (selection.ofRat epsX)) =
          selection.ofRat zFloor := by
        dsimp only [zFloor]; rw [ofRat_sub, ofRat_one, sub_eq_add_neg]
      rw [tangEq] at tang
      exact le_trans tang (exp_monotone maxSubGe)
    unfold exactExpSum
    rw [Shape.fold_eq_listSum additiveLaws]
    have memMax : exp (Dedekind.sub (x iMax) mHat) ∈ (Shape.enumerate shape).map
        (fun index => exp (Dedekind.sub (x index) mHat)) :=
      List.mem_map.mpr ⟨iMax, Shape.mem_enumerate shape iMax, rfl⟩
    exact le_trans maxExpGe (le_listSum_of_mem memMax fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact le_of_lt (exp_positive _))
  have sumRatio := RatioClose.of_realClose_floor sumClose zFloorPos zAboveFloor sumMargin
  have sumLog := sumRatio.toLogClose
  have radiusEq : max ((1 - (1 - sumErr / zFloor)) / (1 - sumErr / zFloor))
      ((1 + sumErr / zFloor) - 1) = logInputErr := by
    dsimp only [logInputErr]
    congr 1 <;> grind
  rw [radiusEq] at sumLog
  have logIdeal := sumLog.log_to_realClose (exactExpSum_positive shape _ iMax)
  have logRound := logLaw.toRealClose
    (lt_of_le_of_lt logInRange ((ofRat_lt_iff _ _).mpr logNoOverflow)) logBoundNonneg logInRange
  have logTotal := logRound.trans logIdeal
  have addRound := addLaw.toRealClose
    (lt_of_le_of_lt outInRange ((ofRat_lt_iff _ _).mpr outNoOverflow)) outBoundNonneg outInRange
  have total := addRound.trans ((RealClose.refl mHat).add logTotal |> fun h => by
    simpa only [Rat.zero_add] using h)
  rwa [← exactLogSumExp_eq_shifted shape x iMax mHat] at total

/-! ### Correlated Idiom 2: `softmax` (shift-invariance + floor-free quotient + `[0, 1]` `L∞`) -/

/-- Exact `softmax` probability vector `exp (x_i) / ∑_j exp (x_j)`. -/
noncomputable def exactSoftmax (shape : Shape) (x : Shape.Index shape → DomainReal)
    (index : Shape.Index shape) : DomainReal :=
  Dedekind.div (exp (x index)) (exactExpSum shape x)

/-- Subtracting the same constant from every input leaves `softmax` unchanged
in exact arithmetic. -/
@[trust_claim] theorem exactSoftmax_eq_shifted (shape : Shape)
    (x : Shape.Index shape → DomainReal) (shift : DomainReal) (index : Shape.Index shape) :
    exactSoftmax shape x index =
      Dedekind.div (exp (Dedekind.sub (x index) shift))
        (exactExpSum shape fun j => Dedekind.sub (x j) shift) := by
  unfold exactSoftmax
  rw [exactExpSum_eq_shifted shape x shift]
  have expSplit : exp (x index) =
      Dedekind.mul (exp shift) (exp (Dedekind.sub (x index) shift)) := by
    rw [← exp_add, add_sub_cancel]
  rw [expSplit]
  have eNz := nonzero_of_positive (exp_positive shift)
  have sNz := nonzero_of_positive
    (exactExpSum_positive shape (fun j => Dedekind.sub (x j) shift) index)
  rw [div_eq_mul_inverse, div_eq_mul_inverse, inverse_mul eNz sNz, mul_mul_mul_comm,
    mul_inverse_cancel eNz, one_mul]

/-- Every entry of `exactSoftmax` lies strictly above `0` and at most `1`. -/
@[trust_claim] theorem exactSoftmax_unitInterval (shape : Shape)
    (x : Shape.Index shape → DomainReal) (index : Shape.Index shape) :
    lt zero (exactSoftmax shape x index) ∧ le (exactSoftmax shape x index) one := by
  have numPos := exp_positive (x index)
  have denPos := exactExpSum_positive shape x index
  have numLeDen : le (exp (x index)) (exactExpSum shape x) := by
    unfold exactExpSum
    rw [Shape.fold_eq_listSum additiveLaws]
    exact le_listSum_of_mem
      (List.mem_map.mpr ⟨index, Shape.mem_enumerate shape index, rfl⟩)
      (fun y hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact le_of_lt (exp_positive _))
  unfold exactSoftmax
  refine ⟨by rw [div_eq_mul_inverse]; exact mul_positive numPos (inverse_of_positive_positive denPos),
    ?_⟩
  have step := div_le_div_right denPos numLeDen
  rwa [div_self (nonzero_of_positive denPos)] at step

/-- Scale-free block enclosure for max-shifted `softmax`, combining exact shift-invariance
with Wave 1's floor-free `LogClose.div` and `LogClose.toRealClose_unit` to deliver:
1. Uniform multiplicative `TensorLogClose` across all coordinates;
2. Uniform multiplicative `TensorRatioClose` across all coordinates;
3. Uniform `[0, 1]` `L∞` additive `TensorInfClose` across all coordinates. -/
@[trust_claim] theorem softmax_block_enclosure {shape : Shape}
    {epsX epsSub rExp rAdd rDiv : Rat} {depth : Nat}
    {xHat x shifted expHat out : Shape.Index shape → DomainReal}
    {mHat sumHat : DomainReal}
    (witness : Shape.Index shape)
    (rExpNonneg : 0 ≤ rExp) (rAddNonneg : 0 ≤ rAdd) (rDivNonneg : 0 ≤ rDiv)
    (inputClose : TensorInfClose shape epsX xHat x)
    (shiftSub : ∀ index, RealClose epsSub (shifted index) (Dedekind.sub (xHat index) mHat))
    (expRounded : ∀ index, LogClose rExp (expHat index) (exp (shifted index)))
    (sumTree : NonnegLogSumTree rAdd depth ((Shape.enumerate shape).map expHat) sumHat)
    (divRounded : ∀ index, LogClose rDiv (out index) (Dedekind.div (expHat index) sumHat))
    (smallTotal :
      rDiv + ((rExp + (epsSub + epsX)) + ((depth : Rat) * rAdd + (rExp + (epsSub + epsX)))) < 1) :
    let rTotal : Rat :=
      rDiv + ((rExp + (epsSub + epsX)) + ((depth : Rat) * rAdd + (rExp + (epsSub + epsX))))
    TensorLogClose shape rTotal out (exactSoftmax shape x) ∧
      TensorRatioClose shape (1 - rTotal) (1 / (1 - rTotal)) out (exactSoftmax shape x) ∧
      TensorInfClose shape (rTotal / (1 - rTotal)) out (exactSoftmax shape x) := by
  intro rTotal
  have epsSubNonneg : 0 ≤ epsSub := (shiftSub witness).1
  have leafNonneg : 0 ≤ rExp + (epsSub + epsX) :=
    Rat.add_nonneg rExpNonneg (Rat.add_nonneg epsSubNonneg inputClose.1)
  have expEachClose : TensorLogClose shape (rExp + (epsSub + epsX)) expHat
      (fun index => exp (Dedekind.sub (x index) mHat)) := by
    refine ⟨leafNonneg, fun index => ?_⟩
    have argClose : RealClose (epsSub + epsX) (shifted index) (Dedekind.sub (x index) mHat) :=
      (shiftSub index).trans ((inputClose.2 index).sub (RealClose.refl mHat) |> fun h => by
        simpa only [Rat.add_zero] using h)
    exact (expRounded index).trans (LogClose.exp_of_realClose argClose)
  have sumClose : LogClose ((depth : Rat) * rAdd + (rExp + (epsSub + epsX))) sumHat
      (exactExpSum shape fun index => Dedekind.sub (x index) mHat) :=
    tensorReduceSum_log_bound rAddNonneg expEachClose sumTree
  have totalLogNonneg : 0 ≤ rTotal := by
    dsimp only [rTotal]
    exact Rat.add_nonneg rDivNonneg
      (Rat.add_nonneg leafNonneg
        (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg rAddNonneg) leafNonneg))
  have logCloseAll : TensorLogClose shape rTotal out (exactSoftmax shape x) := by
    refine ⟨totalLogNonneg, fun index => ?_⟩
    have quotIdeal := (expEachClose.2 index).div sumClose
      (exactExpSum_positive shape _ index)
    rw [← exactSoftmax_eq_shifted shape x mHat index] at quotIdeal
    exact (divRounded index).trans quotIdeal
  refine ⟨logCloseAll, logCloseAll.toRatioClose smallTotal,
    logCloseAll.toInfClose_unit smallTotal fun index =>
      (exactSoftmax_unitInterval shape x index).2⟩

/-- Lift `softmax_block_enclosure` directly to `O(1)`-size `ValueRel` on `.tensor shape (.real .unitInterval)`
using `ErrorBudget.uniformTensor`. -/
@[trust_claim] theorem softmax_valueRel_unitInterval (profile : Identity.ProfileKey)
    {shape : Shape} {rTotal : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real .unitInterval))}
    {decoded : Shape.Index shape → Rat}
    {x : Shape.Index shape → DomainReal}
    (represented : ∀ index, (actualWords index).meaning = .finite (decoded index))
    (smallTotal : rTotal < 1)
    (unitDecoded : ∀ index, decoded index ≤ 1)
    (logClose : TensorLogClose shape rTotal (fun index => selection.ofRat (decoded index))
      (exactSoftmax shape x)) :
    ValueRel profile (ty := .tensor shape (.real .unitInterval))
      (.bounded (.uniformTensor shape (.real .unitInterval (rTotal / (1 - rTotal)))))
      actualWords
      (fun index => ⟨exactSoftmax shape x index,
        le_of_lt (exactSoftmax_unitInterval shape x index).1,
        (exactSoftmax_unitInterval shape x index).2⟩) := by
  have infClose := logClose.toInfClose_unit smallTotal
    fun index => (exactSoftmax_unitInterval shape x index).2
  refine infClose.toValueRel_domain profile represented (fun index => ?_)
  have nonnegReal := (logClose.2 index).actual_nonneg
  rw [← ofRat_zero] at nonnegReal
  have nonnegRat : (0 : Rat) ≤ decoded index := (ofRat_le_iff _ _).mp nonnegReal
  simp only [Domain.HoldsRat, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨nonnegRat, unitDecoded index⟩

/-! ### Correlated Idiom 3: `RMSNorm` and `LayerNorm` with explicit `eps > 0` floor -/

/-- Exact arithmetic mean `(1 / K) * ∑_i x_i` over a tensor shape. -/
noncomputable def exactMean (shape : Shape) (x : Shape.Index shape → DomainReal) : DomainReal :=
  Dedekind.div (Shape.fold Dedekind.add zero x) (selection.ofRat (shapeSize shape))

/-- Exact mean of squares `(1 / K) * ∑_i x_i^2` over a tensor shape. -/
noncomputable def exactMeanSq (shape : Shape) (x : Shape.Index shape → DomainReal) : DomainReal :=
  exactMean shape fun index => Dedekind.mul (x index) (x index)

/-- Exact `RMSNorm` denominator `sqrt (mean (x^2) + eps)` with variance floor `eps`. -/
noncomputable def exactRMSDenom (shape : Shape) (eps : Rat)
    (x : Shape.Index shape → DomainReal) : DomainReal :=
  (sqrt (NNReal.ofReal (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)))).val

/-- Exact `RMSNorm` output `x_i / sqrt (mean (x^2) + eps)`. -/
noncomputable def exactRMSNorm (shape : Shape) (eps : Rat)
    (x : Shape.Index shape → DomainReal) (index : Shape.Index shape) : DomainReal :=
  Dedekind.div (x index) (exactRMSDenom shape eps x)

/-- Exact `LayerNorm` output `(x_i - μ) / sqrt (mean ((x - μ)^2) + eps)`, defined
compositionally as `RMSNorm` applied to the mean-centered tensor. -/
noncomputable def exactLayerNorm (shape : Shape) (eps : Rat)
    (x : Shape.Index shape → DomainReal) (index : Shape.Index shape) : DomainReal :=
  exactRMSNorm shape eps (fun j => Dedekind.sub (x j) (exactMean shape x)) index

/-- The exact mean of squares is nonnegative. -/
@[trust_claim] theorem exactMeanSq_nonneg (shape : Shape) (x : Shape.Index shape → DomainReal)
    (sizePos : 0 < shapeSize shape) : le zero (exactMeanSq shape x) := by
  unfold exactMeanSq exactMean
  rw [Shape.fold_eq_listSum additiveLaws, div_eq_mul_inverse]
  have sumN := listSum_nonneg
    ((Shape.enumerate shape).map fun index => Dedekind.mul (x index) (x index)) fun y hy => by
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hy
    exact mul_self_nonnegative (x index)
  have kPos : lt zero (selection.ofRat (shapeSize shape)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (by exact_mod_cast sizePos)
  exact mul_nonnegative sumN (le_of_lt (inverse_of_positive_positive kPos))

/-- Any rational `sFloor > 0` with `sFloor^2 ≤ eps` bounds `exactRMSDenom` below. -/
@[trust_claim] theorem exactRMSDenom_ge_floor {shape : Shape} {eps sFloor : Rat}
    {x : Shape.Index shape → DomainReal}
    (sizePos : 0 < shapeSize shape) (sFloorPos : 0 < sFloor) (sqLe : sFloor * sFloor ≤ eps) :
    le (selection.ofRat sFloor) (exactRMSDenom shape eps x) := by
  have epsNonneg : (0 : Rat) ≤ eps := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt sFloorPos)
    (Rat.le_of_lt sFloorPos)) sqLe
  have varGeEps : le (selection.ofRat eps)
      (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)) := by
    have h := add_le_add (exactMeanSq_nonneg shape x sizePos) (le_refl (selection.ofRat eps))
    rwa [zero_add] at h
  have varNonneg : le zero (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)) :=
    le_trans (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr epsNonneg) varGeEps
  let floorNN : NNReal := ⟨selection.ofRat sFloor, by
    rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt sFloorPos)⟩
  let varNN : NNReal := NNReal.ofReal (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps))
  change NNReal.le floorNN (sqrt varNN)
  apply (square_le_iff _ _).mp
  rw [sqrt_square]
  change le (Dedekind.mul (selection.ofRat sFloor) (selection.ofRat sFloor))
    (NNReal.toReal (NNReal.ofReal (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps))))
  rw [← ofRat_mul, NNReal.toReal_ofReal varNonneg]
  exact le_trans ((ofRat_le_iff _ _).mpr sqLe) varGeEps

/-- Default rational lower bound `min 1 eps` satisfying `(min 1 eps)^2 ≤ eps` for any `eps > 0`. -/
def defaultSqrtFloor (eps : Rat) : Rat := min 1 eps

@[trust_claim] theorem defaultSqrtFloor_spec {eps : Rat} (epsPos : 0 < eps) :
    0 < defaultSqrtFloor eps ∧ defaultSqrtFloor eps * defaultSqrtFloor eps ≤ eps := by
  unfold defaultSqrtFloor
  show 0 < (if (1 : Rat) ≤ eps then 1 else eps) ∧
    (if (1 : Rat) ≤ eps then 1 else eps) * (if (1 : Rat) ≤ eps then 1 else eps) ≤ eps
  split
  · refine ⟨by decide, ?_⟩
    rw [Rat.one_mul]; assumption
  · rename_i hNot
    have epsLeOne : eps ≤ 1 := by grind
    refine ⟨epsPos, ?_⟩
    have h := Rat.mul_le_mul_of_nonneg_right epsLeOne (Rat.le_of_lt epsPos)
    rwa [Rat.one_mul] at h

/-- The exact mean of a tensor bounded in `L∞` by `mX` has magnitude at most `mX`. -/
@[trust_claim] theorem exactMean_abs_le {shape : Shape} {mX : Rat}
    {x : Shape.Index shape → DomainReal}
    (sizePos : 0 < shapeSize shape) (bound : TensorInfBound shape mX x) :
    le (abs (exactMean shape x)) (selection.ofRat mX) := by
  unfold exactMean
  rw [Shape.fold_eq_listSum additiveLaws]
  have kPosRat : (0 : Rat) < (shapeSize shape : Rat) := by exact_mod_cast sizePos
  have kPosReal : lt zero (selection.ofRat (shapeSize shape)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr kPosRat
  rw [abs_div, abs_of_nonnegative (le_of_lt kPosReal)]
  have sumAbs := le_trans (abs_listSum_le_listSum_abs _)
    (listSum_abs_le_uniform (Shape.enumerate shape) x bound.1 fun i _ => bound.2 i)
  rw [← shapeSize_eq_length_enumerate] at sumAbs
  have divStep := div_le_div_right kPosReal sumAbs
  have rhsEq : Dedekind.div (selection.ofRat ((shapeSize shape : Rat) * mX))
      (selection.ofRat (shapeSize shape)) = selection.ofRat mX := by
    rw [← ofRat_div, Rat.div_def, Rat.mul_comm (shapeSize shape : Rat) mX, Rat.mul_assoc,
      Rat.mul_inv_cancel (shapeSize shape : Rat) (by grind), Rat.mul_one]
  rwa [rhsEq] at divStep

/-- Mean-centering a tensor bounded in `L∞` by `mX` stays bounded in `L∞` by `2 * mX`. -/
@[trust_claim] theorem centered_infBound {shape : Shape} {mX : Rat}
    {x : Shape.Index shape → DomainReal}
    (sizePos : 0 < shapeSize shape) (bound : TensorInfBound shape mX x) :
    TensorInfBound shape (2 * mX) (fun index => Dedekind.sub (x index) (exactMean shape x)) := by
  have meanB := exactMean_abs_le sizePos bound
  refine ⟨Rat.mul_nonneg (by decide) bound.1, fun index => ?_⟩
  dsimp only
  rw [sub_eq_add_neg]
  have tri := abs_add_le (x index) (Dedekind.neg (exactMean shape x))
  rw [abs_neg] at tri
  have sum := le_trans tri (add_le_add (bound.2 index) meanB)
  have twoEq : selection.ofRat (2 * mX) = Dedekind.add (selection.ofRat mX) (selection.ofRat mX) := by
    rw [← ofRat_add]; congr 1; grind
  rwa [← twoEq] at sum

/-- Per-entry squaring error in `RMSNorm` under `OpULPSpec`. -/
def rmsSqErr (ops : OpULPSpec) (mX epsX : Rat) : Rat :=
  (ops.binary .mul).relError ops.format * ((epsX + mX) * (epsX + mX)) +
    (ops.binary .mul).absError ops.format + (epsX * (epsX + mX) + mX * epsX)

/-- Depth-`d` sum-of-squares error in `RMSNorm` under `OpULPSpec`. -/
def rmsSumSqErr (ops : OpULPSpec) (depth size : Nat) (mX epsX : Rat) : Rat :=
  reduceSumError ((ops.binary .add).relError ops.format)
    ((ops.binary .add).absError ops.format) depth size (rmsSqErr ops mX epsX) (mX * mX)

/-- Upper magnitude bound on the computed unrounded mean-of-squares in `RMSNorm`. -/
def rmsMeanSqBound (ops : OpULPSpec) (depth size : Nat) (mX epsX : Rat) : Rat :=
  mX * mX + rmsSumSqErr ops depth size mX epsX / (size : Rat)

/-- Total error on the rounded mean-of-squares in `RMSNorm`. -/
def rmsMeanSqErr (ops : OpULPSpec) (depth size : Nat) (mX epsX : Rat) : Rat :=
  (ops.binary .div).relError ops.format * rmsMeanSqBound ops depth size mX epsX +
    (ops.binary .div).absError ops.format + rmsSumSqErr ops depth size mX epsX / (size : Rat)

/-- Total error on the shifted variance `mean(x^2) + eps` in `RMSNorm`. -/
def rmsVarErr (ops : OpULPSpec) (depth size : Nat) (eps mX epsX : Rat) : Rat :=
  (ops.binary .add).relError ops.format * (rmsMeanSqErr ops depth size mX epsX + mX * mX + eps) +
    (ops.binary .add).absError ops.format + rmsMeanSqErr ops depth size mX epsX

/-- Any `OpErrorModel` (ULP or `(rel, abs)`) yields a `RatioClose` bound on positive inputs
bounded below by `floor > 0`. -/
@[trust_claim] theorem opModel_toRatioClose_floor {spec : FloatSpec} {model : OpErrorModel}
    {exact : DomainReal} {rounded floor : Rat}
    (holds : model.Holds spec exact rounded)
    (floorPos : 0 < floor) (aboveFloor : le (selection.ofRat floor) exact)
    (noOverflow : lt exact (selection.ofRat spec.overflowThreshold))
    (small : model.relError spec + model.absError spec / floor < 1) :
    RatioClose (1 - (model.relError spec + model.absError spec / floor))
      (1 + (model.relError spec + model.absError spec / floor))
      (selection.ofRat rounded) exact := by
  have floorPosReal : lt zero (selection.ofRat floor) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr floorPos
  have exactNonneg : le zero exact := le_of_lt (lt_of_lt_of_le floorPosReal aboveFloor)
  have absEq : abs exact = exact := abs_of_nonnegative exactNonneg
  have relAbs := holds.relAbs_bound (by rwa [absEq])
  rw [absEq] at relAbs
  have etaNonneg := model.absError_nonneg spec
  have etaScaled : selection.ofRat (model.absError spec) =
      Dedekind.mul (selection.ofRat (model.absError spec / floor)) (selection.ofRat floor) := by
    rw [← ofRat_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel floor (by grind), Rat.mul_one]
  have etaLe : le (selection.ofRat (model.absError spec))
      (Dedekind.mul (selection.ofRat (model.absError spec / floor)) exact) := by
    rw [etaScaled]
    exact mul_le_mul_nonnegative_left aboveFloor
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (rat_div_nonneg etaNonneg floorPos))
  have totalBound : le (abs (Dedekind.sub (selection.ofRat rounded) exact))
      (Dedekind.mul (selection.ofRat (model.relError spec + model.absError spec / floor)) exact) := by
    rw [ofRat_add, add_mul]
    exact le_trans relAbs (add_le_add (le_refl _) etaLe)
  exact RatioClose.of_rel_error
    (Rat.add_nonneg (model.relError_nonneg spec) (rat_div_nonneg etaNonneg floorPos))
    small exactNonneg totalBound

/-- Effective relative rounding error of `sqrt` above its positive floor in `RMSNorm`. -/
def rmsSqrtRelErr (ops : OpULPSpec) (depth size : Nat) (eps sFloor mX epsX : Rat) : Rat :=
  (ops.unary .sqrt).relError ops.format +
    (ops.unary .sqrt).absError ops.format /
      (sFloor * (1 - rmsVarErr ops depth size eps mX epsX / eps))

/-- Lower multiplicative ratio factor for the rounded `RMSNorm` denominator. -/
def rmsLoS (ops : OpULPSpec) (depth size : Nat) (eps sFloor mX epsX : Rat) : Rat :=
  (1 - rmsSqrtRelErr ops depth size eps sFloor mX epsX) *
    (1 - rmsVarErr ops depth size eps mX epsX / eps)

/-- Upper multiplicative ratio factor for the rounded `RMSNorm` denominator. -/
def rmsHiS (ops : OpULPSpec) (depth size : Nat) (eps sFloor mX epsX : Rat) : Rat :=
  (1 + rmsSqrtRelErr ops depth size eps sFloor mX epsX) *
    ((1 + (1 + rmsVarErr ops depth size eps mX epsX / eps)) / 2)

/-- Closed-form `O(1)` `L∞` error bound for `RMSNorm` with explicit variance floor `eps > 0`,
sqrt lower bound `sFloor > 0` (`sFloor^2 ≤ eps`), and `OpULPSpec` rounding. -/
def rmsNormError (ops : OpULPSpec) (depth size : Nat) (eps sFloor mX epsX : Rat) : Rat :=
  let loS := rmsLoS ops depth size eps sFloor mX epsX
  let hiS := rmsHiS ops depth size eps sFloor mX epsX
  (ops.binary .div).relError ops.format * ((epsX + mX) / (loS * sFloor)) +
    (ops.binary .div).absError ops.format +
    (epsX / (loS * sFloor) + (mX / sFloor) * max (1 / loS - 1) (1 - 1 / hiS))

/-- `O(1)`-proof-size `L∞` block enclosure for `RMSNorm` (`x_i / sqrt (mean (x^2) + eps)`)
parameterized by `FloatSpec` & `OpULPSpec`, requiring no division-by-zero refusal whenever
variance rounding `rmsVarErr < eps`. -/
@[trust_claim] theorem rmsNorm_block_enclosure {shape : Shape} {ops : OpULPSpec}
    {depth : Nat} {eps sFloor mX epsX : Rat}
    {xHat x : Shape.Index shape → DomainReal}
    {sqOut : Shape.Index shape → Rat} {sumSqHat : DomainReal}
    {meanSqOut varOut sqrtOut : Rat} {out : Shape.Index shape → Rat}
    (sizePos : 0 < shapeSize shape)
    (epsPos : 0 < eps) (sFloorPos : 0 < sFloor) (sqLe : sFloor * sFloor ≤ eps)
    (boundX : TensorInfBound shape mX x)
    (closeX : TensorInfClose shape epsX xHat x)
    (noSqOverflow : (epsX + mX) * (epsX + mX) < ops.format.overflowThreshold)
    (sqLaws : ∀ index, OpBinaryRoundLaw ops .mul (Dedekind.mul (xHat index) (xHat index))
      (sqOut index))
    (smallAddDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (sumSqTree : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth
      ((Shape.enumerate shape).map fun index => selection.ofRat (sqOut index)) sumSqHat)
    (meanNoOverflow : rmsMeanSqBound ops depth (shapeSize shape) mX epsX <
      ops.format.overflowThreshold)
    (meanLaw : OpBinaryRoundLaw ops .div
      (Dedekind.div sumSqHat (selection.ofRat (shapeSize shape))) meanSqOut)
    (varNoOverflow : rmsMeanSqErr ops depth (shapeSize shape) mX epsX + mX * mX + eps <
      ops.format.overflowThreshold)
    (varLaw : OpBinaryRoundLaw ops .add
      (Dedekind.add (selection.ofRat meanSqOut) (selection.ofRat eps)) varOut)
    (varMargin : rmsVarErr ops depth (shapeSize shape) eps mX epsX < eps)
    (sqrtNoOverflow : lt (sqrt (NNReal.ofReal (selection.ofRat varOut))).val
      (selection.ofRat ops.format.overflowThreshold))
    (sqrtRelSmall : rmsSqrtRelErr ops depth (shapeSize shape) eps sFloor mX epsX < 1)
    (sqrtLaw : OpUnaryRoundLaw ops .sqrt
      (sqrt (NNReal.ofReal (selection.ofRat varOut))).val sqrtOut)
    (divNoOverflow :
      (epsX + mX) / (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor) <
        ops.format.overflowThreshold)
    (divLaws : ∀ index, OpBinaryRoundLaw ops .div
      (Dedekind.div (xHat index) (selection.ofRat sqrtOut)) (out index)) :
    TensorInfClose shape (rmsNormError ops depth (shapeSize shape) eps sFloor mX epsX)
      (fun index => selection.ofRat (out index)) (exactRMSNorm shape eps x) := by
  have sqClose : TensorInfClose shape (rmsSqErr ops mX epsX)
      (fun index => selection.ofRat (sqOut index))
      (fun index => Dedekind.mul (x index) (x index)) :=
    TensorInfClose.mul_op closeX closeX boundX boundX noSqOverflow sqLaws
  have sqBound : TensorInfBound shape (mX * mX) (fun index => Dedekind.mul (x index) (x index)) := by
    refine ⟨Rat.mul_nonneg boundX.1 boundX.1, fun index => ?_⟩
    rw [ofRat_mul]
    exact abs_mul_self_le_of_abs_le (boundX.2 index)
  have sumSqClose : RealClose (rmsSumSqErr ops depth (shapeSize shape) mX epsX) sumSqHat
      (Shape.fold Dedekind.add zero fun index => Dedekind.mul (x index) (x index)) :=
    tensorReduceSum_higham_bound ((ops.binary .add).relError_nonneg ops.format)
      ((ops.binary .add).absError_nonneg ops.format) smallAddDepth sqClose sqBound sumSqTree
  have kPosRat : (0 : Rat) < (shapeSize shape : Rat) := by exact_mod_cast sizePos
  have kPosReal : lt zero (selection.ofRat (shapeSize shape)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr kPosRat
  have meanSqDivClose : RealClose (rmsSumSqErr ops depth (shapeSize shape) mX epsX / (shapeSize shape : Rat))
      (Dedekind.div sumSqHat (selection.ofRat (shapeSize shape))) (exactMeanSq shape x) := by
    refine ⟨rat_div_nonneg sumSqClose.1 kPosRat, ?_⟩
    unfold exactMeanSq exactMean
    rw [← sub_div, abs_div, abs_of_nonnegative (le_of_lt kPosReal), ofRat_div]
    exact div_le_div_right kPosReal sumSqClose.2
  have exactMeanSqBound : le (abs (exactMeanSq shape x)) (selection.ofRat (mX * mX)) :=
    exactMean_abs_le sizePos sqBound
  have meanSqHatBound : le (abs (Dedekind.div sumSqHat (selection.ofRat (shapeSize shape))))
      (selection.ofRat (rmsMeanSqBound ops depth (shapeSize shape) mX epsX)) := by
    have tri := abs_add_le
      (Dedekind.sub (Dedekind.div sumSqHat (selection.ofRat (shapeSize shape))) (exactMeanSq shape x))
      (exactMeanSq shape x)
    rw [sub_add_cancel] at tri
    unfold rmsMeanSqBound
    rw [ofRat_add, add_comm]
    exact le_trans tri (add_le_add meanSqDivClose.2 exactMeanSqBound)
  have meanSqBoundNonneg : 0 ≤ rmsMeanSqBound ops depth (shapeSize shape) mX epsX :=
    Rat.add_nonneg (Rat.mul_nonneg boundX.1 boundX.1) (rat_div_nonneg sumSqClose.1 kPosRat)
  have meanSqRound := meanLaw.toRealClose
    (lt_of_le_of_lt meanSqHatBound ((ofRat_lt_iff _ _).mpr meanNoOverflow))
    meanSqBoundNonneg meanSqHatBound
  have meanSqTotal : RealClose (rmsMeanSqErr ops depth (shapeSize shape) mX epsX)
      (selection.ofRat meanSqOut) (exactMeanSq shape x) :=
    meanSqRound.trans meanSqDivClose
  have varInputClose : RealClose (rmsMeanSqErr ops depth (shapeSize shape) mX epsX)
      (Dedekind.add (selection.ofRat meanSqOut) (selection.ofRat eps))
      (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)) := by
    simpa only [Rat.add_zero] using meanSqTotal.add (RealClose.refl (selection.ofRat eps))
  have varExactBound : le (abs (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)))
      (selection.ofRat (mX * mX + eps)) := by
    rw [ofRat_add]
    have epsAbs : abs (selection.ofRat eps) = selection.ofRat eps :=
      abs_of_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt epsPos))
    have tri := abs_add_le (exactMeanSq shape x) (selection.ofRat eps)
    rw [epsAbs] at tri
    exact le_trans tri (add_le_add exactMeanSqBound (le_refl _))
  have varHatBound : le (abs (Dedekind.add (selection.ofRat meanSqOut) (selection.ofRat eps)))
      (selection.ofRat (rmsMeanSqErr ops depth (shapeSize shape) mX epsX + mX * mX + eps)) := by
    have tri := abs_add_le
      (Dedekind.sub (Dedekind.add (selection.ofRat meanSqOut) (selection.ofRat eps))
        (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)))
      (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps))
    rw [sub_add_cancel] at tri
    have eqRat : rmsMeanSqErr ops depth (shapeSize shape) mX epsX + mX * mX + eps =
        rmsMeanSqErr ops depth (shapeSize shape) mX epsX + (mX * mX + eps) := by grind
    rw [eqRat, ofRat_add]
    exact le_trans tri (add_le_add varInputClose.2 varExactBound)
  have varBoundNonneg : 0 ≤ rmsMeanSqErr ops depth (shapeSize shape) mX epsX + mX * mX + eps :=
    Rat.add_nonneg (Rat.add_nonneg meanSqTotal.1 (Rat.mul_nonneg boundX.1 boundX.1))
      (Rat.le_of_lt epsPos)
  have varRound := varLaw.toRealClose
    (lt_of_le_of_lt varHatBound ((ofRat_lt_iff _ _).mpr varNoOverflow)) varBoundNonneg varHatBound
  have varTotal : RealClose (rmsVarErr ops depth (shapeSize shape) eps mX epsX)
      (selection.ofRat varOut) (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)) :=
    varRound.trans varInputClose
  have varGeEps : le (selection.ofRat eps)
      (Dedekind.add (exactMeanSq shape x) (selection.ofRat eps)) := by
    have h := add_le_add (exactMeanSq_nonneg shape x sizePos) (le_refl (selection.ofRat eps))
    rwa [zero_add] at h
  have varRatio := RatioClose.of_realClose_floor varTotal epsPos varGeEps varMargin
  have sqrtIdealRatio : RatioClose
      (1 - rmsVarErr ops depth (shapeSize shape) eps mX epsX / eps)
      ((1 + (1 + rmsVarErr ops depth (shapeSize shape) eps mX epsX / eps)) / 2)
      (sqrt (NNReal.ofReal (selection.ofRat varOut))).val (exactRMSDenom shape eps x) :=
    varRatio.sqrt
  have denomGeFloor : le (selection.ofRat sFloor) (exactRMSDenom shape eps x) :=
    exactRMSDenom_ge_floor sizePos sFloorPos sqLe
  have sqrtFloorPos : 0 < sFloor * (1 - rmsVarErr ops depth (shapeSize shape) eps mX epsX / eps) :=
    Rat.mul_pos sFloorPos sqrtIdealRatio.1
  have sqrtActualAboveFloor :
      le (selection.ofRat (sFloor * (1 - rmsVarErr ops depth (shapeSize shape) eps mX epsX / eps)))
        (sqrt (NNReal.ofReal (selection.ofRat varOut))).val := by
    have step1 := mul_le_mul_nonnegative_left denomGeFloor
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt sqrtIdealRatio.1))
    rw [← ofRat_mul, Rat.mul_comm] at step1
    exact le_trans step1 sqrtIdealRatio.2.2.2.2.1
  have sqrtRoundRatio : RatioClose
      (1 - rmsSqrtRelErr ops depth (shapeSize shape) eps sFloor mX epsX)
      (1 + rmsSqrtRelErr ops depth (shapeSize shape) eps sFloor mX epsX)
      (selection.ofRat sqrtOut) (sqrt (NNReal.ofReal (selection.ofRat varOut))).val :=
    opModel_toRatioClose_floor sqrtLaw sqrtFloorPos sqrtActualAboveFloor sqrtNoOverflow sqrtRelSmall
  have sqrtTotalRatio : RatioClose
      (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX)
      (rmsHiS ops depth (shapeSize shape) eps sFloor mX epsX)
      (selection.ofRat sqrtOut) (exactRMSDenom shape eps x) :=
    sqrtRoundRatio.trans sqrtIdealRatio
  have actBoundX := closeX.actual_infBound boundX
  have loSFloorPos : 0 < rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor :=
    Rat.mul_pos sqrtTotalRatio.1 sFloorPos
  have outBoundNonneg :
      0 ≤ (epsX + mX) / (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor) :=
    rat_div_nonneg actBoundX.1 loSFloorPos
  have bAboveFloor :
      le (selection.ofRat (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor))
        (selection.ofRat sqrtOut) := by
    rw [ofRat_mul]
    exact le_trans (mul_le_mul_nonnegative_left denomGeFloor
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt sqrtTotalRatio.1)))
      sqrtTotalRatio.2.2.2.2.1
  have loSFloorPosReal : lt zero
      (selection.ofRat (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr loSFloorPos
  have sqrtOutPos : lt zero (selection.ofRat sqrtOut) :=
    lt_of_lt_of_le loSFloorPosReal bAboveFloor
  have eachQuot : ∀ index,
      RealClose (rmsNormError ops depth (shapeSize shape) eps sFloor mX epsX)
        (selection.ofRat (out index)) (exactRMSNorm shape eps x index) := by
    intro index
    have rawQuotBound : le (abs (Dedekind.div (xHat index) (selection.ofRat sqrtOut)))
        (selection.ofRat ((epsX + mX) /
          (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor))) := by
      rw [abs_div, abs_of_nonnegative (le_of_lt sqrtOutPos), ofRat_div]
      exact le_trans (div_le_div_right sqrtOutPos (actBoundX.2 index))
        (div_le_div_of_positive
          (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr actBoundX.1)
          loSFloorPosReal bAboveFloor)
    have divRound := (divLaws index).toRealClose
      (lt_of_le_of_lt rawQuotBound ((ofRat_lt_iff _ _).mpr divNoOverflow))
      outBoundNonneg rawQuotBound
    have quotInput := (closeX.2 index).div_of_ratioClose sqrtTotalRatio sFloorPos denomGeFloor
      boundX.1 (boundX.2 index)
    exact divRound.trans quotInput
  have errNonneg : 0 ≤ rmsNormError ops depth (shapeSize shape) eps sFloor mX epsX := by
    unfold rmsNormError
    have invLoGe : 1 ≤ 1 / rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX :=
      (Probability.Analysis.Enclosure.le_div_iff_mul_le sqrtTotalRatio.1).mpr
        (by rw [Rat.one_mul]; exact sqrtTotalRatio.2.1)
    have maxN : 0 ≤ max (1 / rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX - 1)
        (1 - 1 / rmsHiS ops depth (shapeSize shape) eps sFloor mX epsX) := rat_max_nonneg (by grind)
    have qN : 0 ≤ epsX / (rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX * sFloor) +
        (mX / sFloor) * max (1 / rmsLoS ops depth (shapeSize shape) eps sFloor mX epsX - 1)
          (1 - 1 / rmsHiS ops depth (shapeSize shape) eps sFloor mX epsX) :=
      Rat.add_nonneg (rat_div_nonneg closeX.1 loSFloorPos)
        (Rat.mul_nonneg (rat_div_nonneg boundX.1 sFloorPos) maxN)
    exact Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg ((ops.binary .div).relError_nonneg ops.format) outBoundNonneg)
        ((ops.binary .div).absError_nonneg ops.format))
      qN
  exact ⟨errNonneg, eachQuot⟩

/-- Closed-form `O(1)` error radius for computing the tensor mean via a depth-`d` `SignedSumTree`
and dividing by `size = shapeSize shape`. -/
def meanError (ops : OpULPSpec) (depth size : Nat) (mX epsX : Rat) : Rat :=
  let sumErr := reduceSumError ((ops.binary .add).relError ops.format)
    ((ops.binary .add).absError ops.format) depth size epsX mX
  (ops.binary .div).relError ops.format * (mX + sumErr / (size : Rat)) +
    (ops.binary .div).absError ops.format + sumErr / (size : Rat)

/-- `O(1)`-proof-size block enclosure for computing `exactMean shape x`. -/
@[trust_claim] theorem mean_block_enclosure {shape : Shape} {ops : OpULPSpec}
    {depth : Nat} {mX epsX : Rat} {xHat x : Shape.Index shape → DomainReal}
    {sumHat : DomainReal} {meanOut : Rat}
    (sizePos : 0 < shapeSize shape)
    (boundX : TensorInfBound shape mX x)
    (closeX : TensorInfClose shape epsX xHat x)
    (smallAddDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (sumTree : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth ((Shape.enumerate shape).map xHat) sumHat)
    (meanNoOverflow :
      mX + reduceSumError ((ops.binary .add).relError ops.format)
        ((ops.binary .add).absError ops.format) depth (shapeSize shape) epsX mX /
        (shapeSize shape : Rat) < ops.format.overflowThreshold)
    (meanLaw : OpBinaryRoundLaw ops .div
      (Dedekind.div sumHat (selection.ofRat (shapeSize shape))) meanOut) :
    RealClose (meanError ops depth (shapeSize shape) mX epsX)
      (selection.ofRat meanOut) (exactMean shape x) := by
  let sumErr := reduceSumError ((ops.binary .add).relError ops.format)
    ((ops.binary .add).absError ops.format) depth (shapeSize shape) epsX mX
  have sumClose : RealClose sumErr sumHat (Shape.fold Dedekind.add zero x) :=
    tensorReduceSum_higham_bound ((ops.binary .add).relError_nonneg ops.format)
      ((ops.binary .add).absError_nonneg ops.format) smallAddDepth closeX boundX sumTree
  have kPosRat : (0 : Rat) < (shapeSize shape : Rat) := by exact_mod_cast sizePos
  have kPosReal : lt zero (selection.ofRat (shapeSize shape)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr kPosRat
  have divClose : RealClose (sumErr / (shapeSize shape : Rat))
      (Dedekind.div sumHat (selection.ofRat (shapeSize shape))) (exactMean shape x) := by
    refine ⟨rat_div_nonneg sumClose.1 kPosRat, ?_⟩
    unfold exactMean
    rw [← sub_div, abs_div, abs_of_nonnegative (le_of_lt kPosReal), ofRat_div]
    exact div_le_div_right kPosReal sumClose.2
  have meanHatBound : le (abs (Dedekind.div sumHat (selection.ofRat (shapeSize shape))))
      (selection.ofRat (mX + sumErr / (shapeSize shape : Rat))) := by
    have tri := abs_add_le
      (Dedekind.sub (Dedekind.div sumHat (selection.ofRat (shapeSize shape))) (exactMean shape x))
      (exactMean shape x)
    rw [sub_add_cancel] at tri
    rw [ofRat_add, add_comm]
    exact le_trans tri (add_le_add divClose.2 (exactMean_abs_le sizePos boundX))
  have boundNonneg : 0 ≤ mX + sumErr / (shapeSize shape : Rat) :=
    Rat.add_nonneg boundX.1 (rat_div_nonneg sumClose.1 kPosRat)
  have roundClose := meanLaw.toRealClose
    (lt_of_le_of_lt meanHatBound ((ofRat_lt_iff _ _).mpr meanNoOverflow))
    boundNonneg meanHatBound
  exact roundClose.trans divClose

/-- Error radius on mean-centered entries `x_i - μ` in `LayerNorm`. -/
def layerCenterErr (ops : OpULPSpec) (depth size : Nat) (mX epsX : Rat) : Rat :=
  let epsMu := meanError ops depth size mX epsX
  (ops.binary .sub).relError ops.format * ((epsX + mX) + (epsMu + mX)) +
    (ops.binary .sub).absError ops.format + (epsX + epsMu)

/-- Closed-form `O(1)` `L∞` error bound for `LayerNorm`, obtained by composing
`meanError`, `layerCenterErr`, and `rmsNormError` on the `2 * mX`-bounded centered vector. -/
def layerNormError (ops : OpULPSpec) (depth size : Nat) (eps sFloor mX epsX : Rat) : Rat :=
  rmsNormError ops depth size eps sFloor (2 * mX) (layerCenterErr ops depth size mX epsX)

/-- `O(1)`-proof-size `L∞` block enclosure for `LayerNorm`
(`(x_i - μ) / sqrt (var (x) + eps)`), derived compositionally from `mean_block_enclosure`,
`TensorInfClose.sub_op`, and `rmsNorm_block_enclosure`. -/
@[trust_claim] theorem layerNorm_block_enclosure {shape : Shape} {ops : OpULPSpec}
    {depth : Nat} {eps sFloor mX epsX : Rat}
    {xHat x : Shape.Index shape → DomainReal}
    {sumMeanHat sumSqHat : DomainReal}
    {meanOut : Rat} {centeredOut sqOut : Shape.Index shape → Rat}
    {varMeanOut varOut sqrtOut : Rat} {out : Shape.Index shape → Rat}
    (sizePos : 0 < shapeSize shape)
    (epsPos : 0 < eps) (sFloorPos : 0 < sFloor) (sqLe : sFloor * sFloor ≤ eps)
    (boundX : TensorInfBound shape mX x)
    (closeX : TensorInfClose shape epsX xHat x)
    (smallAddDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (sumMeanTree : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth ((Shape.enumerate shape).map xHat) sumMeanHat)
    (meanNoOverflow :
      mX + reduceSumError ((ops.binary .add).relError ops.format)
        ((ops.binary .add).absError ops.format) depth (shapeSize shape) epsX mX /
        (shapeSize shape : Rat) < ops.format.overflowThreshold)
    (meanLaw : OpBinaryRoundLaw ops .div
      (Dedekind.div sumMeanHat (selection.ofRat (shapeSize shape))) meanOut)
    (centerNoOverflow :
      (epsX + mX) + (meanError ops depth (shapeSize shape) mX epsX + mX) <
        ops.format.overflowThreshold)
    (centerLaws : ∀ index, OpBinaryRoundLaw ops .sub
      (Dedekind.sub (xHat index) (selection.ofRat meanOut)) (centeredOut index))
    (noSqOverflow :
      (layerCenterErr ops depth (shapeSize shape) mX epsX + 2 * mX) *
        (layerCenterErr ops depth (shapeSize shape) mX epsX + 2 * mX) <
        ops.format.overflowThreshold)
    (sqLaws : ∀ index, OpBinaryRoundLaw ops .mul
      (Dedekind.mul (selection.ofRat (centeredOut index)) (selection.ofRat (centeredOut index)))
      (sqOut index))
    (sumSqTree : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) depth
      ((Shape.enumerate shape).map fun index => selection.ofRat (sqOut index)) sumSqHat)
    (varMeanNoOverflow :
      rmsMeanSqBound ops depth (shapeSize shape) (2 * mX)
        (layerCenterErr ops depth (shapeSize shape) mX epsX) < ops.format.overflowThreshold)
    (varMeanLaw : OpBinaryRoundLaw ops .div
      (Dedekind.div sumSqHat (selection.ofRat (shapeSize shape))) varMeanOut)
    (varNoOverflow :
      rmsMeanSqErr ops depth (shapeSize shape) (2 * mX)
        (layerCenterErr ops depth (shapeSize shape) mX epsX) + (2 * mX) * (2 * mX) + eps <
        ops.format.overflowThreshold)
    (varLaw : OpBinaryRoundLaw ops .add
      (Dedekind.add (selection.ofRat varMeanOut) (selection.ofRat eps)) varOut)
    (varMargin :
      rmsVarErr ops depth (shapeSize shape) eps (2 * mX)
        (layerCenterErr ops depth (shapeSize shape) mX epsX) < eps)
    (sqrtNoOverflow : lt (sqrt (NNReal.ofReal (selection.ofRat varOut))).val
      (selection.ofRat ops.format.overflowThreshold))
    (sqrtRelSmall :
      rmsSqrtRelErr ops depth (shapeSize shape) eps sFloor (2 * mX)
        (layerCenterErr ops depth (shapeSize shape) mX epsX) < 1)
    (sqrtLaw : OpUnaryRoundLaw ops .sqrt
      (sqrt (NNReal.ofReal (selection.ofRat varOut))).val sqrtOut)
    (divNoOverflow :
      (layerCenterErr ops depth (shapeSize shape) mX epsX + 2 * mX) /
        (rmsLoS ops depth (shapeSize shape) eps sFloor (2 * mX)
          (layerCenterErr ops depth (shapeSize shape) mX epsX) * sFloor) <
        ops.format.overflowThreshold)
    (divLaws : ∀ index, OpBinaryRoundLaw ops .div
      (Dedekind.div (selection.ofRat (centeredOut index)) (selection.ofRat sqrtOut))
      (out index)) :
    TensorInfClose shape (layerNormError ops depth (shapeSize shape) eps sFloor mX epsX)
      (fun index => selection.ofRat (out index)) (exactLayerNorm shape eps x) := by
  have meanClose := mean_block_enclosure sizePos boundX closeX smallAddDepth
    sumMeanTree meanNoOverflow meanLaw
  have constMeanBound : TensorInfBound shape mX (fun _ => exactMean shape x) :=
    ⟨boundX.1, fun _ => exactMean_abs_le sizePos boundX⟩
  have constMeanClose : TensorInfClose shape (meanError ops depth (shapeSize shape) mX epsX)
      (fun _ => selection.ofRat meanOut) (fun _ => exactMean shape x) :=
    ⟨meanClose.1, fun _ => meanClose⟩
  have centeredClose : TensorInfClose shape (layerCenterErr ops depth (shapeSize shape) mX epsX)
      (fun index => selection.ofRat (centeredOut index))
      (fun index => Dedekind.sub (x index) (exactMean shape x)) :=
    TensorInfClose.sub_op closeX constMeanClose boundX constMeanBound centerNoOverflow centerLaws
  have centeredBound := centered_infBound sizePos boundX
  exact rmsNorm_block_enclosure sizePos epsPos sFloorPos sqLe centeredBound centeredClose
    noSqOverflow sqLaws smallAddDepth sumSqTree varMeanNoOverflow varMeanLaw
    varNoOverflow varLaw varMargin sqrtNoOverflow sqrtRelSmall sqrtLaw
    divNoOverflow divLaws

/-! ### Compact affine forms for small correlated scalar subterms -/

/-- Environment mapping finite noise symbol IDs to reals in `[-1, 1]`. -/
abbrev NoiseEnv := Nat → DomainReal

/-- Every noise symbol lies in `[-1, 1]`. -/
def ValidNoise (env : NoiseEnv) : Prop :=
  ∀ sym, le (abs (env sym)) one

/-- Compact affine form `center + ∑ (sym, coeff) * ε_sym ± err` over a finite
noise-symbol list, tracking first-order linear correlations across shared inputs. -/
structure AffineForm where
  center : Rat
  terms : List (Nat × Rat)
  err : Rat
  deriving DecidableEq, Repr

/-- Insert or merge `(sym, coeff)` into an association list of noise-symbol coefficients,
dropping exact zero cancellations. -/
def addNoiseTerm (sym : Nat) (coeff : Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => if coeff == 0 then [] else [(sym, coeff)]
  | (k, v) :: rest =>
      if k == sym then
        if v + coeff == 0 then rest else (k, v + coeff) :: rest
      else
        (k, v) :: addNoiseTerm sym coeff rest

/-- Merge two noise-symbol lists by summing coefficients on matching symbols. -/
def mergeNoiseTerms (left : List (Nat × Rat)) : List (Nat × Rat) → List (Nat × Rat)
  | [] => left
  | (k, v) :: rest => mergeNoiseTerms (addNoiseTerm k v left) rest

/-- Negate all noise-symbol coefficients. -/
def negNoiseTerms (terms : List (Nat × Rat)) : List (Nat × Rat) :=
  terms.map fun (k, v) => (k, -v)

/-- Scale all noise-symbol coefficients by `s`. -/
def scaleNoiseTerms (s : Rat) (terms : List (Nat × Rat)) : List (Nat × Rat) :=
  if s == 0 then [] else terms.map fun (k, v) => (k, s * v)

/-- Evaluate a list of noise terms in `env`. -/
noncomputable def evalNoiseTerms (terms : List (Nat × Rat)) (env : NoiseEnv) : DomainReal :=
  terms.foldr (fun pair acc => Dedekind.add (Dedekind.mul (selection.ofRat pair.2) (env pair.1)) acc)
    zero

/-- Exact linear evaluation `center + ∑ coeff * env sym` of an affine form. -/
noncomputable def AffineForm.eval (form : AffineForm) (env : NoiseEnv) : DomainReal :=
  Dedekind.add (selection.ofRat form.center) (evalNoiseTerms form.terms env)

/-- Total enclosure half-width `∑ |coeff| + err` around `center`. -/
def AffineForm.radius (form : AffineForm) : Rat :=
  form.terms.foldr (fun pair acc => pair.2.abs + acc) form.err

/-- Soundness predicate: `value` lies within `form.err` of the correlated linear evaluation
`form.eval env`. -/
def AffineForm.Contains (form : AffineForm) (env : NoiseEnv) (value : DomainReal) : Prop :=
  0 ≤ form.err ∧ le (abs (Dedekind.sub value (form.eval env))) (selection.ofRat form.err)

/-- Exact constant affine form with zero noise and zero error. -/
def AffineForm.const (c : Rat) : AffineForm :=
  ⟨c, [], 0⟩

/-- Correlated input variable `center + halfWidth * ε_sym` on noise symbol `sym`. -/
def AffineForm.var (sym : Nat) (center halfWidth : Rat) : AffineForm :=
  ⟨center, if halfWidth == 0 then [] else [(sym, halfWidth)], 0⟩

/-- Negate an affine form while preserving noise correlations. -/
def AffineForm.neg (form : AffineForm) : AffineForm :=
  ⟨-form.center, negNoiseTerms form.terms, form.err⟩

/-- Scale an affine form by a rational constant `s`. -/
def AffineForm.scale (s : Rat) (form : AffineForm) : AffineForm :=
  ⟨s * form.center, scaleNoiseTerms s form.terms, s.abs * form.err⟩

/-- Add two affine forms, combining coefficients on shared noise symbols. -/
def AffineForm.add (left right : AffineForm) : AffineForm :=
  ⟨left.center + right.center, mergeNoiseTerms left.terms right.terms, left.err + right.err⟩

/-- Subtract two affine forms, cancelling coefficients on shared noise symbols. -/
def AffineForm.sub (left right : AffineForm) : AffineForm :=
  left.add right.neg

/-- Absorb an additional rounding-error slack `roundErr ≥ 0` into an affine form. -/
def AffineForm.round (form : AffineForm) (roundErr : Rat) : AffineForm :=
  ⟨form.center, form.terms, form.err + roundErr⟩

private theorem evalNoiseTerms_addNoiseTerm (sym : Nat) (coeff : Rat) (env : NoiseEnv) :
    ∀ terms : List (Nat × Rat),
      evalNoiseTerms (addNoiseTerm sym coeff terms) env =
        Dedekind.add (evalNoiseTerms terms env) (Dedekind.mul (selection.ofRat coeff) (env sym))
  | [] => by
      unfold addNoiseTerm
      split
      · rename_i hZero
        have eq0 : coeff = 0 := beq_iff_eq.mp hZero
        subst eq0
        simp only [evalNoiseTerms, List.foldr_nil, ofRat_zero, zero_mul, add_zero]
      · simp only [evalNoiseTerms, List.foldr_cons, List.foldr_nil, add_zero, zero_add]
  | (k, v) :: rest => by
      unfold addNoiseTerm
      by_cases hk : (k == sym) = true
      · have kEq : k = sym := beq_iff_eq.mp hk
        subst kEq
        simp only [hk, ↓reduceIte]
        by_cases hz : (v + coeff == 0) = true
        · have sumZero : v + coeff = 0 := beq_iff_eq.mp hz
          simp only [hz, ↓reduceIte, evalNoiseTerms, List.foldr_cons]
          have cancel : Dedekind.add (Dedekind.mul (selection.ofRat v) (env k))
              (Dedekind.mul (selection.ofRat coeff) (env k)) = zero := by
            rw [← add_mul, ← ofRat_add, sumZero, ofRat_zero, zero_mul]
          real_grind
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, evalNoiseTerms, List.foldr_cons,
            ofRat_add, add_mul]
          real_grind
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalNoiseTerms, List.foldr_cons]
        have ih := evalNoiseTerms_addNoiseTerm sym coeff env rest
        unfold evalNoiseTerms at ih
        rw [ih]
        real_grind

private theorem evalNoiseTerms_merge (env : NoiseEnv) :
    ∀ left right : List (Nat × Rat),
      evalNoiseTerms (mergeNoiseTerms left right) env =
        Dedekind.add (evalNoiseTerms left env) (evalNoiseTerms right env)
  | left, [] => by simp only [mergeNoiseTerms, evalNoiseTerms, List.foldr_nil, add_zero]
  | left, (k, v) :: rest => by
      simp only [mergeNoiseTerms]
      rw [evalNoiseTerms_merge env (addNoiseTerm k v left) rest,
        evalNoiseTerms_addNoiseTerm k v env left]
      simp only [evalNoiseTerms, List.foldr_cons]
      real_grind

private theorem evalNoiseTerms_neg (env : NoiseEnv) :
    ∀ terms : List (Nat × Rat),
      evalNoiseTerms (negNoiseTerms terms) env = Dedekind.neg (evalNoiseTerms terms env)
  | [] => by simp only [negNoiseTerms, List.map_nil, evalNoiseTerms, List.foldr_nil, neg_zero]
  | (k, v) :: rest => by
      simp only [negNoiseTerms, List.map_cons, evalNoiseTerms, List.foldr_cons, ofRat_neg, neg_mul]
      have ih := evalNoiseTerms_neg env rest
      unfold evalNoiseTerms negNoiseTerms at ih
      rw [ih]
      real_grind

private theorem evalNoiseTerms_scale (s : Rat) (env : NoiseEnv) (terms : List (Nat × Rat)) :
    evalNoiseTerms (scaleNoiseTerms s terms) env =
      Dedekind.mul (selection.ofRat s) (evalNoiseTerms terms env) := by
  unfold scaleNoiseTerms
  by_cases hs : (s == 0) = true
  · have sZero : s = 0 := beq_iff_eq.mp hs
    subst sZero
    simp only [hs, ↓reduceIte, evalNoiseTerms, List.foldr_nil, ofRat_zero, zero_mul]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    induction terms with
    | nil => simp only [List.map_nil, evalNoiseTerms, List.foldr_nil, mul_zero]
    | cons pair rest ih =>
        simp only [List.map_cons, evalNoiseTerms, List.foldr_cons, ofRat_mul, mul_add, mul_assoc]
        unfold evalNoiseTerms at ih
        rw [ih]

private theorem abs_evalNoiseTerms_le (env : NoiseEnv) (valid : ValidNoise env) :
    ∀ terms : List (Nat × Rat),
      le (abs (evalNoiseTerms terms env))
        (selection.ofRat (terms.foldr (fun pair acc => pair.2.abs + acc) 0))
  | [] => by
      simp only [evalNoiseTerms, List.foldr_nil, abs_zero, ofRat_zero]
      exact le_refl zero
  | (k, v) :: rest => by
      simp only [evalNoiseTerms, List.foldr_cons]
      have ih := abs_evalNoiseTerms_le env valid rest
      unfold evalNoiseTerms at ih
      have termBound : le (abs (Dedekind.mul (selection.ofRat v) (env k)))
          (selection.ofRat v.abs) := by
        rw [abs_mul]
        have vAbsEq : abs (selection.ofRat v) = selection.ofRat v.abs := by
          rcases @Rat.le_total 0 v with h | h
          · rw [Rat.abs_of_nonneg h, abs_of_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr h)]
          · have negNonneg : 0 ≤ -v := by grind
            have vAbs : v.abs = -v := by
              rw [← Rat.abs_neg, Rat.abs_of_nonneg negNonneg]
            rw [vAbs, ofRat_neg, abs_of_nonpositive (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr h)]
        rw [vAbsEq]
        have step := mul_le_mul_nonnegative_left (valid k)
          (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (@Rat.abs_nonneg v))
        rwa [mul_one] at step
      rw [ofRat_add]
      exact le_trans (abs_add_le _ _) (add_le_add termBound ih)

private theorem foldr_abs_add_shift (init : Rat) : ∀ terms : List (Nat × Rat),
    terms.foldr (fun pair acc => pair.2.abs + acc) init =
      terms.foldr (fun pair acc => pair.2.abs + acc) 0 + init
  | [] => by simp only [List.foldr_nil, Rat.zero_add]
  | (_, v) :: rest => by
      simp only [List.foldr_cons, foldr_abs_add_shift init rest]
      grind

private theorem foldr_abs_nonneg : ∀ terms : List (Nat × Rat),
    0 ≤ terms.foldr (fun pair acc => pair.2.abs + acc) 0
  | [] => by decide
  | (_, v) :: rest => Rat.add_nonneg (@Rat.abs_nonneg v) (foldr_abs_nonneg rest)

/-- Extract a sound `RealClose` interval around `form.center` with half-width `form.radius`. -/
@[trust_claim] theorem AffineForm.Contains.toRealClose {form : AffineForm} {env : NoiseEnv}
    {value : DomainReal} (contains : form.Contains env value) (valid : ValidNoise env) :
    RealClose form.radius value (selection.ofRat form.center) := by
  have radEq : form.radius =
      form.terms.foldr (fun pair acc => pair.2.abs + acc) 0 + form.err :=
    foldr_abs_add_shift form.err form.terms
  have radNonneg : 0 ≤ form.radius := by
    rw [radEq]
    exact Rat.add_nonneg (foldr_abs_nonneg form.terms) contains.1
  refine ⟨radNonneg, ?_⟩
  have decomp : Dedekind.sub value (selection.ofRat form.center) =
      Dedekind.add (Dedekind.sub value (form.eval env)) (evalNoiseTerms form.terms env) := by
    unfold AffineForm.eval
    real_grind
  rw [decomp, radEq, ofRat_add, add_comm]
  exact le_trans (abs_add_le _ _)
    (add_le_add (abs_evalNoiseTerms_le env valid form.terms) contains.2)

@[trust_claim] theorem AffineForm.Contains.const (c : Rat) (env : NoiseEnv) :
    (AffineForm.const c).Contains env (selection.ofRat c) := by
  refine ⟨Rat.le_refl, ?_⟩
  simp only [AffineForm.const, AffineForm.eval, evalNoiseTerms, List.foldr_nil, add_zero,
    sub_self, abs_zero, ofRat_zero]
  exact le_refl zero

@[trust_claim] theorem AffineForm.Contains.var (sym : Nat) (center halfWidth : Rat)
    (env : NoiseEnv) :
    (AffineForm.var sym center halfWidth).Contains env
      (Dedekind.add (selection.ofRat center) (Dedekind.mul (selection.ofRat halfWidth) (env sym))) := by
  refine ⟨Rat.le_refl, ?_⟩
  unfold AffineForm.var AffineForm.eval
  by_cases hz : (halfWidth == 0) = true
  · have eq0 : halfWidth = 0 := beq_iff_eq.mp hz
    subst eq0
    simp only [hz, ↓reduceIte, evalNoiseTerms, List.foldr_nil, ofRat_zero, zero_mul, add_zero,
      sub_self, abs_zero]
    exact le_refl zero
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, evalNoiseTerms, List.foldr_cons, List.foldr_nil,
      add_zero, sub_self, abs_zero, ofRat_zero]
    exact le_refl zero

@[trust_claim] theorem AffineForm.Contains.neg {form : AffineForm} {env : NoiseEnv}
    {value : DomainReal} (contains : form.Contains env value) :
    form.neg.Contains env (Dedekind.neg value) := by
  refine ⟨contains.1, ?_⟩
  unfold AffineForm.neg AffineForm.eval
  rw [ofRat_neg, evalNoiseTerms_neg]
  have diffEq : Dedekind.sub (Dedekind.neg value)
      (Dedekind.add (Dedekind.neg (selection.ofRat form.center))
        (Dedekind.neg (evalNoiseTerms form.terms env))) =
      Dedekind.neg (Dedekind.sub value (form.eval env)) := by
    unfold AffineForm.eval
    real_grind
  rw [diffEq, abs_neg]
  exact contains.2

@[trust_claim] theorem AffineForm.Contains.add {left right : AffineForm} {env : NoiseEnv}
    {a b : DomainReal} (hLeft : left.Contains env a) (hRight : right.Contains env b) :
    (left.add right).Contains env (Dedekind.add a b) := by
  refine ⟨Rat.add_nonneg hLeft.1 hRight.1, ?_⟩
  unfold AffineForm.add AffineForm.eval
  rw [ofRat_add, evalNoiseTerms_merge]
  have diffEq : Dedekind.sub (Dedekind.add a b)
      (Dedekind.add (Dedekind.add (selection.ofRat left.center) (selection.ofRat right.center))
        (Dedekind.add (evalNoiseTerms left.terms env) (evalNoiseTerms right.terms env))) =
      Dedekind.add (Dedekind.sub a (left.eval env)) (Dedekind.sub b (right.eval env)) := by
    unfold AffineForm.eval
    real_grind
  rw [diffEq, ofRat_add]
  exact le_trans (abs_add_le _ _) (add_le_add hLeft.2 hRight.2)

@[trust_claim] theorem AffineForm.Contains.sub {left right : AffineForm} {env : NoiseEnv}
    {a b : DomainReal} (hLeft : left.Contains env a) (hRight : right.Contains env b) :
    (left.sub right).Contains env (Dedekind.sub a b) := by
  unfold AffineForm.sub
  simpa only [sub_eq_add_neg] using hLeft.add hRight.neg

@[trust_claim] theorem AffineForm.Contains.scale {form : AffineForm} {env : NoiseEnv}
    {value : DomainReal} (s : Rat) (contains : form.Contains env value) :
    (form.scale s).Contains env (Dedekind.mul (selection.ofRat s) value) := by
  refine ⟨Rat.mul_nonneg (@Rat.abs_nonneg s) contains.1, ?_⟩
  unfold AffineForm.scale AffineForm.eval
  rw [ofRat_mul, evalNoiseTerms_scale, ← mul_add]
  change le (abs (Dedekind.sub (Dedekind.mul (selection.ofRat s) value)
      (Dedekind.mul (selection.ofRat s) (form.eval env))))
    (selection.ofRat (s.abs * form.err))
  rw [← mul_sub, abs_mul, ofRat_mul]
  have sAbsEq : abs (selection.ofRat s) = selection.ofRat s.abs := by
    rcases @Rat.le_total 0 s with h | h
    · rw [Rat.abs_of_nonneg h, abs_of_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr h)]
    · have negN : 0 ≤ -s := by grind
      have eq : s.abs = -s := by rw [← Rat.abs_neg, Rat.abs_of_nonneg negN]
      rw [eq, ofRat_neg, abs_of_nonpositive (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr h)]
  rw [sAbsEq]
  exact mul_le_mul_nonnegative_left contains.2
    (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (@Rat.abs_nonneg s))

@[trust_claim] theorem AffineForm.Contains.round {form : AffineForm} {env : NoiseEnv}
    {exactVal roundedVal : DomainReal} {roundErr : Rat}
    (contains : form.Contains env exactVal)
    (roundClose : RealClose roundErr roundedVal exactVal) :
    (form.round roundErr).Contains env roundedVal := by
  refine ⟨Rat.add_nonneg contains.1 roundClose.1, ?_⟩
  have evalEq : (form.round roundErr).eval env = form.eval env := rfl
  rw [evalEq]
  dsimp only [AffineForm.round]
  rw [ofRat_add]
  have tri := abs_add_le (Dedekind.sub roundedVal exactVal) (Dedekind.sub exactVal (form.eval env))
  rw [sub_add_sub] at tri
  rw [add_comm]
  exact le_trans tri (add_le_add roundClose.2 contains.2)

private theorem mergeNoiseTerms_cancel_nodup : ∀ terms : List (Nat × Rat),
    (terms.map Prod.fst).Nodup → mergeNoiseTerms terms (negNoiseTerms terms) = []
  | [], _ => rfl
  | (k, v) :: rest, nodup => by
      simp only [negNoiseTerms, List.map_cons, mergeNoiseTerms, addNoiseTerm, beq_self_eq_true,
        ↓reduceIte]
      have sumZero : (v + -v == 0) = true := beq_iff_eq.mpr (by grind)
      simp only [sumZero, ↓reduceIte]
      have restNodup : (rest.map Prod.fst).Nodup := (List.pairwise_cons.mp nodup).2
      exact mergeNoiseTerms_cancel_nodup rest restNodup

/-- Exact `x - x` cancellation in `AffineForm`: subtracting any nodup affine form from
itself cancels every correlated noise term to `[]`, reducing the output radius strictly
to `2 * form.err` (zero when `form` is an exact variable) plus any rounding slack `roundErr`,
completely independent of the input's interval width. -/
@[trust_claim] theorem AffineForm.sub_self_cancel (form : AffineForm) (roundErr : Rat)
    (nodup : (form.terms.map Prod.fst).Nodup) :
    ((form.sub form).round roundErr).center = 0 ∧
      ((form.sub form).round roundErr).terms = [] ∧
      ((form.sub form).round roundErr).radius = (form.err + form.err) + roundErr := by
  have termsNil : mergeNoiseTerms form.terms (negNoiseTerms form.terms) = [] :=
    mergeNoiseTerms_cancel_nodup form.terms nodup
  have cZero : form.center + -form.center = 0 := by grind
  refine ⟨cZero, termsNil, ?_⟩
  simp only [AffineForm.round, AffineForm.sub, AffineForm.add, AffineForm.neg, AffineForm.radius,
    termsNil, List.foldr_nil]

end RePPL.Execution.Error.BlockIdioms
