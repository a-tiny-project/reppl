module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Distributions.Functions.List
public import RePPL.Ch.Surface.Derived.Bool
public import Probability.Analysis.Arctangent.Inverse
public import Probability.Analysis.Trigonometric.Pi
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The angle of a point in the plane

`atan2Of y x` is the angle of the point `(x, y)`, in `(-π, π]`, built from the
row `atan`, the comparisons and `π`. The classifier `classify .nonzero` reads `x` as
a nonzero off the vertical axis, where the angle reads `atan (y / x)` at
`x > 0` and adds or subtracts `π` by the sign of `y` at `x < 0`; every
division is by a nonzero. On the axis the angle reads `±π/2`, with `0` at the
origin. The branch cut on the negative real axis stays in this code, so λCh
needs no two-argument row.

Its equation is `angle y x`, a Lean function with the same cases
(`atan2Of_eval`). Two facts make it the angle: `angle_range` places it in
`(-π, π]`, and `angle_polar` says that away from the origin, any nonnegative
`r` with `r² = x² + y²` has `r cos θ = x` and `r sin θ = y`. The proofs use the
arctangent's inverse facts (`sin_atan`, `cos_atan_sq`, `cos_atan_positive`)
and the values of sine and cosine at `π/2` and `π`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.Atan2

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub neg div zero one lt le selection)
open Probability.Analysis (sin cos atan pi pi_positive sin_add cos_add sin_neg cos_neg sin_pi cos_pi
  sin_half_pi cos_half_pi sin_atan cos_atan_sq cos_atan_positive atan_lt_half_pi
  neg_half_pi_lt_atan atan_strictMono atan_monotone atan_zero)
open Probability.Analysis.Real (half)

section Code

variable {c : Ctx}

/-- `π / 2`, divided by the positive literal `2`. -/
def halfPi : Val c (.real .all) := ch% toReal (π : ℝ>0) / (2 : ℝ>0)

/-- `atan (y / x)` beneath the nonzero `x` bound at the head. -/
def ratio (y : Val c (.real .all)) : Val (.real .nonzero :: c) (.real .all) := ch% x ⊢ atan (y / x)

/-- The angle of the point `(x, y)`: `±π/2` or `0` on the vertical axis,
`atan (y / x)` on the right half-plane, and that shifted by `π` on the left. -/
def atan2Of (y x : Val c (.real .all)) : Val c (.real .all) :=
  let quotientAngle := ratio y
  ch% match toNonzero? x with
  | inl axis =>
      if 0 < y then halfPi else if y < 0 then -halfPi else 0
  | inr nonzero =>
      if 0 < x then quotientAngle
      else if y < 0 then quotientAngle - toReal (π : ℝ>0)
      else quotientAngle + toReal (π : ℝ>0)

end Code

/-! ### The angle -/

/-- The value `atan2Of` computes, case by case. -/
noncomputable def angle (y x : Carrier) : Carrier :=
  match base.lt (selection.ofRat 0) x with
  | true => atan (div y x)
  | false =>
      match base.lt x (selection.ofRat 0) with
      | true =>
          match base.lt y (selection.ofRat 0) with
          | true => sub (atan (div y x)) pi
          | false => add (atan (div y x)) pi
      | false =>
          match base.lt (selection.ofRat 0) y with
          | true => half pi
          | false =>
              match base.lt y (selection.ofRat 0) with
              | true => neg (half pi)
              | false => selection.ofRat 0

private theorem not_lt_of_test {left right : Carrier} (test : base.lt left right = false) :
    ¬lt left right :=
  fun less => by rw [List.realLt_true.mpr less] at test; exact Bool.noConfusion test

@[trust_claim] theorem atan2Of_eval {c : Ctx} (y x : Val c (.real .all)) (pure : Pure (atan2Of y x))
    (yPure : Pure y) (xPure : Pure x) (env : Env base c) :
    ((atan2Of y x).eval base pure env).val =
      angle (y.eval base yPure env).val (x.eval base xPure env).val := by
  revert pure
  unfold atan2Of ratio halfPi
  intro pure
  have literal : base.rat 0 = selection.ofRat 0 := rfl
  simp only [phrase_eval, BinaryOp.eval, UnaryOp.eval, NullaryOp.eval, LiteralForm.denote,
    Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken, literal]
  unfold angle
  by_cases axis : (x.eval base xPure env).val = zero
  · have classified : base.classify .nonzero (x.eval base xPure env).val = .inl () :=
      classify_of_not_holds (holds := Domain.nonzero.Holds) (value := (x.eval base xPure env).val)
        fun away => away axis
    have right : base.lt (selection.ofRat 0) zero = false := by
      rw [Dedekind.ofRat_zero]
      exact Bool.eq_false_iff.mpr fun less => Dedekind.lt_irrefl zero (List.realLt_true.mp less)
    have left : base.lt zero (selection.ofRat 0) = false := by
      rw [Dedekind.ofRat_zero]
      exact Bool.eq_false_iff.mpr fun less => Dedekind.lt_irrefl zero (List.realLt_true.mp less)
    simp only [classified]
    rw [axis]
    simp only [right, left]
    generalize base.lt (selection.ofRat 0) (y.eval base yPure env).val = upward
    generalize base.lt (y.eval base yPure env).val (selection.ofRat 0) = downward
    cases upward <;> cases downward <;> rfl
  · have classified : base.classify .nonzero (x.eval base xPure env).val =
        .inr ⟨(x.eval base xPure env).val, axis⟩ :=
      classify_of_holds (holds := Domain.nonzero.Holds) axis
    simp only [classified]
    cases rightward : base.lt (selection.ofRat 0) (x.eval base xPure env).val
    · have leftward : base.lt (x.eval base xPure env).val (selection.ofRat 0) = true := by
        rw [Dedekind.ofRat_zero] at rightward ⊢
        rcases Dedekind.lt_trichotomy zero (x.eval base xPure env).val with above | equal | below
        · exact absurd above (not_lt_of_test rightward)
        · exact absurd equal.symm axis
        · exact List.realLt_true.mpr below
      simp only [leftward]
      generalize base.lt (y.eval base yPure env).val (selection.ofRat 0) = downward
      cases downward <;> rfl
    · rfl

/-! ### Arithmetic -/

private theorem positive_of_test {left right : Carrier} (test : base.lt left right = true) :
    lt left right :=
  List.realLt_true.mp test

/-- Of two nonnegative reals, equal squares give equal values. -/
private theorem eq_of_mul_self_eq {first second : Carrier} (firstNonnegative : le zero first)
    (secondNonnegative : le zero second) (squares : mul first first = mul second second) :
    first = second := by
  have product : mul (sub first second) (add first second) = zero := by real_grind
  rcases Dedekind.mul_eq_zero_iff.mp product with difference | total
  · real_grind
  · real_grind

private theorem cos_sub_pi (angle : Carrier) : cos (sub angle pi) = neg (cos angle) := by
  rw [Dedekind.sub_eq_add_neg, cos_add, cos_neg, sin_neg, cos_pi, sin_pi]
  real_grind

private theorem sin_sub_pi (angle : Carrier) : sin (sub angle pi) = neg (sin angle) := by
  rw [Dedekind.sub_eq_add_neg, sin_add, cos_neg, sin_neg, cos_pi, sin_pi]
  real_grind

private theorem cos_add_pi (angle : Carrier) : cos (add angle pi) = neg (cos angle) := by
  rw [cos_add, cos_pi, sin_pi]
  real_grind

private theorem sin_add_pi (angle : Carrier) : sin (add angle pi) = neg (sin angle) := by
  rw [sin_add, cos_pi, sin_pi]
  real_grind

/-- Away from the vertical axis, `r cos (atan (y / x))` squares to `x²`. -/
private theorem radius_cos_sq {y x radius : Carrier} (nonzero : x ≠ zero)
    (root : mul radius radius = add (mul x x) (mul y y)) :
    mul (mul radius (cos (atan (div y x)))) (mul radius (cos (atan (div y x)))) = mul x x := by
  have squared := cos_atan_sq (div y x)
  generalize cos (atan (div y x)) = cosine at *
  real_grind

private theorem radius_cos_nonnegative {y x radius : Carrier} (nonnegative : le zero radius) :
    le zero (mul radius (cos (atan (div y x)))) := by
  have positive := cos_atan_positive (div y x)
  generalize cos (atan (div y x)) = cosine at *
  have product := Dedekind.mul_self_nonnegative radius
  rcases Dedekind.lt_trichotomy zero radius with above | equal | below
  · exact (Dedekind.mul_positive above positive).1
  · rw [← equal]
    real_grind
  · real_grind

/-- On the right half-plane, `r cos θ = x` and `r sin θ = y`. -/
private theorem polar_right {y x radius : Carrier} (right : lt zero x)
    (nonnegative : le zero radius) (root : mul radius radius = add (mul x x) (mul y y)) :
    mul radius (cos (atan (div y x))) = x ∧ mul radius (sin (atan (div y x))) = y := by
  have nonzero := Dedekind.nonzero_of_positive right
  have first : mul radius (cos (atan (div y x))) = x :=
    eq_of_mul_self_eq (radius_cos_nonnegative nonnegative) right.1 (radius_cos_sq nonzero root)
  refine ⟨first, ?_⟩
  rw [sin_atan]
  generalize cos (atan (div y x)) = cosine at *
  real_grind

/-- On the left half-plane, `r cos (atan (y / x)) = -x`, and the shift by `π`
turns both signs. -/
private theorem polar_left {y x radius : Carrier} (left : lt x zero) (nonnegative : le zero radius)
    (root : mul radius radius = add (mul x x) (mul y y)) :
    mul radius (cos (atan (div y x))) = neg x ∧ mul radius (sin (atan (div y x))) = neg y := by
  have nonzero : x ≠ zero := fun equal =>
    Dedekind.lt_irrefl zero (by rw [equal] at left; exact left)
  have flipped : le zero (neg x) := by real_grind
  have first : mul radius (cos (atan (div y x))) = neg x :=
    eq_of_mul_self_eq (radius_cos_nonnegative nonnegative) flipped
      (by rw [radius_cos_sq nonzero root]; real_grind)
  refine ⟨first, ?_⟩
  rw [sin_atan]
  generalize cos (atan (div y x)) = cosine at *
  real_grind

/-- On the vertical axis, a nonnegative root of `y²` is `|y|`. -/
private theorem axis_radius {y radius : Carrier} (nonnegative : le zero radius)
    (root : mul radius radius = add (mul zero zero) (mul y y)) :
    (lt zero y → radius = y) ∧ (lt y zero → radius = neg y) := by
  refine ⟨fun above =>
      eq_of_mul_self_eq nonnegative above.1
        (by rw [root]; real_grind),
    fun below => eq_of_mul_self_eq nonnegative (by real_grind) (by rw [root]; real_grind)⟩

/-! ### The contract -/

/-- Away from the origin, the angle points at `(x, y)`: any nonnegative `r`
with `r² = x² + y²` has `r cos θ = x` and `r sin θ = y`. -/
@[trust_claim] theorem angle_polar {y x radius : Carrier} (away : x ≠ zero ∨ y ≠ zero)
    (nonnegative : le zero radius) (root : mul radius radius = add (mul x x) (mul y y)) :
    mul radius (cos (angle y x)) = x ∧ mul radius (sin (angle y x)) = y := by
  unfold angle
  split
  next right =>
    rw [Dedekind.ofRat_zero] at right
    exact polar_right (positive_of_test right) nonnegative root
  next notRight =>
    rw [Dedekind.ofRat_zero] at notRight
    have notRight := not_lt_of_test notRight
    split
    next left =>
      rw [Dedekind.ofRat_zero] at left
      obtain ⟨first, second⟩ := polar_left (positive_of_test left) nonnegative root
      split
      · rw [cos_sub_pi, sin_sub_pi]
        constructor <;> real_grind
      · rw [cos_add_pi, sin_add_pi]
        constructor <;> real_grind
    next notLeft =>
      rw [Dedekind.ofRat_zero] at notLeft
      have notLeft := not_lt_of_test notLeft
      have vertical : x = zero := by
        rcases Dedekind.lt_trichotomy zero x with above | equal | below
        · exact absurd above notRight
        · exact equal.symm
        · exact absurd below notLeft
      subst vertical
      have nonzero : y ≠ zero := away.resolve_left fun wrong => wrong rfl
      obtain ⟨upward, downward⟩ := axis_radius nonnegative root
      split
      next above =>
        rw [Dedekind.ofRat_zero] at above
        rw [cos_half_pi, sin_half_pi, upward (positive_of_test above)]
        constructor <;> real_grind
      next notAbove =>
        rw [Dedekind.ofRat_zero] at notAbove
        split
        next below =>
          rw [Dedekind.ofRat_zero] at below
          rw [cos_neg, sin_neg, cos_half_pi, sin_half_pi, downward (positive_of_test below)]
          constructor <;> real_grind
        next notBelow =>
          rw [Dedekind.ofRat_zero] at notBelow
          have flat : y = zero := by
            rcases Dedekind.lt_trichotomy zero y with above | equal | below
            · exact absurd above (not_lt_of_test notAbove)
            · exact equal.symm
            · exact absurd below (not_lt_of_test notBelow)
          exact absurd flat nonzero

/-- The angle lies in `(-π, π]`. -/
@[trust_claim] theorem angle_range (y x : Carrier) :
    lt (neg pi) (angle y x) ∧ le (angle y x) pi := by
  have positive := pi_positive
  unfold angle
  split
  next right =>
    have above := neg_half_pi_lt_atan (div y x)
    have below := atan_lt_half_pi (div y x)
    unfold half Probability.Analysis.Real.two at above below
    constructor <;> real_grind
  next =>
    split
    next left =>
      rw [Dedekind.ofRat_zero] at left
      have leftward := positive_of_test left
      have below := atan_lt_half_pi (div y x)
      unfold half Probability.Analysis.Real.two at below
      split
      next downward =>
        rw [Dedekind.ofRat_zero] at downward
        have negative := positive_of_test downward
        have ratio : lt zero (div y x) := by
          have quotient := Dedekind.div_positive (Dedekind.neg_positive_of_negative negative)
            (Dedekind.neg_positive_of_negative leftward)
          have same : div (neg y) (neg x) = div y x := by
            have nonzero := Dedekind.nonzero_of_positive (Dedekind.neg_positive_of_negative leftward)
            real_grind
          rwa [same] at quotient
        have angled := atan_strictMono ratio
        rw [atan_zero] at angled
        constructor <;> real_grind
      next upward =>
        rw [Dedekind.ofRat_zero] at upward
        have nonnegative : ¬lt y zero := not_lt_of_test upward
        have ratio : le (div y x) zero := by
          rcases Dedekind.lt_trichotomy zero y with above | equal | below
          · have quotient := Dedekind.div_positive above (Dedekind.neg_positive_of_negative leftward)
            have same : div y x = neg (div y (neg x)) := by
              have nonzero := Dedekind.nonzero_of_positive (Dedekind.neg_positive_of_negative leftward)
              real_grind
            rw [same]
            real_grind
          · rw [← equal]
            real_grind
          · exact absurd below nonnegative
        have angled := atan_monotone ratio
        have lower := neg_half_pi_lt_atan (div y x)
        rw [atan_zero] at angled
        unfold half Probability.Analysis.Real.two at lower
        constructor <;> real_grind
    next =>
      split
      · unfold half Probability.Analysis.Real.two
        constructor <;> real_grind
      · split
        · unfold half Probability.Analysis.Real.two
          constructor <;> real_grind
        · constructor <;> real_grind

end RePPL.Distributions.Functions.Atan2

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
