import RePPL.Functions.List
import Problib.Analysis.Arctangent.Inverse
import Problib.Analysis.Trigonometric.Pi
import Problib.Real.Grind
import Trust.Claim

/-! # The angle of a point in the plane

`atan2Of y x` is the angle of the point `(x, y)`, in `(-π, π]`, built from the
row `atan`, the comparisons and `π`. It reads `atan (y / x)` at `x > 0`, adds
or subtracts `π` by the sign of `y` at `x < 0`, and reads `±π/2` on the
vertical axis, with `0` at the origin. The branch cut on the negative real
axis stays in this code, so λCh needs no two-argument row.

Its equation is `angle y x`, a Lean function with the same cases
(`atan2Of_eval`). Two facts make it the angle: `angle_range` places it in
`(-π, π]`, and `angle_polar` says that away from the origin, any nonnegative
`r` with `r² = x² + y²` has `r cos θ = x` and `r sin θ = y`. The proofs use the
arctangent's inverse facts (`sin_atan`, `cos_atan_sq`, `cos_atan_positive`)
and the values of sine and cosine at `π/2` and `π`.
-/

set_option autoImplicit false

namespace RePPL.Functions

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Real Problib.Real.Construction
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul sub neg div zero one lt le selection)
open Problib.Analysis (sin cos atan pi pi_positive sin_add cos_add sin_neg cos_neg sin_pi cos_pi
  sin_half_pi cos_half_pi sin_atan cos_atan_sq cos_atan_positive atan_lt_half_pi
  neg_half_pi_lt_atan atan_strictMono atan_monotone atan_zero)
open Problib.Analysis.Real (half)

section Code

variable {c : Ctx}

/-- `π / 2`. -/
def halfPi : Val c .real := .realDiv (.positiveToReal .positivePi) (.real 2)

/-- The angle of the point `(x, y)`: `atan (y / x)` on the right half-plane,
shifted by `π` on the left half-plane, and `±π/2` or `0` on the vertical axis. -/
def atan2Of (y x : Val c .real) : Val c .real :=
  .ite (.realLt (.real 0) x) (.atan (.realDiv y x))
    (.ite (.realLt x (.real 0))
      (.ite (.realLt y (.real 0))
        (.realSub (.atan (.realDiv y x)) (.positiveToReal .positivePi))
        (.realAdd (.atan (.realDiv y x)) (.positiveToReal .positivePi)))
      (.ite (.realLt (.real 0) y) halfPi
        (.ite (.realLt y (.real 0)) (.realNeg halfPi) (.real 0))))

end Code

/-! ### The angle -/

/-- The value `atan2Of` computes, case by case. -/
noncomputable def angle (y x : Carrier) : Carrier :=
  match base.realLt (selection.ofRat 0) x with
  | true => atan (div y x)
  | false =>
      match base.realLt x (selection.ofRat 0) with
      | true =>
          match base.realLt y (selection.ofRat 0) with
          | true => sub (atan (div y x)) pi
          | false => add (atan (div y x)) pi
      | false =>
          match base.realLt (selection.ofRat 0) y with
          | true => half pi
          | false =>
              match base.realLt y (selection.ofRat 0) with
              | true => neg (half pi)
              | false => selection.ofRat 0

@[trust_claim] theorem atan2Of_eval {c : Ctx} (y x : Val c .real) (pure : Pure (atan2Of y x))
    (yPure : Pure y) (xPure : Pure x) (env : Env base c) :
    (atan2Of y x).eval base pure env = angle (y.eval base yPure env) (x.eval base xPure env) := by
  revert pure
  unfold atan2Of halfPi
  intro pure
  have literal : base.realLiteral 0 = selection.ofRat 0 := rfl
  simp only [Phrase.eval, BinaryOp.eval, literal]
  unfold angle
  generalize base.realLt (selection.ofRat 0) (x.eval base _ env) = rightward
  generalize base.realLt (x.eval base _ env) (selection.ofRat 0) = leftward
  generalize base.realLt (y.eval base _ env) (selection.ofRat 0) = downward
  generalize base.realLt (selection.ofRat 0) (y.eval base _ env) = upward
  cases rightward <;> cases leftward <;> cases downward <;> cases upward <;> rfl

/-! ### Arithmetic -/

private theorem positive_of_test {left right : Carrier}
    (test : base.realLt left right = true) : lt left right :=
  realLt_true.mp test

private theorem not_lt_of_test {left right : Carrier}
    (test : base.realLt left right = false) : ¬lt left right :=
  fun less => by rw [realLt_true.mpr less] at test; exact Bool.noConfusion test

private theorem neg_positive_of_negative {value : Carrier} (negative : lt value zero) :
    lt zero (neg value) := by
  real_grind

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
private theorem polar_left {y x radius : Carrier} (left : lt x zero)
    (nonnegative : le zero radius) (root : mul radius radius = add (mul x x) (mul y y)) :
    mul radius (cos (atan (div y x))) = neg x ∧
      mul radius (sin (atan (div y x))) = neg y := by
  have nonzero : x ≠ zero := fun equal => Dedekind.lt_irrefl zero (by rw [equal] at left; exact left)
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
  refine ⟨fun above => eq_of_mul_self_eq nonnegative above.1 (by rw [root]; real_grind),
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
    unfold half Problib.Analysis.Real.two at above below
    constructor <;> real_grind
  next =>
    split
    next left =>
      rw [Dedekind.ofRat_zero] at left
      have leftward := positive_of_test left
      have below := atan_lt_half_pi (div y x)
      unfold half Problib.Analysis.Real.two at below
      split
      next downward =>
        rw [Dedekind.ofRat_zero] at downward
        have negative := positive_of_test downward
        have ratio : lt zero (div y x) := by
          have quotient := Dedekind.div_positive (neg_positive_of_negative negative)
            (neg_positive_of_negative leftward)
          have same : div (neg y) (neg x) = div y x := by
            have nonzero := Dedekind.nonzero_of_positive (neg_positive_of_negative leftward)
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
          · have quotient := Dedekind.div_positive above (neg_positive_of_negative leftward)
            have same : div y x = neg (div y (neg x)) := by
              have nonzero := Dedekind.nonzero_of_positive (neg_positive_of_negative leftward)
              real_grind
            rw [same]
            real_grind
          · rw [← equal]
            real_grind
          · exact absurd below nonnegative
        have angled := atan_monotone ratio
        have lower := neg_half_pi_lt_atan (div y x)
        rw [atan_zero] at angled
        unfold half Problib.Analysis.Real.two at lower
        constructor <;> real_grind
    next =>
      split
      · unfold half Problib.Analysis.Real.two
        constructor <;> real_grind
      · split
        · unfold half Problib.Analysis.Real.two
          constructor <;> real_grind
        · constructor <;> real_grind

end RePPL.Functions
