module

public import RePPL.Ch.Carrier.Smooth
public import RePPL.Distributions.BernoulliLogit
public import RePPL.Distributions.Normal.Conjugate
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Gaussian.Network.Collapse
public import Probability.Analysis.Pi
public import Probability.Analysis.Real.Monotone
public import Probability.Analysis.Sqrt
public import Probability.Measure.Extended.Conversion
public import Probability.Measure.Integral.Density.Algebra
public import Probability.Measure.Real.Arithmetic
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # Polya-Gamma identities, Jaakkola-Jordan variational bounds, and Gaussian conjugacy

Exact analytic foundations for Polya-Gamma `PG(1, c)` data augmentation of the
Bernoulli-logit likelihood on RePPL's Dedekind real carrier:

1. **Bernoulli-logit factorization**: expresses `exp(y ψ) / (1 + exp ψ)` through
   the centered linear potential `κ = y - 1/2` and the symmetric hyperbolic cosine
   `2 cosh(ψ / 2) = exp(ψ / 2) + exp(-ψ / 2)`.
2. **Exact `PG(1, c)` expectation and Jaakkola-Jordan bound**: defines
   `pgMean c = tanh(c / 2) / (2 c)` (with smooth limit `1 / 4` at `c = 0`) and
   `jjLambda c = pgMean c / 2`, proves `tanh(x) / x` is antitone on `(0, ∞)`,
   and proves the exact global lower bound
   `log BernoulliLogit(y | ψ) ≥ log σ(ξ) + κ ψ - ξ / 2 - λ(ξ)(ψ² - ξ²)`
   with tightness at `ψ = ±ξ` and exact monotone ELBO ascent for both the
   auxiliary `ξ` update and the Gaussian `(μ, v)` coordinate update.
3. **Polson-Scott-Windle Gaussian bridge and exact conditional posteriors**:
   proves that `exp(κ ψ - (ω / 2) ψ²)` equals a positive scale times the Gaussian
   likelihood `N(κ / ω | ψ, 1 / ω)` for every `ω > 0`, yielding exact closed-form
   conditional posterior measure identities for scalar `Normal.Conjugate` models,
   arbitrary linear-Gaussian `Gaussian.Network` models, and `PG(1, 0)` Laplace
   scale mixtures.
4. **MacKay probit moderation**: defines `mackayPredictive μ v = σ(μ / √(1 + (π / 8) v))`
   and proves exact recovery at `v = 0`, monotonicity in `μ`, and strict
   moderation toward `1 / 2` as posterior variance `v` grows.
-/

set_option autoImplicit false

namespace RePPL.Distributions.PolyaGamma.Identity

open RePPL.Ch.Carrier.Smooth
open Probability.Analysis
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Measure
open Probability.Measure.Real
open Probability.Real
open Probability.Real.Construction.Dedekind

noncomputable section

/-! ### Constants and hyperbolic helpers -/

/-- The Dedekind real constant `2`. -/
abbrev two : Carrier := selection.ofRat 2

/-- The Dedekind real constant `4`. -/
abbrev four : Carrier := selection.ofRat 4

/-- The Dedekind real constant `8`. -/
abbrev eight : Carrier := selection.ofRat 8

theorem two_eq : two = add one one := by
  unfold two
  rw [← ofRat_one, ← ofRat_add]
  congr 1
  decide +kernel

theorem two_positive : lt zero two := by
  rw [two_eq]
  exact add_positive one_positive one_positive

theorem two_nonzero : two ≠ zero := nonzero_of_positive two_positive

theorem four_eq : four = mul two two := by
  unfold four two
  rw [← ofRat_mul]
  congr 1
  decide +kernel

theorem four_positive : lt zero four := by
  rw [four_eq]
  exact mul_positive two_positive two_positive

theorem four_nonzero : four ≠ zero := nonzero_of_positive four_positive

theorem eight_eq : eight = mul two four := by
  unfold eight two four
  rw [← ofRat_mul]
  congr 1
  decide +kernel

theorem eight_positive : lt zero eight := by
  rw [eight_eq]
  exact mul_positive two_positive four_positive

theorem eight_nonzero : eight ≠ zero := nonzero_of_positive eight_positive

/-- Twice the hyperbolic cosine: `exp x + exp (-x)`. -/
def twoCosh (x : Carrier) : Carrier := add (exp x) (exp (neg x))

/-- Hyperbolic sine `(exp x - exp (-x)) / 2`. -/
def sinh (x : Carrier) : Carrier := div (sub (exp x) (exp (neg x))) two

/-- Hyperbolic cosine `(exp x + exp (-x)) / 2`. -/
def cosh (x : Carrier) : Carrier := div (twoCosh x) two

theorem twoCosh_positive (x : Carrier) : lt zero (twoCosh x) :=
  tanh_denom_positive x

theorem twoCosh_nonzero (x : Carrier) : twoCosh x ≠ zero :=
  tanh_denom_nonzero x

theorem cosh_positive (x : Carrier) : lt zero (cosh x) :=
  div_positive (twoCosh_positive x) two_positive

theorem cosh_nonzero (x : Carrier) : cosh x ≠ zero :=
  nonzero_of_positive (cosh_positive x)

theorem twoCosh_neg (x : Carrier) : twoCosh (neg x) = twoCosh x := by
  unfold twoCosh
  rw [neg_neg, add_comm]

theorem cosh_neg (x : Carrier) : cosh (neg x) = cosh x := by
  unfold cosh
  rw [twoCosh_neg]

theorem twoCosh_zero : twoCosh zero = two := by
  unfold twoCosh
  rw [neg_zero, exp_zero, two_eq]

theorem cosh_zero : cosh zero = one := by
  unfold cosh
  rw [twoCosh_zero, div_self two_nonzero]

theorem sinh_zero : sinh zero = zero := by
  unfold sinh
  rw [neg_zero, sub_self, zero_div]

theorem tanh_zero : tanh zero = zero := by
  unfold tanh
  rw [neg_zero, sub_self, zero_div]

theorem tanh_neg (x : Carrier) : tanh (neg x) = neg (tanh x) := by
  unfold tanh
  rw [neg_neg, add_comm (exp (neg x)) (exp x), ← neg_sub (exp x) (exp (neg x)), neg_div]

theorem tanh_eq_sinh_div_cosh (x : Carrier) : tanh x = div (sinh x) (cosh x) := by
  unfold tanh sinh cosh twoCosh
  have denNonzero : add (exp x) (exp (neg x)) ≠ zero := twoCosh_nonzero x
  have invNonzero : inverse two ≠ zero := inverse_nonzero two_nonzero
  rw [div_eq_mul_inverse (sub _ _) two, div_eq_mul_inverse (add _ _) two,
    div_eq_mul_inverse (mul (sub _ _) _), inverse_mul denNonzero invNonzero, inverse_inverse,
    div_eq_mul_inverse (sub _ _)]
  have cancel : mul (inverse two) two = one := inverse_mul_cancel two_nonzero
  real_grind

theorem exp_mul_exp_neg (x : Carrier) : mul (exp x) (exp (neg x)) = one := by
  rw [← exp_add, add_neg, exp_zero]

theorem cosh_sq_sub_sinh_sq (x : Carrier) :
    sub (mul (cosh x) (cosh x)) (mul (sinh x) (sinh x)) = one := by
  unfold cosh sinh twoCosh
  have h2nz := two_nonzero
  have h4nz := four_nonzero
  have h4 : mul two two = four := four_eq.symm
  have eprod := exp_mul_exp_neg x
  apply mul_right_cancel_of_nonzero h4nz
  rw [one_mul, sub_mul]
  have leftTerm :
      mul (mul (div (add (exp x) (exp (neg x))) two) (div (add (exp x) (exp (neg x))) two)) four =
        mul (add (exp x) (exp (neg x))) (add (exp x) (exp (neg x))) := by
    rw [four_eq]
    have c1 := div_mul_cancel (add (exp x) (exp (neg x))) h2nz
    real_grind
  have rightTerm :
      mul (mul (div (sub (exp x) (exp (neg x))) two) (div (sub (exp x) (exp (neg x))) two)) four =
        mul (sub (exp x) (exp (neg x))) (sub (exp x) (exp (neg x))) := by
    rw [four_eq]
    have c1 := div_mul_cancel (sub (exp x) (exp (neg x))) h2nz
    real_grind
  rw [leftTerm, rightTerm, four_eq, two_eq]
  real_grind

theorem one_le_cosh (x : Carrier) : le one (cosh x) := by
  have diff : sub (cosh x) one =
      div (mul (sub (exp (div x two)) (exp (neg (div x two))))
        (sub (exp (div x two)) (exp (neg (div x two))))) two := by
    have halfSum : add (div x two) (div x two) = x := by
      have c := div_mul_cancel x two_nonzero
      rw [two_eq] at c
      real_grind
    have sqPos : mul (exp (div x two)) (exp (div x two)) = exp x := by
      rw [← exp_add, halfSum]
    have sqNeg : mul (exp (neg (div x two))) (exp (neg (div x two))) = exp (neg x) := by
      rw [← exp_add, ← neg_add, halfSum]
    have cross := exp_mul_exp_neg (div x two)
    unfold cosh twoCosh
    apply mul_right_cancel_of_nonzero two_nonzero
    rw [sub_mul, div_mul_cancel _ two_nonzero, div_mul_cancel _ two_nonzero, one_mul, two_eq]
    real_grind
  have sqNonneg : le zero (mul (sub (exp (div x two)) (exp (neg (div x two))))
      (sub (exp (div x two)) (exp (neg (div x two))))) := by
    rcases le_total zero (sub (exp (div x two)) (exp (neg (div x two)))) with h | h
    · exact mul_nonnegative h h
    · have nh : le zero (neg (sub (exp (div x two)) (exp (neg (div x two))))) :=
        neg_nonnegative_iff.mpr h
      have := mul_nonnegative nh nh
      real_grind
  have nonneg : le zero (sub (cosh x) one) := by
    rw [diff]
    exact div_nonnegative sqNonneg (le_of_lt two_positive)
  real_grind

theorem tanh_positive {x : Carrier} (hx : lt zero x) : lt zero (tanh x) := by
  unfold tanh
  have hneg : lt (neg x) x := by real_grind
  have hnum : lt zero (sub (exp x) (exp (neg x))) := sub_positive_iff.mpr (exp_strict hneg)
  exact div_positive hnum (twoCosh_positive x)

/-! ### Bernoulli-logit centered factorization -/

/-- Centered binary potential `κ = y - 1/2` for Bernoulli-logit augmentation. -/
def kappa (y : Carrier) : Carrier := sub y (div one two)

/-- Bernoulli-logit probability mass `exp(y ψ) / (1 + exp ψ)`. -/
def bernoulliLogitProb (y ψ : Carrier) : Carrier :=
  div (exp (mul y ψ)) (add one (exp ψ))

theorem bernoulliLogitProb_positive (y ψ : Carrier) : lt zero (bernoulliLogitProb y ψ) :=
  div_positive (exp_positive _) (BernoulliLogit.shifted_positive ψ)

/-- At `y = 1`, `bernoulliLogitProb 1 ψ` equals the logistic sigmoid `σ(ψ)`. -/
@[trust_claim] theorem bernoulliLogitProb_one (ψ : Carrier) :
    bernoulliLogitProb one ψ = logistic ψ := by
  unfold bernoulliLogitProb logistic
  rw [one_mul]
  have d1 := nonzero_of_positive (BernoulliLogit.shifted_positive ψ)
  have d2 := logistic_denom_nonzero ψ
  apply mul_right_cancel_of_nonzero d1
  apply mul_right_cancel_of_nonzero d2
  have h1 : mul (mul (div (exp ψ) (add one (exp ψ))) (add one (exp ψ))) (add one (exp (neg ψ))) =
      mul (exp ψ) (add one (exp (neg ψ))) := by
    rw [div_mul_cancel _ d1]
  have h2 : mul (mul (div one (add one (exp (neg ψ)))) (add one (exp ψ))) (add one (exp (neg ψ))) =
      add one (exp ψ) := by
    rw [mul_assoc, mul_comm (add one (exp ψ)) (add one (exp (neg ψ))), ← mul_assoc,
      div_mul_cancel _ d2, one_mul]
  rw [h1, h2]
  have eprod := exp_mul_exp_neg ψ
  real_grind

/-- At `y = 0`, `bernoulliLogitProb 0 ψ` equals `σ(-ψ)`. -/
@[trust_claim] theorem bernoulliLogitProb_zero (ψ : Carrier) :
    bernoulliLogitProb zero ψ = logistic (neg ψ) := by
  unfold bernoulliLogitProb logistic
  rw [zero_mul, exp_zero, neg_neg]

/-- Polson-Scott-Windle pre-mixture algebraic identity:
`exp(y ψ) / (1 + exp ψ) = exp(κ ψ) / (exp(ψ / 2) + exp(-ψ / 2))`. -/
@[trust_claim] theorem bernoulliLogitProb_factor (y ψ : Carrier) :
    bernoulliLogitProb y ψ = div (exp (mul (kappa y) ψ)) (twoCosh (div ψ two)) := by
  unfold bernoulliLogitProb kappa twoCosh
  have d1 := nonzero_of_positive (BernoulliLogit.shifted_positive ψ)
  have d2 : add (exp (div ψ two)) (exp (neg (div ψ two))) ≠ zero := twoCosh_nonzero (div ψ two)
  have halfSum : add (div ψ two) (div ψ two) = ψ := by
    have c := div_mul_cancel ψ two_nonzero
    rw [two_eq] at c
    real_grind
  have eHalf : mul (exp (div ψ two)) (exp (div ψ two)) = exp ψ := by
    rw [← exp_add, halfSum]
  have eProd := exp_mul_exp_neg (div ψ two)
  have eSplit : exp (mul y ψ) = mul (exp (mul (sub y (div one two)) ψ)) (exp (div ψ two)) := by
    rw [← exp_add]
    congr 1
    have h1 : mul (div one two) ψ = div ψ two := by
      rw [div_eq_mul_inverse, one_mul, div_eq_mul_inverse, mul_comm]
    real_grind
  apply mul_right_cancel_of_nonzero d1
  apply mul_right_cancel_of_nonzero d2
  have h1 : mul (mul (div (exp (mul y ψ)) (add one (exp ψ))) (add one (exp ψ)))
      (add (exp (div ψ two)) (exp (neg (div ψ two)))) =
      mul (exp (mul y ψ)) (add (exp (div ψ two)) (exp (neg (div ψ two)))) := by
    rw [div_mul_cancel _ d1]
  have h2 : mul (mul (div (exp (mul (sub y (div one two)) ψ))
      (add (exp (div ψ two)) (exp (neg (div ψ two))))) (add one (exp ψ)))
      (add (exp (div ψ two)) (exp (neg (div ψ two)))) =
      mul (exp (mul (sub y (div one two)) ψ)) (add one (exp ψ)) := by
    rw [mul_assoc, mul_comm (add one (exp ψ)) (add (exp (div ψ two)) (exp (neg (div ψ two)))),
      ← mul_assoc, div_mul_cancel _ d2]
  rw [h1, h2, eSplit]
  real_grind

/-- Centered log-likelihood identity:
`log BernoulliLogit(y | ψ) = κ ψ - log(exp(ψ / 2) + exp(-ψ / 2))`. -/
@[trust_claim] theorem logBernoulliLogit_eq (y ψ : Carrier) :
    logIntegral (bernoulliLogitProb y ψ) =
      sub (mul (kappa y) ψ) (logIntegral (twoCosh (div ψ two))) := by
  rw [bernoulliLogitProb_factor, div_eq_mul_inverse,
    log_mul _ _ (exp_positive _) (inverse_of_positive_positive (twoCosh_positive _)),
    log_exp, log_inverse _ (twoCosh_positive _), sub_eq_add_neg]

/-- Logistic log-likelihood centered identity:
`log σ(ψ) - ψ / 2 = -log(exp(ψ / 2) + exp(-ψ / 2))`. -/
@[trust_claim] theorem logLogistic_sub_half (ψ : Carrier) :
    sub (logIntegral (logistic ψ)) (div ψ two) = neg (logIntegral (twoCosh (div ψ two))) := by
  rw [← bernoulliLogitProb_one, logBernoulliLogit_eq]
  have hk : mul (kappa one) ψ = div ψ two := by
    unfold kappa
    have h2 : add (div one two) (div one two) = one := by
      have c := div_mul_cancel one two_nonzero
      rw [two_eq] at c
      real_grind
    have hmul : mul (div one two) ψ = div ψ two := by
      rw [div_eq_mul_inverse, one_mul, div_eq_mul_inverse, mul_comm]
    real_grind
  rw [hk]
  real_grind

/-- Compatibility with `RePPL.Distributions.BernoulliLogit.logLikelihood`. -/
@[trust_claim] theorem logBernoulliLogit_one_eq_logLikelihood (ψ : Carrier) :
    logIntegral (bernoulliLogitProb one ψ) = BernoulliLogit.logLikelihood one ψ := by
  rw [bernoulliLogitProb_one]
  unfold logistic BernoulliLogit.logLikelihood
  rw [one_mul, div_eq_mul_inverse, one_mul]

/-! ### Derivatives of hyperbolic functions and monotonicity of `tanh(x) / x` -/

theorem hasDerivative_exp_neg (x : Carrier) :
    HasDerivative (fun t => exp (neg t)) x (neg (exp (neg x))) := by
  have inner : HasDerivative (fun t => neg t) x (neg one) :=
    hasDerivative_neg (hasDerivative_identity x)
  have comp := hasDerivative_comp (hasDerivative_exp (neg x)) inner
  simpa only [mul_neg, mul_one] using comp

theorem hasDerivative_sinh (x : Carrier) : HasDerivative sinh x (cosh x) := by
  have num : HasDerivative (fun t => sub (exp t) (exp (neg t))) x (twoCosh x) := by
    have h := hasDerivative_sub (hasDerivative_exp x) (hasDerivative_exp_neg x)
    have eq : sub (exp x) (neg (exp (neg x))) = twoCosh x := by
      unfold twoCosh
      real_grind
    rwa [eq] at h
  have scaled := hasDerivative_smul (inverse two) num
  have fnEq : (fun t => mul (inverse two) (sub (exp t) (exp (neg t)))) = sinh := by
    funext t
    unfold sinh
    rw [div_eq_mul_inverse, mul_comm]
  have valEq : mul (inverse two) (twoCosh x) = cosh x := by
    unfold cosh
    rw [div_eq_mul_inverse, mul_comm]
  rwa [fnEq, valEq] at scaled

theorem hasDerivative_cosh (x : Carrier) : HasDerivative cosh x (sinh x) := by
  have num : HasDerivative twoCosh x (sub (exp x) (exp (neg x))) := by
    have h := hasDerivative_add (hasDerivative_exp x) (hasDerivative_exp_neg x)
    have eq : add (exp x) (neg (exp (neg x))) = sub (exp x) (exp (neg x)) := by real_grind
    rwa [eq] at h
  have scaled := hasDerivative_smul (inverse two) num
  have fnEq : (fun t => mul (inverse two) (twoCosh t)) = cosh := by
    funext t
    unfold cosh
    rw [div_eq_mul_inverse, mul_comm]
  have valEq : mul (inverse two) (sub (exp x) (exp (neg x))) = sinh x := by
    unfold sinh
    rw [div_eq_mul_inverse, mul_comm]
  rwa [fnEq, valEq] at scaled

theorem hasDerivative_tanh (x : Carrier) :
    HasDerivative tanh x (inverse (mul (cosh x) (cosh x))) := by
  have q := hasDerivative_div (hasDerivative_sinh x) (hasDerivative_cosh x) (cosh_nonzero x)
  have fnEq : (fun t => div (sinh t) (cosh t)) = tanh := funext fun t => (tanh_eq_sinh_div_cosh t).symm
  rw [fnEq, cosh_sq_sub_sinh_sq x, div_eq_mul_inverse, one_mul] at q
  exact q

theorem hasDerivative_logTwoCosh (x : Carrier) :
    HasDerivative (fun t => logIntegral (twoCosh t)) x (tanh x) := by
  have inner : HasDerivative twoCosh x (sub (exp x) (exp (neg x))) := by
    have h := hasDerivative_add (hasDerivative_exp x) (hasDerivative_exp_neg x)
    have eq : add (exp x) (neg (exp (neg x))) = sub (exp x) (exp (neg x)) := by real_grind
    rwa [eq] at h
  have comp := hasDerivative_comp (hasDerivative_log (twoCosh_positive x)) inner
  have eq : mul (inverse (twoCosh x)) (sub (exp x) (exp (neg x))) = tanh x := by
    unfold tanh twoCosh
    rw [div_eq_mul_inverse, mul_comm]
  rwa [eq] at comp

/-- For `u ≥ 0`, `u ≤ sinh u`. -/
theorem self_le_sinh {u : Carrier} (nonneg : le zero u) : le u (sinh u) := by
  have hmono := le_of_hasDerivative_nonnegative
    (function := fun t => sub (sinh t) t)
    (derivative := fun t => sub (cosh t) one)
    (lower := neg one) (upper := add u one)
    (fun t _ _ => hasDerivative_sub (hasDerivative_sinh t) (hasDerivative_identity t))
    (fun t _ _ => by
      have hc := one_le_cosh t
      real_grind)
    (by have := one_positive; real_grind)
    (by have := one_positive; real_grind)
    nonneg
  rw [sinh_zero, sub_self] at hmono
  real_grind

/-- For `x ≥ 0`, `tanh x ≤ x`. -/
theorem tanh_le_self {x : Carrier} (nonneg : le zero x) : le (tanh x) x := by
  have hmono := le_of_hasDerivative_nonnegative
    (function := fun t => sub t (tanh t))
    (derivative := fun t => sub one (inverse (mul (cosh t) (cosh t))))
    (lower := neg one) (upper := add x one)
    (fun t _ _ => hasDerivative_sub (hasDerivative_identity t) (hasDerivative_tanh t))
    (fun t _ _ => by
      have hc := one_le_cosh t
      have hc2 : le one (mul (cosh t) (cosh t)) := by
        have := mul_le_mul_nonnegative_left hc (le_of_lt (cosh_positive t))
        real_grind
      have hpos : lt zero (mul (cosh t) (cosh t)) :=
        mul_positive (cosh_positive t) (cosh_positive t)
      have hinv : le (inverse (mul (cosh t) (cosh t))) one := by
        have d := div_le_div_of_positive one_nonnegative one_positive hc2
        rwa [div_one, div_eq_mul_inverse, one_mul] at d
      real_grind)
    (by have := one_positive; real_grind)
    (by have := one_positive; real_grind)
    nonneg
  rw [tanh_zero, sub_self] at hmono
  real_grind

theorem two_sinh_cosh (t : Carrier) :
    mul two (mul (sinh t) (cosh t)) = sinh (mul two t) := by
  unfold sinh cosh twoCosh
  have h2nz := two_nonzero
  have ePos : mul (exp t) (exp t) = exp (mul two t) := by
    rw [← exp_add, two_eq]
    congr 1
    real_grind
  have eNeg : mul (exp (neg t)) (exp (neg t)) = exp (neg (mul two t)) := by
    rw [← exp_add, two_eq]
    congr 1
    real_grind
  apply mul_right_cancel_of_nonzero two_nonzero
  rw [div_mul_cancel _ two_nonzero]
  have c1 := div_mul_cancel (sub (exp t) (exp (neg t))) h2nz
  have c2 := div_mul_cancel (add (exp t) (exp (neg t))) h2nz
  calc
    mul (mul two (mul (div (sub (exp t) (exp (neg t))) two)
        (div (add (exp t) (exp (neg t))) two))) two
        = mul (mul (div (sub (exp t) (exp (neg t))) two) two)
            (mul (div (add (exp t) (exp (neg t))) two) two) := by real_grind
    _ = mul (sub (exp t) (exp (neg t))) (add (exp t) (exp (neg t))) := by rw [c1, c2]
    _ = sub (mul (exp t) (exp t)) (mul (exp (neg t)) (exp (neg t))) := by real_grind
    _ = sub (exp (mul two t)) (exp (neg (mul two t))) := by rw [ePos, eNeg]

/-- `tanh(t) / t` is antitone on `(0, ∞)`. -/
@[trust_claim] theorem tanh_div_antitone {a b : Carrier} (ha : lt zero a) (hab : le a b) :
    le (div (tanh b) b) (div (tanh a) a) := by
  have hmono := le_of_hasDerivative_nonpositive
    (function := fun t => div (tanh t) t)
    (derivative := fun t =>
      div (sub (mul (inverse (mul (cosh t) (cosh t))) t) (mul (tanh t) one)) (mul t t))
    (lower := zero) (upper := add b one)
    (fun t ht _ => hasDerivative_div (hasDerivative_tanh t) (hasDerivative_identity t)
      (nonzero_of_positive ht))
    (fun t ht _ => by
      have cpos := cosh_positive t
      have c2pos := mul_positive cpos cpos
      have c2nz := nonzero_of_positive c2pos
      have t2pos := mul_positive ht ht
      have h2t : le zero (mul two t) := mul_nonnegative (le_of_lt two_positive) (le_of_lt ht)
      have hsinh := self_le_sinh h2t
      rw [← two_sinh_cosh] at hsinh
      have numLe : le (sub (mul (inverse (mul (cosh t) (cosh t))) t) (mul (tanh t) one)) zero := by
        have scaled :
            mul (sub (mul (inverse (mul (cosh t) (cosh t))) t) (mul (tanh t) one))
              (mul two (mul (cosh t) (cosh t))) =
            sub (mul two t) (mul two (mul (sinh t) (cosh t))) := by
          rw [sub_mul, mul_one, tanh_eq_sinh_div_cosh]
          have hA : mul (mul (inverse (mul (cosh t) (cosh t))) t)
              (mul two (mul (cosh t) (cosh t))) = mul two t := by
            have cancel := inverse_mul_cancel c2nz
            real_grind
          have hB : mul (div (sinh t) (cosh t)) (mul two (mul (cosh t) (cosh t))) =
              mul two (mul (sinh t) (cosh t)) := by
            have cancel := div_mul_cancel (sinh t) (cosh_nonzero t)
            real_grind
          rw [hA, hB]
        have prodPos : lt zero (mul two (mul (cosh t) (cosh t))) :=
          mul_positive two_positive c2pos
        have rhsLe : le (sub (mul two t) (mul two (mul (sinh t) (cosh t)))) zero := by
          real_grind
        rw [← scaled] at rhsLe
        have invPos := inverse_of_positive_positive prodPos
        have mulLe := mul_le_mul_nonnegative_right rhsLe (le_of_lt invPos)
        rw [zero_mul, mul_assoc, mul_inverse_cancel (nonzero_of_positive prodPos), mul_one] at mulLe
        exact mulLe
      rw [div_eq_mul_inverse]
      have invNonneg := le_of_lt (inverse_of_positive_positive t2pos)
      have h := mul_le_mul_nonnegative_right numLe invNonneg
      rwa [zero_mul] at h)
    ha (by have := one_positive; real_grind) hab
  exact hmono

/-! ### Exact `PG(1, c)` expectation and Jaakkola-Jordan variational lower bound -/

/-- Exact expectation `E[ω]` of `ω ~ PG(1, c)`: `tanh(c / 2) / (2 c)` for `c ≠ 0`
and its smooth limit `1 / 4` at `c = 0`. -/
def pgMean (c : Carrier) : Carrier := by
  classical
  exact if c = zero then div one four else div (tanh (div c two)) (mul two c)

/-- Jaakkola-Jordan quadratic curvature `λ(ξ) = pgMean ξ / 2 = tanh(ξ / 2) / (4 ξ)`,
with smooth limit `1 / 8` at `ξ = 0`. -/
def jjLambda (ξ : Carrier) : Carrier := div (pgMean ξ) two

theorem pgMean_zero : pgMean zero = div one four := by
  classical
  unfold pgMean
  simp

theorem pgMean_of_nonzero {c : Carrier} (hc : c ≠ zero) :
    pgMean c = div (tanh (div c two)) (mul two c) := by
  classical
  unfold pgMean
  simp [hc]

theorem pgMean_eq_two_mul_jjLambda (c : Carrier) : pgMean c = mul two (jjLambda c) := by
  unfold jjLambda
  rw [mul_comm, div_mul_cancel _ two_nonzero]

theorem jjLambda_zero : jjLambda zero = div one eight := by
  unfold jjLambda
  rw [pgMean_zero, eight_eq, div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse,
    inverse_mul two_nonzero four_nonzero]
  real_grind

theorem pgMean_neg (c : Carrier) : pgMean (neg c) = pgMean c := by
  classical
  by_cases hc : c = zero
  · subst hc
    rw [neg_zero]
  · have hnc : neg c ≠ zero := by
      intro h
      exact hc (by have := congrArg neg h; rwa [neg_neg, neg_zero] at this)
    rw [pgMean_of_nonzero hc, pgMean_of_nonzero hnc, neg_div, tanh_neg, mul_neg,
      div_eq_mul_inverse, div_eq_mul_inverse, inverse_neg, neg_mul, mul_neg, neg_neg]
    rfl

theorem jjLambda_neg (ξ : Carrier) : jjLambda (neg ξ) = jjLambda ξ := by
  unfold jjLambda
  rw [pgMean_neg]

theorem pgMean_abs (c : Carrier) : pgMean (abs c) = pgMean c := by
  rcases le_total zero c with h | h
  · rw [abs_of_nonnegative h]
  · rw [abs_of_nonpositive h, pgMean_neg]

theorem jjLambda_abs (ξ : Carrier) : jjLambda (abs ξ) = jjLambda ξ := by
  unfold jjLambda
  rw [pgMean_abs]

theorem pgMean_positive (c : Carrier) : lt zero (pgMean c) := by
  rw [← pgMean_abs]
  by_cases hc : c = zero
  · subst hc
    rw [abs_zero, pgMean_zero]
    exact div_positive one_positive four_positive
  · have hpos : lt zero (abs c) := abs_positive_of_nonzero hc
    rw [pgMean_of_nonzero (nonzero_of_positive hpos)]
    exact div_positive (tanh_positive (div_positive hpos two_positive))
      (mul_positive two_positive hpos)

theorem jjLambda_positive (ξ : Carrier) : lt zero (jjLambda ξ) :=
  div_positive (pgMean_positive ξ) two_positive

theorem pgMean_eq_quarter_tanh_div {c : Carrier} (hc : c ≠ zero) :
    pgMean c = mul (div one four) (div (tanh (div c two)) (div c two)) := by
  rw [pgMean_of_nonzero hc]
  apply mul_right_cancel_of_nonzero (nonzero_of_positive (mul_positive two_positive four_positive))
  have h1 : mul (div (tanh (div c two)) (mul two c)) (mul two four) =
      mul four (div (tanh (div c two)) c) := by
    rw [div_eq_mul_inverse, inverse_mul two_nonzero hc, div_eq_mul_inverse]
    have c2 := inverse_mul_cancel two_nonzero
    real_grind
  have h2 : mul (mul (div one four) (div (tanh (div c two)) (div c two))) (mul two four) =
      mul four (div (tanh (div c two)) c) := by
    have c4 := div_mul_cancel one four_nonzero
    have hinv : inverse (div c two) = mul two (inverse c) := by
      rw [div_eq_mul_inverse, inverse_mul hc (inverse_nonzero two_nonzero), inverse_inverse,
        mul_comm]
    rw [div_eq_mul_inverse _ (div c two), hinv, div_eq_mul_inverse (tanh _) c,
      div_eq_mul_inverse one four]
    have c4' := inverse_mul_cancel four_nonzero
    have h4 := four_eq
    real_grind
  rw [h1, h2]

/-- `pgMean c ≤ 1 / 4` for all `c`. -/
@[trust_claim] theorem pgMean_le_quarter (c : Carrier) : le (pgMean c) (div one four) := by
  rw [← pgMean_abs]
  by_cases hc : c = zero
  · subst hc
    rw [abs_zero, pgMean_zero]
    exact le_refl _
  · have hpos : lt zero (abs c) := abs_positive_of_nonzero hc
    have hhalfPos : lt zero (div (abs c) two) := div_positive hpos two_positive
    rw [pgMean_eq_quarter_tanh_div (nonzero_of_positive hpos)]
    have hle := tanh_le_self (le_of_lt hhalfPos)
    have hdiv : le (div (tanh (div (abs c) two)) (div (abs c) two)) one := by
      have d := div_le_div_right hhalfPos hle
      rwa [div_self (nonzero_of_positive hhalfPos)] at d
    have scaled := mul_le_mul_nonnegative_left hdiv (le_of_lt (div_positive one_positive four_positive))
    rwa [mul_one] at scaled

/-- `pgMean` is antitone on `[0, ∞)`. -/
@[trust_claim] theorem pgMean_antitone {a b : Carrier} (ha : le zero a) (hab : le a b) :
    le (pgMean b) (pgMean a) := by
  by_cases haz : a = zero
  · subst haz
    rw [pgMean_zero]
    exact pgMean_le_quarter b
  · have haPos : lt zero a := ⟨ha, fun h => haz (le_antisymm h ha)⟩
    have hbPos : lt zero b := lt_of_lt_of_le haPos hab
    rw [pgMean_eq_quarter_tanh_div (nonzero_of_positive haPos),
      pgMean_eq_quarter_tanh_div (nonzero_of_positive hbPos)]
    apply mul_le_mul_nonnegative_left _ (le_of_lt (div_positive one_positive four_positive))
    exact tanh_div_antitone (div_positive haPos two_positive)
      (div_le_div_right two_positive hab)

private theorem le_of_hasDerivative_nonnegative_closed
    {f df : Carrier → Carrier} {a b : Carrier} (hab : le a b)
    (diff : ∀ t, HasDerivative f t (df t))
    (nonneg : ∀ t, lt a t → lt t b → le zero (df t)) :
    le (f a) (f b) := by
  by_cases heq : a = b
  · subst heq
    exact le_refl _
  · have hlt : lt a b := ⟨hab, fun hba => heq (le_antisymm hab hba)⟩
    apply le_of_le_add_positive
    intro err herr
    have halfErrPos : lt zero (div err two) := div_positive herr two_positive
    rcases hasDerivative_continuous (diff a) (div err two) halfErrPos with
      ⟨ra, hraPos, hnearA⟩
    rcases hasDerivative_continuous (diff b) (div err two) halfErrPos with
      ⟨rb, hrbPos, hnearB⟩
    have gapPos : lt zero (sub b a) := sub_positive_iff.mpr hlt
    have thirdGapPos : lt zero (div (sub b a) four) := div_positive gapPos four_positive
    rcases small_positive hraPos hrbPos with ⟨r1, hr1Pos, hr1a, hr1b⟩
    rcases small_positive hr1Pos thirdGapPos with ⟨r2, hr2Pos, hr21, hr2gap⟩
    let δ := div r2 two
    have hδPos : lt zero δ := div_positive hr2Pos two_positive
    have hδLtR2 : lt δ r2 := by
      have h12 : lt one two := by rw [two_eq]; have := one_positive; real_grind
      have h := mul_lt_mul_positive_right h12 hδPos
      rw [one_mul] at h
      have h2δ : mul two δ = r2 := by
        dsimp only [δ]
        rw [mul_comm, div_mul_cancel _ two_nonzero]
      rwa [h2δ] at h
    have hδRa : lt (abs δ) ra := by
      rw [abs_of_nonnegative (le_of_lt hδPos)]
      exact lt_of_lt_of_le (lt_of_lt_of_le hδLtR2 hr21) hr1a
    have hnegδRb : lt (abs (neg δ)) rb := by
      rw [abs_neg, abs_of_nonnegative (le_of_lt hδPos)]
      exact lt_of_lt_of_le (lt_of_lt_of_le hδLtR2 hr21) hr1b
    have hδNz : δ ≠ zero := nonzero_of_positive hδPos
    have hnegδNz : neg δ ≠ zero := by
      intro h
      exact hδNz (by have := congrArg neg h; rwa [neg_neg, neg_zero] at this)
    have hcloseA := (abs_lt.mp (hnearA δ hδNz hδRa)).1
    have hcloseB := (abs_lt.mp (hnearB (neg δ) hnegδNz hnegδRb)).2
    have hδLeGap : le δ (div (sub b a) four) := le_trans (le_of_lt hδLtR2) hr2gap
    have h4mul : mul four (div (sub b a) four) = sub b a := by
      rw [mul_comm, div_mul_cancel _ four_nonzero]
    have h2δLe : le (mul two δ) (sub b a) := by
      have h4δ : le (mul four δ) (sub b a) := by
        rw [← h4mul]
        exact mul_le_mul_nonnegative_left hδLeGap (le_of_lt four_positive)
      have h2le4 : le two four := by rw [four_eq, two_eq]; have := one_positive; real_grind
      have h24 := mul_le_mul_nonnegative_right h2le4 (le_of_lt hδPos)
      exact le_trans h24 h4δ
    have haLt : lt a (add a δ) := by real_grind
    have hbLt : lt (add b (neg δ)) b := by real_grind
    have hmidLe : le (add a δ) (add b (neg δ)) := by
      rw [two_eq] at h2δLe
      real_grind
    have hstep := le_of_hasDerivative_nonnegative
      (fun t _ _ => diff t) nonneg haLt hbLt hmidLe
    have hhalfSum : add (div err two) (div err two) = err := by
      have c := div_mul_cancel err two_nonzero
      rw [two_eq] at c
      real_grind
    have hA := le_of_lt hcloseA
    have hB := le_of_lt hcloseB
    real_grind

private theorem le_of_hasDerivative_nonpositive_closed
    {f df : Carrier → Carrier} {a b : Carrier} (hab : le a b)
    (diff : ∀ t, HasDerivative f t (df t))
    (nonpos : ∀ t, lt a t → lt t b → le (df t) zero) :
    le (f b) (f a) := by
  have h := le_of_hasDerivative_nonnegative_closed (f := fun t => neg (f t))
    (df := fun t => neg (df t)) hab
    (fun t => hasDerivative_neg (diff t))
    (fun t ha hb => by have := nonpos t ha hb; real_grind)
  real_grind

/-- Core symmetric quadratic upper bound on `log(exp(x) + exp(-x))`:
for all `x, y ≥ 0`,
`log(e^x + e^{-x}) ≤ log(e^y + e^{-y}) + 4 * jjLambda(2 y) * (x² - y²)`. -/
private theorem logTwoCosh_le_quadratic_nonneg {x y : Carrier} (hx : le zero x) (hy : le zero y) :
    le (logIntegral (twoCosh x))
      (add (logIntegral (twoCosh y))
        (mul (mul four (jjLambda (mul two y))) (sub (mul x x) (mul y y)))) := by
  let coeff := mul four (jjLambda (mul two y))
  have coeffEq : mul two coeff = mul four (pgMean (mul two y)) := by
    dsimp only [coeff]
    rw [pgMean_eq_two_mul_jjLambda]
    real_grind
  let Φ : Carrier → Carrier := fun s =>
    sub (logIntegral (twoCosh s))
      (add (logIntegral (twoCosh y)) (mul coeff (sub (mul s s) (mul y y))))
  have derivForm : ∀ t : Carrier,
      HasDerivative Φ t (sub (tanh t) (mul (mul two coeff) t)) := by
    intro t
    have hlog := hasDerivative_logTwoCosh t
    have hsq : HasDerivative (fun s => mul s s) t (mul two t) := by
      have hm := hasDerivative_mul (hasDerivative_identity t) (hasDerivative_identity t)
      have eq : add (mul one t) (mul t one) = mul two t := by
        rw [two_eq]
        real_grind
      rwa [eq] at hm
    have hsub := hasDerivative_sub hsq (hasDerivative_const (mul y y) t)
    rw [sub_zero] at hsub
    have hsmul := hasDerivative_smul coeff hsub
    have hadd := hasDerivative_add (hasDerivative_const (logIntegral (twoCosh y)) t) hsmul
    rw [zero_add] at hadd
    have hd := hasDerivative_sub hlog hadd
    have eq : mul coeff (mul two t) = mul (mul two coeff) t := by real_grind
    rwa [eq] at hd
  have coeffSign : ∀ t : Carrier, lt zero t →
      (le t y → le zero (sub (tanh t) (mul (mul two coeff) t))) ∧
      (le y t → le (sub (tanh t) (mul (mul two coeff) t)) zero) := by
    intro t ht
    have tanh_eq : tanh t = mul (mul four (pgMean (mul two t))) t := by
      have ht2nz : mul two t ≠ zero := nonzero_of_positive (mul_positive two_positive ht)
      rw [pgMean_of_nonzero ht2nz]
      have halfCancel : div (mul two t) two = t := by
        rw [mul_comm, div_eq_mul_inverse, mul_assoc, mul_inverse_cancel two_nonzero, mul_one]
      rw [halfCancel]
      have h4 : mul two (mul two t) = mul four t := by rw [four_eq]; real_grind
      rw [h4, div_eq_mul_inverse, inverse_mul four_nonzero (nonzero_of_positive ht)]
      have c4 := mul_inverse_cancel four_nonzero
      have ct := inverse_mul_cancel (nonzero_of_positive ht)
      real_grind
    rw [coeffEq, tanh_eq]
    constructor
    · intro hty
      have hanti := pgMean_antitone (mul_nonnegative (le_of_lt two_positive) (le_of_lt ht))
        (mul_le_mul_nonnegative_left hty (le_of_lt two_positive))
      have h4t : le zero (mul four t) := mul_nonnegative (le_of_lt four_positive) (le_of_lt ht)
      have scaled := mul_le_mul_nonnegative_right hanti h4t
      real_grind
    · intro hyt
      have hanti := pgMean_antitone (mul_nonnegative (le_of_lt two_positive) hy)
        (mul_le_mul_nonnegative_left hyt (le_of_lt two_positive))
      have h4t : le zero (mul four t) := mul_nonnegative (le_of_lt four_positive) (le_of_lt ht)
      have scaled := mul_le_mul_nonnegative_right hanti h4t
      real_grind
  have hΦy : Φ y = zero := by
    dsimp only [Φ]
    rw [sub_self, mul_zero, add_zero, sub_self]
  have hΦle : le (Φ x) (Φ y) := by
    rcases le_total x y with hxy | hyx
    · exact le_of_hasDerivative_nonnegative_closed hxy derivForm
        (fun t hxt hty => (coeffSign t (lt_of_le_of_lt hx hxt)).1 (le_of_lt hty))
    · exact le_of_hasDerivative_nonpositive_closed hyx derivForm
        (fun t hyt _ => (coeffSign t (lt_of_le_of_lt hy hyt)).2 (le_of_lt hyt))
  rw [hΦy] at hΦle
  have hshifted := (add_le_add_right_iff
    (shift := add (logIntegral (twoCosh y)) (mul coeff (sub (mul x x) (mul y y))))).mpr hΦle
  dsimp only [Φ] at hshifted
  rw [sub_eq_add_neg, add_assoc, add_comm (neg _) _, add_neg, add_zero, zero_add] at hshifted
  exact hshifted

/-- Global quadratic upper bound on `log(exp(ψ/2) + exp(-ψ/2))`:
`log(2 cosh(ψ / 2)) ≤ log(2 cosh(ξ / 2)) + λ(ξ) (ψ² - ξ²)` for all `ψ, ξ ∈ ℝ`. -/
@[trust_claim] theorem logTwoCosh_le_quadratic (ψ ξ : Carrier) :
    le (logIntegral (twoCosh (div ψ two)))
      (add (logIntegral (twoCosh (div ξ two)))
        (mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ)))) := by
  have hx : le zero (div (abs ψ) two) := div_nonnegative (abs_nonnegative ψ) (le_of_lt two_positive)
  have hy : le zero (div (abs ξ) two) := div_nonnegative (abs_nonnegative ξ) (le_of_lt two_positive)
  have bound := logTwoCosh_le_quadratic_nonneg hx hy
  have h1 : twoCosh (div (abs ψ) two) = twoCosh (div ψ two) := by
    rcases le_total zero ψ with h | h
    · rw [abs_of_nonnegative h]
    · rw [abs_of_nonpositive h, neg_div, twoCosh_neg]
  have h2 : twoCosh (div (abs ξ) two) = twoCosh (div ξ two) := by
    rcases le_total zero ξ with h | h
    · rw [abs_of_nonnegative h]
    · rw [abs_of_nonpositive h, neg_div, twoCosh_neg]
  have h3 : mul two (div (abs ξ) two) = abs ξ := by
    rw [mul_comm, div_mul_cancel _ two_nonzero]
  have h4 : mul four (sub (mul (div (abs ψ) two) (div (abs ψ) two))
      (mul (div (abs ξ) two) (div (abs ξ) two))) = sub (mul ψ ψ) (mul ξ ξ) := by
    have sqAbs : ∀ t : Carrier, mul (abs t) (abs t) = mul t t := fun t => by
      rcases le_total zero t with h | h
      · rw [abs_of_nonnegative h]
      · rw [abs_of_nonpositive h]; real_grind
    have sqHalf : ∀ t : Carrier, mul four (mul (div (abs t) two) (div (abs t) two)) = mul t t := by
      intro t
      rw [four_eq]
      have c := div_mul_cancel (abs t) two_nonzero
      have sa := sqAbs t
      real_grind
    rw [mul_sub, sqHalf ψ, sqHalf ξ]
  rw [h1, h2, h3, jjLambda_abs] at bound
  have h5 : mul (mul four (jjLambda ξ))
      (sub (mul (div (abs ψ) two) (div (abs ψ) two))
        (mul (div (abs ξ) two) (div (abs ξ) two))) =
      mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ)) := by
    rw [← h4]
    real_grind
  rwa [h5] at bound

/-- Jaakkola-Jordan / PG-CAVI quadratic variational lower bound on
`log BernoulliLogit(y | ψ)` around expansion point `ξ`. -/
def jjLowerBound (y ψ ξ : Carrier) : Carrier :=
  add (logIntegral (logistic ξ))
    (sub (sub (mul (kappa y) ψ) (div ξ two))
      (mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ))))

theorem jjLowerBound_centered (y ψ ξ : Carrier) :
    jjLowerBound y ψ ξ =
      sub (mul (kappa y) ψ)
        (add (logIntegral (twoCosh (div ξ two)))
          (mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ)))) := by
  unfold jjLowerBound
  have h := logLogistic_sub_half ξ
  real_grind

/-- Exact Jaakkola-Jordan / PG-CAVI variational lower bound for all `y, ψ, ξ ∈ ℝ`. -/
@[trust_claim] theorem jaakkolaJordan_lowerBound (y ψ ξ : Carrier) :
    le (jjLowerBound y ψ ξ) (logIntegral (bernoulliLogitProb y ψ)) := by
  rw [jjLowerBound_centered, logBernoulliLogit_eq]
  have h := logTwoCosh_le_quadratic ψ ξ
  real_grind

/-- Classical Jaakkola-Jordan inequality for `log σ(ψ)` (`y = 1`):
`log σ(ψ) ≥ log σ(ξ) + (ψ - ξ) / 2 - λ(ξ)(ψ² - ξ²)`. -/
@[trust_claim] theorem jaakkolaJordan_logistic (ψ ξ : Carrier) :
    le (add (logIntegral (logistic ξ))
        (sub (div (sub ψ ξ) two) (mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ)))))
      (logIntegral (logistic ψ)) := by
  have h := jaakkolaJordan_lowerBound one ψ ξ
  rw [bernoulliLogitProb_one] at h
  have hEq : jjLowerBound one ψ ξ =
      add (logIntegral (logistic ξ))
        (sub (div (sub ψ ξ) two) (mul (jjLambda ξ) (sub (mul ψ ψ) (mul ξ ξ)))) := by
    unfold jjLowerBound kappa
    have h2 : add (div one two) (div one two) = one := by
      have c := div_mul_cancel one two_nonzero
      rw [two_eq] at c
      real_grind
    have hmul : mul (div one two) ψ = div ψ two := by
      rw [div_eq_mul_inverse, one_mul, div_eq_mul_inverse, mul_comm]
    have hsub : sub (div ψ two) (div ξ two) = div (sub ψ ξ) two := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
      real_grind
    real_grind
  rwa [hEq] at h

/-- Tightness of the Jaakkola-Jordan bound at `ψ = ξ`. -/
@[trust_claim] theorem jaakkolaJordan_tight (y ξ : Carrier) :
    jjLowerBound y ξ ξ = logIntegral (bernoulliLogitProb y ξ) := by
  rw [jjLowerBound_centered, logBernoulliLogit_eq, sub_self, mul_zero, add_zero]

/-- Tightness of the Jaakkola-Jordan bound at `ψ = -ξ`. -/
@[trust_claim] theorem jaakkolaJordan_tight_neg (y ξ : Carrier) :
    jjLowerBound y (neg ξ) ξ = logIntegral (bernoulliLogitProb y (neg ξ)) := by
  rw [jjLowerBound_centered, logBernoulliLogit_eq, neg_div, twoCosh_neg]
  have hsq : mul (neg ξ) (neg ξ) = mul ξ ξ := by real_grind
  rw [hsq, sub_self, mul_zero, add_zero]

/-- Expected Jaakkola-Jordan site lower bound under a Gaussian posterior `ψ ~ N(μ, v)`. -/
def pgCaviSiteElbo (y μ v ξ : Carrier) : Carrier :=
  add (logIntegral (logistic ξ))
    (sub (sub (mul (kappa y) μ) (div ξ two))
      (mul (jjLambda ξ) (sub (add (mul μ μ) v) (mul ξ ξ))))

theorem pgCaviSiteElbo_centered (y μ v ξ : Carrier) :
    pgCaviSiteElbo y μ v ξ =
      sub (mul (kappa y) μ)
        (add (logIntegral (twoCosh (div ξ two)))
          (mul (jjLambda ξ) (sub (add (mul μ μ) v) (mul ξ ξ)))) := by
  unfold pgCaviSiteElbo
  have h := logLogistic_sub_half ξ
  real_grind

/-- Exact monotonicity of the PG-CAVI local variational parameter update:
for any `μ` and `v ≥ 0`, setting `ξ' = √(μ² + v)` maximizes `pgCaviSiteElbo y μ v ξ`
globally over `ξ ∈ ℝ`. -/
@[trust_claim] theorem pgCaviSiteElbo_xi_monotone {y μ v : Carrier} (hv : le zero v)
    (ξ : Carrier) :
    let secondMoment := add (mul μ μ) v
    let ξNew := (sqrt (NNReal.ofReal secondMoment)).val
    le (pgCaviSiteElbo y μ v ξ) (pgCaviSiteElbo y μ v ξNew) := by
  intro secondMoment ξNew
  have hsmNonneg : le zero secondMoment := by
    have hsq : le zero (mul μ μ) := by
      rcases le_total zero μ with h | h
      · exact mul_nonnegative h h
      · have nh := neg_nonnegative_iff.mpr h
        have := mul_nonnegative nh nh
        real_grind
    dsimp only [secondMoment]
    real_grind
  have hξNewSq : mul ξNew ξNew = secondMoment := by
    have hsq := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal secondMoment))
    rw [NNReal.toReal_mul, NNReal.toReal_ofReal hsmNonneg] at hsq
    exact hsq
  rw [pgCaviSiteElbo_centered, pgCaviSiteElbo_centered, hξNewSq, sub_self, mul_zero, add_zero]
  have h := logTwoCosh_le_quadratic ξNew ξ
  rw [hξNewSq] at h
  dsimp only [secondMoment] at h ⊢
  real_grind

/-! ### Concavity of `log` (`log x ≤ x - 1`) and scalar Gaussian KL divergence -/

/-- Elementary logarithm tangent bound: `log x ≤ x - 1` for all `x > 0`. -/
@[trust_claim] theorem log_le_sub_one {x : Carrier} (hx : lt zero x) :
    le (logIntegral x) (sub x one) := by
  rcases le_total one x with h1x | hx1
  · have h := (log_increment_bounds one_positive h1x).2
    rw [log_one, sub_zero, div_one] at h
    exact h
  · have h := (log_increment_bounds hx hx1).1
    rw [log_one, div_one] at h
    real_grind

/-- Exact Kullback-Leibler divergence `KL(N(μ, v) ‖ N(m₀, v₀))` for positive variances `v, v₀`. -/
def gaussianKL (μ v m₀ v₀ : Carrier) : Carrier :=
  div
    (add (sub (div (add v (mul (sub μ m₀) (sub μ m₀))) v₀) one)
      (logIntegral (div v₀ v)))
    two

/-- `KL(N(μ, v) ‖ N(m₀, v₀)) ≥ 0` for positive variances `v, v₀`. -/
@[trust_claim] theorem gaussianKL_nonneg {μ v m₀ v₀ : Carrier}
    (hv : lt zero v) (hv₀ : lt zero v₀) :
    le zero (gaussianKL μ v m₀ v₀) := by
  unfold gaussianKL
  have ratioPos : lt zero (div v v₀) := div_positive hv hv₀
  have hlog := log_le_sub_one ratioPos
  have hinv : div v₀ v = inverse (div v v₀) := by
    rw [div_eq_mul_inverse, div_eq_mul_inverse,
      inverse_mul (nonzero_of_positive hv) (inverse_nonzero (nonzero_of_positive hv₀)),
      inverse_inverse, mul_comm]
  rw [hinv, log_inverse _ ratioPos]
  have hsq : le zero (mul (sub μ m₀) (sub μ m₀)) := by
    rcases le_total zero (sub μ m₀) with h | h
    · exact mul_nonnegative h h
    · have nh := neg_nonnegative_iff.mpr h
      have := mul_nonnegative nh nh
      real_grind
  have hdivSq : le zero (div (mul (sub μ m₀) (sub μ m₀)) v₀) :=
    div_nonnegative hsq (le_of_lt hv₀)
  have hsplit : div (add v (mul (sub μ m₀) (sub μ m₀))) v₀ =
      add (div v v₀) (div (mul (sub μ m₀) (sub μ m₀)) v₀) := by
    rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
    real_grind
  rw [hsplit]
  apply div_nonnegative _ (le_of_lt two_positive)
  real_grind

/-! ### Polson-Scott-Windle Gaussian bridge and exact conditional posteriors -/

/-- Conditional Polya-Gamma Gaussian potential `exp(κ ψ - (ω / 2) ψ²)`. -/
def pgPotential (κ ω ψ : Carrier) : NNReal :=
  NNReal.ofReal (exp (sub (mul κ ψ) (mul (div ω two) (mul ψ ψ))))

/-- Exact positive bridge scale connecting `pgPotential κ ω ψ` to the normalized
Gaussian density `N(κ / ω | ψ, 1 / ω)`. -/
def pgBridgeScale (κ ω : Carrier) : NNReal :=
  NNReal.mul (Gaussian.normalizer (inverse ω))
    (NNReal.ofReal (exp (div (mul κ κ) (mul two ω))))

theorem pgBridgeScale_positive {κ ω : Carrier} (hω : lt zero ω) :
    NNReal.lt NNReal.zero (pgBridgeScale κ ω) := by
  unfold pgBridgeScale
  apply NNReal.mul_positive
  · exact Gaussian.normalizer_positive _ (inverse_of_positive_positive hω)
  · change lt zero (NNReal.ofReal _).toReal
    rw [NNReal.toReal_ofReal (exp_positive _).1]
    exact exp_positive _

/-- Exact Polson-Scott-Windle Gaussian-precision likelihood bridge:
for every `ω > 0`, `exp(κ ψ - (ω / 2) ψ²)` equals `pgBridgeScale κ ω` times
the Gaussian likelihood density `N(κ / ω | ψ, 1 / ω)`. -/
@[trust_claim] theorem pgPotential_eq_scaled_gaussian {κ ω : Carrier} (hω : lt zero ω)
    (ψ : Carrier) :
    pgPotential κ ω ψ =
      NNReal.mul (pgBridgeScale κ ω) (Gaussian.density ψ (inverse ω) (div κ ω)) := by
  have hωnz := nonzero_of_positive hω
  have hinvPos := inverse_of_positive_positive hω
  have hnormPos := Gaussian.normalizer_positive (inverse ω) hinvPos
  have hnormNz := (NNReal.zero_lt_iff_ne_zero _).mp hnormPos
  apply NNReal.ext
  unfold pgPotential pgBridgeScale
  rw [NNReal.toReal_mul, NNReal.toReal_mul,
    NNReal.toReal_ofReal (exp_positive _).1,
    NNReal.toReal_ofReal (exp_positive _).1,
    Gaussian.density_toReal]
  have hnormCancel :
      mul (Gaussian.normalizer (inverse ω)).toReal
        (div (exp (neg (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ))
          (mul (selection.ofRat 2) (inverse ω)))))
          (Gaussian.normalizer (inverse ω)).toReal) =
      exp (neg (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ))
        (mul (selection.ofRat 2) (inverse ω)))) := by
    rw [div_eq_mul_inverse, mul_comm _ (inverse _), ← mul_assoc,
      mul_inverse_cancel (by intro h; exact hnormNz (NNReal.ext h)), one_mul]
  have hreassoc :
      mul (mul (Gaussian.normalizer (inverse ω)).toReal (exp (div (mul κ κ) (mul two ω))))
        (div (exp (neg (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ))
          (mul (selection.ofRat 2) (inverse ω)))))
          (Gaussian.normalizer (inverse ω)).toReal) =
      mul (exp (div (mul κ κ) (mul two ω)))
        (mul (Gaussian.normalizer (inverse ω)).toReal
          (div (exp (neg (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ))
            (mul (selection.ofRat 2) (inverse ω)))))
            (Gaussian.normalizer (inverse ω)).toReal)) := by real_grind
  rw [hreassoc, hnormCancel, ← exp_add]
  congr 1
  change sub (mul κ ψ) (mul (div ω two) (mul ψ ψ)) =
    add (div (mul κ κ) (mul two ω))
      (neg (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ)) (mul two (inverse ω))))
  have h2ωnz : mul two ω ≠ zero := nonzero_of_positive (mul_positive two_positive hω)
  apply mul_right_cancel_of_nonzero h2ωnz
  have hL : mul (sub (mul κ ψ) (mul (div ω two) (mul ψ ψ))) (mul two ω) =
      sub (mul two (mul ω (mul κ ψ))) (mul (mul ω ω) (mul ψ ψ)) := by
    have c2 := div_mul_cancel ω two_nonzero
    real_grind
  have hR1 : mul (div (mul κ κ) (mul two ω)) (mul two ω) = mul κ κ :=
    div_mul_cancel _ h2ωnz
  have hR2 :
      mul (div (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ)) (mul two (inverse ω))) (mul two ω) =
        mul (sub κ (mul ω ψ)) (sub κ (mul ω ψ)) := by
    have hinv2 : inverse (mul two (inverse ω)) = mul (inverse two) ω := by
      rw [inverse_mul two_nonzero (inverse_nonzero hωnz), inverse_inverse]
    rw [div_eq_mul_inverse, hinv2]
    have c2 := inverse_mul_cancel two_nonzero
    have cω := div_mul_cancel κ hωnz
    have hsub : mul ω (sub (div κ ω) ψ) = sub κ (mul ω ψ) := by real_grind
    calc
      mul (mul (mul (sub (div κ ω) ψ) (sub (div κ ω) ψ)) (mul (inverse two) ω)) (mul two ω)
          = mul (mul (mul ω (sub (div κ ω) ψ)) (mul ω (sub (div κ ω) ψ)))
              (mul (inverse two) two) := by real_grind
      _ = mul (sub κ (mul ω ψ)) (sub κ (mul ω ψ)) := by rw [hsub, c2, mul_one]
  rw [add_mul, neg_mul, hL, hR1, hR2]
  real_grind

/-- Closed-form conditional Gaussian posterior variance `v_post = (v₀⁻¹ + ω)⁻¹ = v₀ / (1 + v₀ ω)`. -/
def pgPosteriorVariance (priorVariance ω : Carrier) : Carrier :=
  div priorVariance (add one (mul priorVariance ω))

/-- Closed-form conditional Gaussian posterior mean `μ_post = (m₀ + v₀ κ) / (1 + v₀ ω)`. -/
def pgPosteriorMean (priorMean priorVariance κ ω : Carrier) : Carrier :=
  div (add priorMean (mul priorVariance κ)) (add one (mul priorVariance ω))

theorem pgPosteriorVariance_positive {priorVariance ω : Carrier}
    (hv : lt zero priorVariance) (hω : lt zero ω) :
    lt zero (pgPosteriorVariance priorVariance ω) := by
  unfold pgPosteriorVariance
  exact div_positive hv (add_positive one_positive (mul_positive hv hω))

/-- `Normal.Conjugate.Parameters` tuple induced by a scalar Polya-Gamma pseudo-observation
`(κ / ω, 1 / ω)`. -/
def pgConjugateParameters (priorMean priorVariance κ ω : Carrier)
    (hv : lt zero priorVariance) (hω : lt zero ω) :
    Normal.Conjugate.Parameters :=
  ⟨((div κ ω, priorMean), (priorVariance, inverse ω)),
    ⟨hv, inverse_of_positive_positive hω⟩⟩

/-- Agreement of `pgPosteriorVariance` with `Normal.Conjugate.posteriorVarianceValue`. -/
@[trust_claim] theorem pgPosteriorVariance_eq_conjugate {priorMean priorVariance κ ω : Carrier}
    (hv : lt zero priorVariance) (hω : lt zero ω) :
    pgPosteriorVariance priorVariance ω =
      Normal.Conjugate.posteriorVarianceValue
        (pgConjugateParameters priorMean priorVariance κ ω hv hω) := by
  rw [Normal.Conjugate.posteriorVarianceValue_eq]
  unfold pgPosteriorVariance pgConjugateParameters
  dsimp only [Normal.Conjugate.priorVariance, Normal.Conjugate.likelihoodVariance]
  have hωnz := nonzero_of_positive hω
  have hden1 : add one (mul priorVariance ω) ≠ zero :=
    nonzero_of_positive (add_positive one_positive (mul_positive hv hω))
  have hden2 : add priorVariance (inverse ω) ≠ zero :=
    nonzero_of_positive (add_positive hv (inverse_of_positive_positive hω))
  apply mul_right_cancel_of_nonzero hden1
  apply mul_right_cancel_of_nonzero hden2
  have hL :
      mul (mul (div priorVariance (add one (mul priorVariance ω))) (add one (mul priorVariance ω)))
        (add priorVariance (inverse ω)) =
      mul priorVariance (add priorVariance (inverse ω)) := by
    rw [div_mul_cancel _ hden1]
  have hR :
      mul (mul (div (mul priorVariance (inverse ω)) (add priorVariance (inverse ω)))
        (add one (mul priorVariance ω))) (add priorVariance (inverse ω)) =
      mul (mul priorVariance (inverse ω)) (add one (mul priorVariance ω)) := by
    rw [mul_assoc, mul_comm (add one (mul priorVariance ω)) (add priorVariance (inverse ω)),
      ← mul_assoc, div_mul_cancel _ hden2]
  rw [hL, hR]
  have cω := mul_inverse_cancel hωnz
  real_grind

/-- Agreement of `pgPosteriorMean` with `Normal.Conjugate.posteriorMeanValue`. -/
@[trust_claim] theorem pgPosteriorMean_eq_conjugate {priorMean priorVariance κ ω : Carrier}
    (hv : lt zero priorVariance) (hω : lt zero ω) :
    pgPosteriorMean priorMean priorVariance κ ω =
      Normal.Conjugate.posteriorMeanValue
        (pgConjugateParameters priorMean priorVariance κ ω hv hω) := by
  rw [Normal.Conjugate.posteriorMeanValue_eq]
  unfold pgPosteriorMean pgConjugateParameters
  dsimp only [Normal.Conjugate.observation, Normal.Conjugate.priorMean,
    Normal.Conjugate.priorVariance, Normal.Conjugate.likelihoodVariance]
  have hωnz := nonzero_of_positive hω
  have hden1 : add one (mul priorVariance ω) ≠ zero :=
    nonzero_of_positive (add_positive one_positive (mul_positive hv hω))
  have hden2 : add priorVariance (inverse ω) ≠ zero :=
    nonzero_of_positive (add_positive hv (inverse_of_positive_positive hω))
  apply mul_right_cancel_of_nonzero hden1
  apply mul_right_cancel_of_nonzero hden2
  have hL :
      mul (mul (div (add priorMean (mul priorVariance κ)) (add one (mul priorVariance ω)))
        (add one (mul priorVariance ω))) (add priorVariance (inverse ω)) =
      mul (add priorMean (mul priorVariance κ)) (add priorVariance (inverse ω)) := by
    rw [div_mul_cancel _ hden1]
  have hR :
      mul (mul (div (add (mul priorVariance (div κ ω)) (mul (inverse ω) priorMean))
        (add priorVariance (inverse ω))) (add one (mul priorVariance ω)))
        (add priorVariance (inverse ω)) =
      mul (add (mul priorVariance (div κ ω)) (mul (inverse ω) priorMean))
        (add one (mul priorVariance ω)) := by
    rw [mul_assoc, mul_comm (add one (mul priorVariance ω)) (add priorVariance (inverse ω)),
      ← mul_assoc, div_mul_cancel _ hden2]
  rw [hL, hR]
  have cω := mul_inverse_cancel hωnz
  have hdiv : div κ ω = mul κ (inverse ω) := div_eq_mul_inverse _ _
  rw [hdiv]
  real_grind

/-- Precision-form identity `pgPosteriorVariance v₀ ω = (v₀⁻¹ + ω)⁻¹`. -/
@[trust_claim] theorem pgPosteriorVariance_precision_form {v₀ ω : Carrier}
    (hv : lt zero v₀) (hω : lt zero ω) :
    pgPosteriorVariance v₀ ω = inverse (add (inverse v₀) ω) := by
  unfold pgPosteriorVariance
  have hvnz := nonzero_of_positive hv
  have hden1 : add one (mul v₀ ω) ≠ zero :=
    nonzero_of_positive (add_positive one_positive (mul_positive hv hω))
  have hden2 : add (inverse v₀) ω ≠ zero :=
    nonzero_of_positive (add_positive (inverse_of_positive_positive hv) hω)
  apply mul_right_cancel_of_nonzero hden1
  apply mul_right_cancel_of_nonzero hden2
  have hL :
      mul (mul (div v₀ (add one (mul v₀ ω))) (add one (mul v₀ ω))) (add (inverse v₀) ω) =
      mul v₀ (add (inverse v₀) ω) := by
    rw [div_mul_cancel _ hden1]
  have hR :
      mul (mul (inverse (add (inverse v₀) ω)) (add one (mul v₀ ω))) (add (inverse v₀) ω) =
      add one (mul v₀ ω) := by
    rw [mul_assoc, mul_comm (add one (mul v₀ ω)) (add (inverse v₀) ω), ← mul_assoc,
      inverse_mul_cancel hden2, one_mul]
  rw [hL, hR]
  have cv := mul_inverse_cancel hvnz
  real_grind

/-- Precision-form identity `pgPosteriorMean m₀ v₀ κ ω = pgPosteriorVariance v₀ ω * (m₀ / v₀ + κ)`. -/
@[trust_claim] theorem pgPosteriorMean_precision_form {m₀ v₀ κ ω : Carrier}
    (hv : lt zero v₀) (hω : lt zero ω) :
    pgPosteriorMean m₀ v₀ κ ω =
      mul (pgPosteriorVariance v₀ ω) (add (div m₀ v₀) κ) := by
  unfold pgPosteriorMean pgPosteriorVariance
  have hvnz := nonzero_of_positive hv
  have hden : add one (mul v₀ ω) ≠ zero :=
    nonzero_of_positive (add_positive one_positive (mul_positive hv hω))
  apply mul_right_cancel_of_nonzero hden
  rw [div_mul_cancel _ hden]
  have c1 := div_mul_cancel v₀ hden
  have c2 := div_mul_cancel m₀ hvnz
  calc
    add m₀ (mul v₀ κ)
        = add (mul (div m₀ v₀) v₀) (mul v₀ κ) := by rw [c2]
    _ = mul v₀ (add (div m₀ v₀) κ) := by real_grind
    _ = mul (mul (div v₀ (add one (mul v₀ ω))) (add one (mul v₀ ω))) (add (div m₀ v₀) κ) := by
          rw [c1]
    _ = mul (mul (div v₀ (add one (mul v₀ ω))) (add (div m₀ v₀) κ)) (add one (mul v₀ ω)) := by
          real_grind

/-- Exact conditional scalar evidence for scoring `N(m₀, v₀)` by `pgPotential κ ω`. -/
def pgScalarEvidence (m₀ v₀ κ ω : Carrier) (hv : lt zero v₀) (hω : lt zero ω) : NNReal :=
  NNReal.mul (pgBridgeScale κ ω)
    (Normal.Conjugate.evidence (pgConjugateParameters m₀ v₀ κ ω hv hω))

theorem pgScalarEvidence_positive {m₀ v₀ κ ω : Carrier}
    (hv : lt zero v₀) (hω : lt zero ω) :
    NNReal.lt NNReal.zero (pgScalarEvidence m₀ v₀ κ ω hv hω) :=
  NNReal.mul_positive (pgBridgeScale_positive hω)
    (Normal.Conjugate.evidence_positive (pgConjugateParameters m₀ v₀ κ ω hv hω))

theorem pgPotential_measurable_slice (κ ω : Carrier) :
    ENNRealMeasurable borel (fun ψ => ENNReal.finite (pgPotential κ ω ψ)) := by
  exact ENNRealMeasurable.comp (map := ENNReal.ofReal)
    ofReal_measurable
    (MeasurableMap.comp exp_measurable
      (measurable_sub
        (measurable_mul (MeasurableMap.constant borel borel κ) (MeasurableMap.identity borel))
        (measurable_mul (MeasurableMap.constant borel borel (div ω two))
          (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel)))))

/-- Exact scalar conditional Gaussian posterior measure identity given Polya-Gamma
precision `ω > 0`: scoring `Normal(m₀, v₀)` by `exp(κ ψ - (ω / 2) ψ²)` equals
`pgScalarEvidence` times `Normal(pgPosteriorMean, pgPosteriorVariance)`. -/
@[trust_claim] theorem pgScalarPosterior_apply (m₀ v₀ κ ω : Carrier)
    (hv : lt zero v₀) (hω : lt zero ω) :
    let params := pgConjugateParameters m₀ v₀ κ ω hv hω
    let postParams : Normal.Parameters :=
      ⟨(pgPosteriorMean m₀ v₀ κ ω, pgPosteriorVariance v₀ ω),
        pgPosteriorVariance_positive hv hω⟩
    (Normal.Conjugate.priorKernel params).withDensity
        (fun ψ => ENNReal.finite (pgPotential κ ω ψ)) =
      Measure.smul (ENNReal.finite (pgScalarEvidence m₀ v₀ κ ω hv hω))
        (Normal.kernel postParams) := by
  intro params postParams
  have hpostEq : postParams = Normal.Conjugate.posteriorParameters params := by
    apply Subtype.ext
    exact Prod.ext (pgPosteriorMean_eq_conjugate hv hω) (pgPosteriorVariance_eq_conjugate hv hω)
  rw [hpostEq]
  have hpot : (fun ψ => ENNReal.finite (pgPotential κ ω ψ)) =
      fun ψ => ENNReal.mul (ENNReal.finite (pgBridgeScale κ ω))
        (ENNReal.finite (Normal.Conjugate.likelihoodDensity params ψ)) := by
    funext ψ
    rw [pgPotential_eq_scaled_gaussian hω ψ, ENNReal.finite_mul_finite]
    rfl
  rw [hpot,
    ← Measure.smul_withDensity (Normal.Conjugate.priorKernel params)
      (ENNReal.finite (pgBridgeScale κ ω))
      (Normal.Conjugate.likelihoodDensity_measurable_slice params)]
  change Measure.smul (ENNReal.finite (pgBridgeScale κ ω))
      (Normal.Conjugate.unnormalizedPosterior params) = _
  rw [Normal.Conjugate.unnormalizedPosterior_apply params, Measure.smul_smul,
    ENNReal.finite_mul_finite]
  rfl

/-- Exact normalized scalar conditional Gaussian posterior given `ω > 0`. -/
@[trust_claim] theorem pgScalarPosterior_normalize (m₀ v₀ κ ω : Carrier)
    (hv : lt zero v₀) (hω : lt zero ω) :
    let params := pgConjugateParameters m₀ v₀ κ ω hv hω
    let postParams : Normal.Parameters :=
      ⟨(pgPosteriorMean m₀ v₀ κ ω, pgPosteriorVariance v₀ ω),
        pgPosteriorVariance_positive hv hω⟩
    let unnorm := (Normal.Conjugate.priorKernel params).withDensity
      (fun ψ => ENNReal.finite (pgPotential κ ω ψ))
    ∀ (norm : Measure.IsNormalizable unnorm),
      Measure.normalize unnorm norm = Normal.kernel postParams := by
  intro params postParams unnorm norm
  apply Measure.normalize_eq_of_smul_eq
  have hmass : unnorm Set.univ = ENNReal.finite (pgScalarEvidence m₀ v₀ κ ω hv hω) := by
    change ((Normal.Conjugate.priorKernel params).withDensity _) Set.univ = _
    rw [pgScalarPosterior_apply m₀ v₀ κ ω hv hω,
      Measure.smul_apply_measurable _ _ borel.univ,
      (Normal.probability postParams).univ_eq_one, ENNReal.mul_one]
  rw [hmass]
  exact (pgScalarPosterior_apply m₀ v₀ κ ω hv hω).symm

/-! ### Exact multivariate linear-Gaussian network conditional posterior given `ω > 0` -/

/-- Gaussian observation induced by a linear-predictor Polya-Gamma augmentation
at `ψ = intercept + ⟨coefficients, w⟩` with auxiliary precision `ω > 0`. -/
def pgNetworkObservation (network : Gaussian.Network) (intercept : Carrier)
    (coefficients : List Carrier) (shaped : coefficients.length = network.length)
    (ω : Carrier) (hω : lt zero ω) : Gaussian.Observation network where
  intercept := intercept
  coefficients := coefficients
  shaped := shaped
  variance := inverse ω
  positive := inverse_of_positive_positive hω

/-- Exact multivariate linear-Gaussian network posterior identity given Polya-Gamma
precision `ω > 0`: scoring `network.law` by `exp(κ ψ - (ω / 2) ψ²)` at
`ψ = intercept + ⟨coefficients, w⟩` equals the bridge-scaled evidence times the
exact updated network law `network.update obs (κ / ω)`. -/
@[trust_claim] theorem pgNetworkPosterior_apply (network : Gaussian.Network) (intercept : Carrier)
    (coefficients : List Carrier) (shaped : coefficients.length = network.length)
    (κ ω : Carrier) (hω : lt zero ω) :
    let obs := pgNetworkObservation network intercept coefficients shaped ω hω
    network.law.withDensity
        (fun w => ENNReal.finite (pgPotential κ ω (add intercept (Gaussian.dot coefficients w)))) =
      Measure.smul
        (ENNReal.mul (ENNReal.finite (pgBridgeScale κ ω)) (obs.evidence (div κ ω)))
        (network.update obs (div κ ω)).law := by
  intro obs
  have hpot : (fun w => ENNReal.finite (pgPotential κ ω (add intercept (Gaussian.dot coefficients w)))) =
      fun w => ENNReal.mul (ENNReal.finite (pgBridgeScale κ ω)) (obs.likelihood w (div κ ω)) := by
    funext w
    rw [pgPotential_eq_scaled_gaussian hω _]
    unfold Gaussian.Observation.likelihood
    rw [ENNReal.finite_mul_finite]
    rfl
  rw [hpot,
    ← Measure.smul_withDensity network.law (ENNReal.finite (pgBridgeScale κ ω))
      (obs.likelihood_measurable (div κ ω)),
    network.score_collapse obs (div κ ω), Measure.smul_smul]

/-! ### Polson-Scott-Windle `PG(1, 0)` Laplace scale-mixture characterization -/

/-- Exact Laplace-transform characterization of a `PG(1, 0)` probability law on `ℝ`:
supported on `(0, ∞)` with `∫ exp(-ω ψ² / 2) dμ(ω) = 1 / cosh(ψ / 2)` for all `ψ ∈ ℝ`. -/
structure IsPolyaGammaOneZero (law : Measure borel) : Prop where
  isProbability : Measure.IsProbability law
  laplace : ∀ ψ : Carrier,
    lintegral law (fun ω => ENNReal.ofReal (exp (neg (mul (div ω two) (mul ψ ψ))))) =
      ENNReal.ofReal (inverse (cosh (div ψ two)))

/-- Exact Polson-Scott-Windle mixture identity: integrating `(1 / 2) * pgPotential (kappa y) ω ψ`
against any `PG(1, 0)` law recovers the exact `BernoulliLogit` likelihood `exp(y ψ) / (1 + exp ψ)`. -/
@[trust_claim] theorem pgMixture_identity {law : Measure borel} (hpg : IsPolyaGammaOneZero law)
    (y ψ : Carrier) :
    lintegral law (fun ω =>
        ENNReal.mul (ENNReal.ofReal (div one two)) (ENNReal.finite (pgPotential (kappa y) ω ψ))) =
      ENNReal.ofReal (bernoulliLogitProb y ψ) := by
  have hintegrand :
      (fun ω => ENNReal.mul (ENNReal.ofReal (div one two))
        (ENNReal.finite (pgPotential (kappa y) ω ψ))) =
      fun ω => ENNReal.mul
        (ENNReal.ofReal (mul (div one two) (exp (mul (kappa y) ψ))))
        (ENNReal.ofReal (exp (neg (mul (div ω two) (mul ψ ψ))))) := by
    funext ω
    change ENNReal.mul (ENNReal.ofReal (div one two))
      (ENNReal.ofReal (exp (sub (mul (kappa y) ψ) (mul (div ω two) (mul ψ ψ))))) = _
    rw [sub_eq_add_neg, exp_add,
      Probability.Measure.Real.ofReal_mul (exp_positive _).1 (exp_positive _).1,
      Probability.Measure.Real.ofReal_mul
        (le_of_lt (div_positive one_positive two_positive)) (exp_positive _).1,
      ENNReal.mul_assoc]
  rw [hintegrand]
  have hmeas : ENNRealMeasurable borel
      (fun ω => ENNReal.ofReal (exp (neg (mul (div ω two) (mul ψ ψ))))) :=
    ENNRealMeasurable.comp ofReal_measurable
      (MeasurableMap.comp exp_measurable
        (MeasurableMap.comp neg_measurable
          (measurable_mul
            (measurable_div (MeasurableMap.identity borel) (MeasurableMap.constant borel borel two))
            (MeasurableMap.constant borel borel (mul ψ ψ)))))
  rw [lintegral_smul _ _ hmeas, hpg.laplace ψ,
    ← Probability.Measure.Real.ofReal_mul
      (mul_nonnegative (le_of_lt (div_positive one_positive two_positive)) (exp_positive _).1)
      (le_of_lt (inverse_of_positive_positive (cosh_positive _)))]
  congr 1
  rw [bernoulliLogitProb_factor]
  unfold cosh
  rw [div_eq_mul_inverse (twoCosh (div ψ two)) two,
    inverse_mul (twoCosh_nonzero _) (inverse_nonzero two_nonzero), inverse_inverse,
    div_eq_mul_inverse (exp _), div_eq_mul_inverse one two]
  have c2 := inverse_mul_cancel two_nonzero
  real_grind

/-! ### MacKay probit moderation -/

/-- MacKay probit scale factor `√(1 + (π / 8) v)` for posterior variance `v ≥ 0`. -/
def mackayScale (v : Carrier) : Carrier :=
  (sqrt (NNReal.ofReal (add one (mul (div pi eight) v)))).val

/-- Moderated predictive logit `μ / √(1 + (π / 8) v)`. -/
def mackayLogit (μ v : Carrier) : Carrier :=
  div μ (mackayScale v)

/-- MacKay probit-moderated predictive Bernoulli probability
`σ(μ / √(1 + (π / 8) v))`. -/
def mackayPredictive (μ v : Carrier) : Carrier :=
  logistic (mackayLogit μ v)

theorem mackayArg_positive {v : Carrier} (hv : le zero v) :
    lt zero (add one (mul (div pi eight) v)) := by
  have hpi8 : le zero (div pi eight) := le_of_lt (div_positive pi_positive eight_positive)
  have hmul : le zero (mul (div pi eight) v) := mul_nonnegative hpi8 hv
  have := one_positive
  real_grind

theorem mackayScale_positive {v : Carrier} (hv : le zero v) :
    lt zero (mackayScale v) := by
  unfold mackayScale
  have hpos : NNReal.lt NNReal.zero (NNReal.ofReal (add one (mul (div pi eight) v))) := by
    change lt zero (NNReal.ofReal _).toReal
    rw [NNReal.toReal_ofReal (le_of_lt (mackayArg_positive hv))]
    exact mackayArg_positive hv
  exact sqrt_positive _ hpos

theorem one_le_mackayScale {v : Carrier} (hv : le zero v) :
    le one (mackayScale v) := by
  have h1 : NNReal.le NNReal.one (NNReal.ofReal (add one (mul (div pi eight) v))) := by
    change le one (NNReal.ofReal _).toReal
    rw [NNReal.toReal_ofReal (le_of_lt (mackayArg_positive hv))]
    have hpi8 : le zero (div pi eight) := le_of_lt (div_positive pi_positive eight_positive)
    have hmul : le zero (mul (div pi eight) v) := mul_nonnegative hpi8 hv
    real_grind
  have hs := sqrt_monotone h1
  have hsqrt1 : sqrt NNReal.one = NNReal.one :=
    (sqrt_unique NNReal.one NNReal.one (NNReal.mul_one NNReal.one)).symm
  rw [hsqrt1] at hs
  exact hs

theorem mackayScale_zero : mackayScale zero = one := by
  unfold mackayScale
  rw [mul_zero, add_zero]
  have h1 : NNReal.ofReal one = NNReal.one := NNReal.ext (NNReal.toReal_ofReal one_nonnegative)
  rw [h1]
  have hsqrt1 : sqrt NNReal.one = NNReal.one :=
    (sqrt_unique NNReal.one NNReal.one (NNReal.mul_one NNReal.one)).symm
  rw [hsqrt1]
  rfl

/-- At zero posterior variance, MacKay moderation recovers the exact plug-in logistic
sigmoid `σ(μ)`. -/
@[trust_claim] theorem mackayPredictive_zero (μ : Carrier) :
    mackayPredictive μ zero = logistic μ := by
  unfold mackayPredictive mackayLogit
  rw [mackayScale_zero, div_one]

/-- Logistic sigmoid is monotone increasing. -/
theorem logistic_monotone {a b : Carrier} (hab : le a b) : le (logistic a) (logistic b) := by
  unfold logistic
  have hneg : le (neg b) (neg a) := neg_le_neg_iff.mpr hab
  have hexp : le (exp (neg b)) (exp (neg a)) := exp_monotone hneg
  have hden : le (add one (exp (neg b))) (add one (exp (neg a))) := by real_grind
  exact div_le_div_of_positive one_nonnegative (logistic_denom_positive b) hden

/-- MacKay predictive probability is monotone in the posterior mean `μ`. -/
@[trust_claim] theorem mackayPredictive_monotone_mean {μ₁ μ₂ v : Carrier}
    (hv : le zero v) (hμ : le μ₁ μ₂) :
    le (mackayPredictive μ₁ v) (mackayPredictive μ₂ v) := by
  unfold mackayPredictive mackayLogit
  exact logistic_monotone (div_le_div_right (mackayScale_positive hv) hμ)

/-- MacKay moderation shrinks the magnitude of the predictive logit:
`|mackayLogit μ v| ≤ |μ|` for all `v ≥ 0`. -/
@[trust_claim] theorem mackayLogit_abs_le {μ v : Carrier} (hv : le zero v) :
    le (abs (mackayLogit μ v)) (abs μ) := by
  unfold mackayLogit
  have hsPos := mackayScale_positive hv
  have h1le := one_le_mackayScale hv
  rw [abs_div, abs_of_nonnegative (le_of_lt hsPos)]
  have h := div_le_div_of_positive (abs_nonnegative μ) one_positive h1le
  rwa [div_one] at h

/-- MacKay scale is monotone increasing in variance `v ≥ 0`. -/
theorem mackayScale_monotone {v₁ v₂ : Carrier} (hv : le v₁ v₂) :
    le (mackayScale v₁) (mackayScale v₂) := by
  unfold mackayScale
  have hpi8 : le zero (div pi eight) := le_of_lt (div_positive pi_positive eight_positive)
  have harg : le (add one (mul (div pi eight) v₁)) (add one (mul (div pi eight) v₂)) := by
    have hm := mul_le_mul_nonnegative_left hv hpi8
    real_grind
  exact sqrt_monotone (NNReal.ofReal_monotone harg)

/-- For nonnegative mean `μ ≥ 0`, MacKay predictive probability decreases toward `1 / 2`
as posterior variance `v` increases. -/
@[trust_claim] theorem mackayPredictive_antitone_variance_nonneg {μ v₁ v₂ : Carrier}
    (hμ : le zero μ) (hv₁ : le zero v₁) (hv : le v₁ v₂) :
    le (mackayPredictive μ v₂) (mackayPredictive μ v₁) := by
  unfold mackayPredictive mackayLogit
  exact logistic_monotone
    (div_le_div_of_positive hμ (mackayScale_positive hv₁) (mackayScale_monotone hv))

end

end RePPL.Distributions.PolyaGamma.Identity
