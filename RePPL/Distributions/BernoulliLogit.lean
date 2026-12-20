module

public import Probability.Analysis.Exponential
public import Probability.Analysis.Real.Absolute
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! The softplus of the Bernoulli-logit likelihood.

A label `y = ±1` at a linear score `z` has likelihood `σ(y z)`, the logistic
function `1 / (1 + exp (−y z))`. Its logarithm is `−softplus (−y z)`, where
`softplus a = log (1 + exp a)`.

Softplus moves by at most its argument's move. For `b ≤ a` the gap
`exp (a − b)` is at least one, so `1 + exp a ≤ exp (a − b) * (1 + exp b)`, and
the logarithm's monotonicity and its product law bound the increase by `a − b`.
The bound at `b = 0` bounds softplus itself by `log 2 + |a|`. A reparameterized
expectation of the log-likelihood is dominated through these two bounds, and
`logLikelihood_eq` reads the log-likelihood as the negated softplus.
-/

set_option autoImplicit false

namespace RePPL.Distributions.BernoulliLogit

open Probability.Analysis Probability.Analysis.Logarithm Probability.Analysis.Real
open Probability.Real.Construction.Dedekind

/-- Smooth positive hinge `log (1 + exp a)` whose negation `-softplus (-y * z)`
gives the exact log-likelihood of a binary logistic regression observation
`y ∈ {-1, +1}` at linear predictor `z`.

Satisfies `0 ≤ softplus a - softplus b ≤ a - b` for `b ≤ a`
(`softplus_increment`), providing the Lipschitz bound needed for dominated
convergence of logistic regression expectations. -/
noncomputable def softplus (a : selection.Carrier) : selection.Carrier :=
  logIntegral (add one (exp a))

/-- The softplus's argument is positive. -/
theorem shifted_positive (a : selection.Carrier) : lt zero (add one (exp a)) := by
  have positive := exp_positive a
  real_grind

/-- Softplus is nondecreasing, and it increases by at most its argument's
increase. -/
theorem softplus_increment {a b : selection.Carrier} (ordered : le b a) :
    le zero (sub (softplus a) (softplus b)) ∧ le (sub (softplus a) (softplus b)) (sub a b) := by
  have increasing : le (exp b) (exp a) := exp_monotone ordered
  have below : le (softplus b) (softplus a) := log_monotone _ _ (shifted_positive b) (by real_grind)
  have gap : le one (exp (sub a b)) := by
    have raised := exp_monotone (show le zero (sub a b) by real_grind)
    rwa [exp_zero] at raised
  have split : exp a = mul (exp (sub a b)) (exp b) := by
    rw [← exp_add]
    congr 1
    real_grind
  have dominated : le (add one (exp a)) (mul (exp (sub a b)) (add one (exp b))) := by
    rw [split]
    real_grind
  have above := log_monotone _ _ (shifted_positive a) dominated
  rw [log_mul _ _ (exp_positive _) (shifted_positive b), log_exp] at above
  unfold softplus at below ⊢
  exact ⟨by real_grind, by real_grind⟩

/-- Softplus is 1-Lipschitz: `|log (1 + eᵃ) − log (1 + eᵇ)| ≤ |a − b|`. -/
@[trust_claim] theorem softplus_lipschitz (a b : selection.Carrier) :
    le (abs (sub (softplus a) (softplus b))) (abs (sub a b)) := by
  rcases le_total b a with ordered | reverse
  · obtain ⟨nonnegative, bounded⟩ := softplus_increment ordered
    rw [abs_of_nonnegative nonnegative, abs_of_nonnegative (by real_grind)]
    exact bounded
  · obtain ⟨nonnegative, bounded⟩ := softplus_increment reverse
    rw [abs_sub_comm, abs_sub_comm a, abs_of_nonnegative nonnegative,
      abs_of_nonnegative (by real_grind)]
    exact bounded

/-- Softplus is nonnegative and at most `softplus 0 + |a|`. -/
@[trust_claim] theorem softplus_size (a : selection.Carrier) :
    le zero (softplus a) ∧ le (softplus a) (add (softplus zero) (abs a)) := by
  have positive := exp_positive a
  have nonnegative : le zero (softplus a) := by
    have raised := log_monotone one (add one (exp a)) one_positive (by real_grind)
    rwa [log_one] at raised
  have bounded := softplus_lipschitz a zero
  rw [show sub a zero = a by real_grind] at bounded
  have moved := (abs_le.mp bounded).2
  exact ⟨nonnegative, by real_grind⟩

/-- Softplus's size is at most `softplus 0 + |a|`. -/
theorem softplus_abs_le (a : selection.Carrier) :
    le (abs (softplus a)) (add (softplus zero) (abs a)) := by
  rw [abs_of_nonnegative (softplus_size a).1]
  exact (softplus_size a).2

/-- The log-likelihood of a label `y` at a score `z`: `log σ(y z)`, where
`σ(t) = 1 / (1 + exp (−t))`. -/
noncomputable def logLikelihood (label score : selection.Carrier) : selection.Carrier :=
  logIntegral (inverse (add one (exp (neg (mul label score)))))

/-- The log-likelihood is the negated softplus of the negated margin. -/
@[trust_claim] theorem logLikelihood_eq (label score : selection.Carrier) :
    logLikelihood label score = neg (softplus (neg (mul label score))) :=
  log_inverse _ (shifted_positive _)

end RePPL.Distributions.BernoulliLogit
