module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Analysis.Gamma.Logarithm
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

/-! # Log Beta and log binomial coefficients

Two value functions over the row `lgamma`, each with its `eval` equation.

- `logBeta a b` is `log Γ(a) + log Γ(b) - log Γ(a + b)` at positive shapes, the
  logarithm of Euler's Beta function. Its equation is Probability's `logBeta`, so a
  caller reaches `B(a, b)` through `exp_logBeta`.
- `logChoose n k` is `log Γ(n + 1) - log Γ(k + 1) - log Γ(n - k + 1)` at
  naturals, with `n - k` truncated at zero, as `natSub` is. Each shift by one
  is `1 + natToReal m` read as a positive, so `lgamma` applies with no guard.
  Its equation is `logChooseValue`, and `exp_logChoose` reads that value as
  `n! / (k! (n - k)!)` through Probability's reciprocal factorials. At `k ≤ n` that
  is the binomial coefficient. At `k > n` the coefficient is zero and the value
  is not its logarithm, so a log-mass guards `k ≤ n` before it reads the value.

Every operand is a runtime value, and the real arithmetic is the continuous
base's, so every equation is stated at `base`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.Gamma

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add sub neg zero one le selection)
open Probability.Analysis (lgamma logBeta exp exp_add exp_neg exp_log lgamma_nat)
open Probability.Analysis.Logarithm (logIntegral)
open Probability.Analysis.Real.SignedSeries (factorialTerm factorialTerm_one_positive)

section Code

variable {c : Ctx}

/-- `log B(a, b) = log Γ(a) + log Γ(b) - log Γ(a + b)`. -/
def logBetaOf (a b : Val c (.real .positive)) : Val c (.real .all) :=
  ch% lgamma a + lgamma b - lgamma (a + b)

/-- `m + 1` read as a positive: one plus the natural's real, read as a weight. -/
def shiftedNat (count : Val c .nat) : Val c (.real .positive) :=
  ch% (1 : ℝ>0) + toNNReal (toReal count)

/-- `log Γ(n + 1) - log Γ(k + 1) - log Γ(n - k + 1)`, with `n - k` truncated. -/
def logChooseOf (n k : Val c .nat) : Val c (.real .all) :=
  let remaining : Val c .nat := ch% n - k
  ch% lgamma (shiftedNat n) - lgamma (shiftedNat k) - lgamma (shiftedNat remaining)

end Code

/-! ### Values -/

/-- `m + 1` as a real. -/
noncomputable def shifted (count : Nat) : Carrier := selection.ofRat ((count + 1 : Nat) : Rat)

/-- The value `logChooseOf` computes: `log Γ` at `n + 1`, `k + 1` and
`n - k + 1`, with `n - k` truncated. -/
noncomputable def logChooseValue (n k : Nat) : Carrier :=
  sub (sub (lgamma (shifted n)) (lgamma (shifted k))) (lgamma (shifted (n - k)))

/-- `exp (logChooseValue n k) = n! / (k! (n - k)!)`, written with Probability's
reciprocal factorials `factorialTerm one m = 1/m!`. At `k ≤ n` it is the
binomial coefficient. -/
@[trust_claim] theorem exp_logChoose (n k : Nat) :
    exp (logChooseValue n k) =
      Dedekind.div (Dedekind.mul (factorialTerm one k) (factorialTerm one (n - k)))
        (factorialTerm one n) := by
  unfold logChooseValue shifted
  rw [lgamma_nat, lgamma_nat, lgamma_nat]
  have rearranged : sub
        (sub (neg (logIntegral (factorialTerm one n))) (neg (logIntegral (factorialTerm one k))))
        (neg (logIntegral (factorialTerm one (n - k)))) =
      add (add (logIntegral (factorialTerm one k)) (logIntegral (factorialTerm one (n - k))))
        (neg (logIntegral (factorialTerm one n))) := by real_grind
  rw [rearranged, exp_add, exp_add, exp_neg, exp_log _ (factorialTerm_one_positive k),
    exp_log _ (factorialTerm_one_positive (n - k)), exp_log _ (factorialTerm_one_positive n),
    Dedekind.div_eq_mul_inverse]

/-! ### Equations -/

section Evaluation

variable {c : Ctx}

@[trust_claim] theorem logBetaOf_eval (a b : Val c (.real .positive)) (pure : Pure (logBetaOf a b))
    (aPure : Pure a) (bPure : Pure b) (env : Env base c) :
    ((logBetaOf a b).eval base pure env).val =
      logBeta (a.eval base aPure env).val (b.eval base bPure env).val := by
  simp only [logBetaOf, phrase_eval] <;> rfl

/-- `1 + m`, the natural's real clamped at zero, is the rational `m + 1`. -/
theorem shifted_value (count : Nat) :
    add (selection.ofRat 1) (NNReal.toReal (NNReal.ofReal (selection.ofRat (count : Rat)))) =
      shifted count := by
  have nonnegative : le zero (selection.ofRat (count : Rat)) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_le_iff 0 _).mpr (Rat.natCast_nonneg (a := count))
  rw [NNReal.toReal_ofReal nonnegative, ← Dedekind.ofRat_add]
  unfold shifted
  congr 1
  grind

theorem shiftedNat_eval (count : Val c .nat) (pure : Pure (shiftedNat count))
    (countPure : Pure count) (env : Env base c) :
    ((shiftedNat count).eval base pure env).val = shifted (count.eval base countPure env) := by
  simp only [shiftedNat, phrase_eval]
  exact shifted_value _

theorem lgamma_shiftedNat (count : Val c .nat) (pure : Pure (shiftedNat count))
    (countPure : Pure count) (env : Env base c) :
    base.lgamma ((shiftedNat count).eval base pure env) =
      lgamma (shifted (count.eval base countPure env)) :=
  congrArg lgamma (shiftedNat_eval count pure countPure env)

@[trust_claim] theorem logChooseOf_eval (n k : Val c .nat) (pure : Pure (logChooseOf n k))
    (nPure : Pure n) (kPure : Pure k) (env : Env base c) :
    ((logChooseOf n k).eval base pure env).val =
      logChooseValue (n.eval base nPure env) (k.eval base kPure env) := by
  have natSubPure : Pure (Val.natSub n k) := Bool.and_eq_true_iff.mpr ⟨nPure, kPure⟩
  revert pure
  unfold logChooseOf
  intro pure
  simp only [phrase_eval, UnaryOp.eval]
  rw [lgamma_shiftedNat n _ nPure, lgamma_shiftedNat k _ kPure,
    lgamma_shiftedNat (.natSub n k) _ natSubPure]
  simp only [phrase_eval] <;> rfl

end Evaluation

end RePPL.Distributions.Functions.Gamma

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
