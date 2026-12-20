module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Distributions.Binomial.Law
public import RePPL.Distributions.Functions.Gamma
public import RePPL.Distributions.Functions.LogComplement
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The binomial log mass

A model scores an observed count with `binomialLogMass`, Church code over the
count, the success probability and the trial count:
`logChoose n k + k log p + (n - k) log(1 - p)`, each logarithm read where its
argument is positive and zero elsewhere. Where the mass is positive the code is
the mass's logarithm (`binomialLogMass_realizes`). There, `k ≤ n`, so
`logChoose` is the logarithm of the coefficient, and a logarithm read as zero
has exponent zero, at `p = 0` with no successes or at `p = 1` with no failures.

The count heads the context and the parameters follow in the kernel's order. The
log mass has no registry kind yet, so it stays a tagged claim.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Binomial.Mass

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Analysis.Real.SignedSeries (power power_zero power_nonnegative)

/-- The log mass as Church code over a count, a success probability and a trial
count: `logChoose n k + k log p + (n - k) log(1 - p)`, each logarithm read
where its argument is positive and zero elsewhere. Off the support, at `p = 0`
with `k > 0` or at `p = 1` with `n - k > 0`, the mass is zero and the zero arm
is not the log of the mass: the function makes no claim there. -/
@[trust_claim] def binomialLogMass : Val [.nat, .real .unitInterval, .nat] (.real .all) :=
  let coefficient : Val [.nat, .real .unitInterval, .nat] (.real .all) :=
    RePPL.Distributions.Functions.Gamma.logChooseOf (ch% trials, success, count ⊢ trials)
      (ch% trials, success, count ⊢ count)
  let complement : Val [.nat, .real .unitInterval, .nat] (.real .all) :=
    RePPL.Distributions.Functions.LogComplement.logComplement.instantiate
      (ch% trials, success, count ⊢ toReal success)
  ch% trials, success, count ⊢ coefficient +
    (toReal count * (match toPositive? (toReal success) with
      | inl rejected => 0
      | inr positive => log positive) +
      toReal (trials - count) * complement)

/-- A factor of a positive product of nonnegatives is positive. -/
theorem positive_of_mul_left {left right : Carrier} (nonnegative : le zero left)
    (positive : lt zero (mul left right)) : lt zero left :=
  ⟨nonnegative, fun below => by
    rw [le_antisymm below nonnegative, zero_mul] at positive
    exact lt_irrefl zero positive⟩

theorem positive_of_mul_right {left right : Carrier} (nonnegative : le zero right)
    (positive : lt zero (mul left right)) : lt zero right :=
  positive_of_mul_left nonnegative (by rw [mul_comm]; exact positive)

/-- A count times a logarithm read as zero off the positives is the logarithm of
the power, wherever a positive count needs a positive value. -/
private theorem guardedLog {count : Nat} {value : Carrier} (needed : 0 < count → lt zero value) :
    base.mul (base.rat (count : Rat))
        (Sum.elim (fun _ => (⟨base.rat 0, base.in_all _⟩ : base.Refined .all))
          (fun positive => ⟨base.log positive, base.in_all _⟩)
          (base.classify .positive value)).val = logIntegral (power value count) := by
  by_cases positive : lt zero value
  · rw [show base.classify .positive value = .inr ⟨value, positive⟩ from classify_of_holds positive,
      Sum.elim_inr]
    exact (Probability.Analysis.Count.Binomial.log_power positive count).symm
  · rw [show base.classify .positive value = .inl () from classify_of_not_holds positive,
      Sum.elim_inl]
    show mul (selection.ofRat (count : Rat)) (selection.ofRat 0) = _
    rw [Nat.eq_zero_of_not_pos fun some => positive (needed some), power_zero, log_one, ofRat_zero,
      mul_zero]

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem binomialLogMass_realizes (pure : Pure binomialLogMass) (successes : Nat)
    (success : UnitInterval) (trials : Nat)
    (support : lt zero
      (Probability.Analysis.Count.Binomial.mass trials success.val successes).toReal) :
    (binomialLogMass.eval base pure (successes, success, trials, ())).val =
      logIntegral
        (Probability.Analysis.Count.Binomial.mass trials success.val successes).toReal := by
  have nonnegative := Probability.Analysis.Count.Binomial.term_nonnegative success.property.1
    success.property.2 trials successes
  rw [Probability.Analysis.Count.Binomial.mass, NNReal.toReal_ofReal nonnegative] at support ⊢
  obtain ⟨within, head, tail⟩ := Probability.Analysis.Count.Binomial.term_support
    success.property.1 success.property.2 support
  have chooseEval : ∀ chosenPure,
      ((RePPL.Distributions.Functions.Gamma.logChooseOf (c := [.nat, .real .unitInterval, .nat])
            (.var (.tail (.tail .head))) (.var .head)).eval
          base chosenPure (successes, success, trials, ())).val =
        RePPL.Distributions.Functions.Gamma.logChooseValue trials successes := fun chosenPure =>
          (RePPL.Distributions.Functions.Gamma.logChooseOf_eval _ _ chosenPure rfl rfl _).trans
            (by simp only [phrase_eval, Var.get])
  -- The coefficient: `logChoose` is its logarithm within the trials.
  have coefficient : RePPL.Distributions.Functions.Gamma.logChooseValue trials successes =
      logIntegral (selection.ofRat
        ((Probability.Analysis.Count.Binomial.choose trials successes : Nat) : Rat)) := by
    rw [Probability.Analysis.Count.Binomial.choose_eq_div within,
      ← RePPL.Distributions.Functions.Gamma.exp_logChoose, Probability.Analysis.log_exp]
  -- The mass's logarithm splits over its three positive factors.
  unfold Probability.Analysis.Count.Binomial.term at support ⊢
  have coefficientNonnegative : le zero
      (selection.ofRat
        ((Probability.Analysis.Count.Binomial.choose trials successes : Nat) : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have powers := positive_of_mul_right
    (mul_nonnegative (power_nonnegative success.property.1 _)
      (power_nonnegative (sub_nonnegative success.property.2) _))
    support
  rw [log_mul _ _ (positive_of_mul_left coefficientNonnegative support) powers,
    log_mul _ _ (positive_of_mul_left (power_nonnegative success.property.1 _) powers)
      (positive_of_mul_right (power_nonnegative (sub_nonnegative success.property.2) _) powers)]
  revert pure
  unfold binomialLogMass
  intro pure
  have complementRead : ∀ evidence,
      ((RePPL.Distributions.Functions.LogComplement.logComplement.instantiate (.widen (e := .all)
            (by decide) (.var (.tail .head)) :
            Val [.nat, .real .unitInterval, .nat] (.real .all))).eval
          base evidence (successes, success, trials, ())).val =
        Sum.elim (fun _ => selection.ofRat 0) (fun positive => logIntegral positive.val)
          (base.classify .positive (sub one success.val)) := fun evidence =>
            (RePPL.Distributions.Functions.LogComplement.logComplement_eval _ rfl evidence _).trans
              (by simp only [phrase_eval, Var.get] <;> rfl)
  simp only [↓Val.eval_sumCases, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote, complementRead, chooseEval]
  rw [coefficient]
  refine congrArg (add _) (congr (congrArg add (guardedLog head)) (Eq.trans ?_ (guardedLog tail)))
  cases base.classify .positive (sub one success.val) <;> rfl

end RePPL.Distributions.Binomial.Mass

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
