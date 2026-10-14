import RePPL.Distributions.Binomial.Law
import RePPL.Functions.Gamma
import Trust.Claim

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

namespace RePPL.Distributions.Binomial

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Logarithm
open Problib.Analysis.Real.SignedSeries (power power_zero power_nonnegative)

/-- The log mass as Church code over a count, a success probability and a trial
count: `logChoose n k + k log p + (n - k) log(1 - p)`, each logarithm read
where its argument is positive and zero elsewhere. -/
@[trust_claim] def binomialLogMass : Val [.nat, .unitInterval, .nat] .real :=
  .realAdd (RePPL.Functions.logChooseOf (.var (.tail (.tail .head))) (.var .head))
    (.realAdd
      (.realMul (.natToReal (.var .head))
        (.valueSumCases (.toPositive (.intervalToReal (.var (.tail .head)))) (.real 0)
          (.logPositive (.var .head))))
      (.realMul (.natToReal (.natSub (.var (.tail (.tail .head))) (.var .head)))
        (.valueSumCases (.toPositive (.realSub (.real 1) (.intervalToReal (.var (.tail .head)))))
          (.real 0) (.logPositive (.var .head)))))

/-- A factor of a positive product of nonnegatives is positive. -/
private theorem positive_of_mul_left {left right : Carrier} (nonnegative : le zero left)
    (positive : lt zero (mul left right)) : lt zero left :=
  ⟨nonnegative, fun below => by
    rw [le_antisymm below nonnegative, zero_mul] at positive
    exact lt_irrefl zero positive⟩

private theorem positive_of_mul_right {left right : Carrier} (nonnegative : le zero right)
    (positive : lt zero (mul left right)) : lt zero right :=
  positive_of_mul_left nonnegative (by rw [mul_comm]; exact positive)

/-- A count times a logarithm read as zero off the positives is the logarithm of
the power, wherever a positive count needs a positive value. -/
private theorem guardedLog {count : Nat} {value : Carrier} (needed : 0 < count → lt zero value) :
    mul (selection.ofRat (count : Rat))
        (Sum.elim (fun _ => selection.ofRat 0) (fun positive => logIntegral positive.val)
          (base.toPositive value)) =
      logIntegral (power value count) := by
  by_cases positive : lt zero value
  · rw [show base.toPositive value = .inr ⟨value, positive⟩ from toPositive_of_positive positive,
      Sum.elim_inr, Problib.Analysis.Count.Binomial.log_power positive]
  · rw [show base.toPositive value = .inl () from toPositive_of_not_positive positive, Sum.elim_inl,
      Nat.eq_zero_of_not_pos fun some => positive (needed some), power_zero, log_one, ofRat_zero,
      mul_zero]

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem binomialLogMass_realizes (pure : Pure binomialLogMass)
    (successes : Nat) (success : UnitInterval) (trials : Nat)
    (support : lt zero (Problib.Analysis.Count.Binomial.mass trials success.val successes).toReal) :
    binomialLogMass.eval base pure (successes, success, trials, ()) =
      logIntegral (Problib.Analysis.Count.Binomial.mass trials success.val successes).toReal := by
  have nonnegative := Problib.Analysis.Count.Binomial.term_nonnegative success.property.1
    success.property.2 trials successes
  rw [Problib.Analysis.Count.Binomial.mass, NNReal.toReal_ofReal nonnegative] at support ⊢
  obtain ⟨within, head, tail⟩ := Problib.Analysis.Count.Binomial.term_support
    success.property.1 success.property.2 support
  have chooseEval : ∀ chosenPure, (RePPL.Functions.logChooseOf (c := [.nat, .unitInterval, .nat])
      (.var (.tail (.tail .head))) (.var .head)).eval base chosenPure (successes, success, trials, ()) =
      RePPL.Functions.logChooseValue trials successes :=
    fun chosenPure => RePPL.Functions.logChooseOf_eval _ _ chosenPure rfl rfl _
  have gap : BinaryOp.eval base BinaryOp.realSub (base.realLiteral 1) success.val =
      sub one success.val := by
    show sub (selection.ofRat 1) success.val = _
    rw [ofRat_one]
  have read : UnaryOp.eval base UnaryOp.intervalToReal (Var.get base (Var.tail Var.head)
      ((successes, success, trials, ()) : Env base [.nat, .unitInterval, .nat])) = success.val := rfl
  -- The coefficient: `logChoose` is its logarithm within the trials.
  have coefficient : RePPL.Functions.logChooseValue trials successes =
      logIntegral (selection.ofRat
        ((Problib.Analysis.Count.Binomial.choose trials successes : Nat) : Rat)) := by
    rw [Problib.Analysis.Count.Binomial.choose_eq_div within, ← RePPL.Functions.exp_logChoose,
      Problib.Analysis.log_exp]
  -- The mass's logarithm splits over its three positive factors.
  unfold Problib.Analysis.Count.Binomial.term at support ⊢
  have coefficientNonnegative : le zero
      (selection.ofRat ((Problib.Analysis.Count.Binomial.choose trials successes : Nat) : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have powers := positive_of_mul_right (mul_nonnegative (power_nonnegative success.property.1 _)
    (power_nonnegative (sub_nonnegative success.property.2) _)) support
  rw [log_mul _ _ (positive_of_mul_left coefficientNonnegative support) powers,
    log_mul _ _ (positive_of_mul_left (power_nonnegative success.property.1 _) powers)
      (positive_of_mul_right (power_nonnegative (sub_nonnegative success.property.2) _) powers)]
  revert pure
  unfold binomialLogMass
  intro pure
  simp only [↓Val.eval_sumCases, Phrase.eval, chooseEval, read, gap]
  rw [coefficient]
  exact congrArg (add _) (congr (congrArg add (guardedLog head)) (guardedLog tail))

end RePPL.Distributions.Binomial
