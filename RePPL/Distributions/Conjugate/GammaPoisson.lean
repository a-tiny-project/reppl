module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Distributions.Functions.Gamma
public import RePPL.Distributions.Functions.List
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Measure.Exchangeable.Conjugate.GammaPoisson
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Gamma–Poisson evidence

Counts are Poisson at a Gamma rate. Probability's `gammaPoissonUrn` keeps the Gamma
parameters `(a, b)` as its statistic, and its `LocalLatent` step makes the
evidence of a list of counts the urn's chain: scoring the counts under the
Gamma prior gives the chain's mass times the Gamma law at the final statistic
(`Urn.Latent.collapse`). This file computes that mass as Church code.

- `logPredictiveOf k a b` is the log negative binomial mass of one count,
  `a log b + log Γ(a + k) - log Γ(a) - log Γ(k + 1) - (a + k) log(b + 1)`. Its
  equation is Probability's `logPredictive`, the log of the urn's predictive at a
  valid statistic (`logPredictiveOf_log`).
- `logEvidenceOf ys a b` is the log evidence of a runtime list of counts in
  closed form, from their number `n`, their total `S` and `Σ log Γ(yᵢ + 1)`:
  `a log b + log Γ(a + S) - log Γ(a) - Σ log yᵢ! - (a + S) log(b + n)`. Its
  equation is Probability's `logChain`, the log of the urn's chain
  (`logEvidenceOf_log`).

`logPredictiveAt` and `logEvidenceAt` are the two at their parameters, the
constants a `ch def` calls.

Every operand is a runtime value, and every equation is stated at `base`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Conjugate.GammaPoisson

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Distributions.Functions.List RePPL.Distributions.Functions.Gamma
open Probability.Real Probability.Real.Construction
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add sub mul zero one le selection)
open Probability.Analysis.Logarithm (logIntegral)
open Probability.Measure.Exchangeable (gammaPoissonUrn)
open Probability.Measure.Exchangeable.GammaPoisson (count logPredictive logChain logFactorials Valid)

section Code

variable {c : Ctx}

/-- `a + k`, a positive shape moved by a count. -/
def shapeAfter (shape : Val c (.real .positive)) (total : Val c .nat) : Val c (.real .positive) :=
  ch% shape + toNNReal (toReal total)

/-- `b + 1`, a positive rate moved by one observation. -/
def rateAfter (rate : Val c (.real .positive)) : Val c (.real .positive) := ch% rate + (1 : ℝ>0)

/-- Suppose we draw an event rate from a gamma distribution and observe a
Poisson count `k` at that rate. Integrating out the rate gives a negative
binomial distribution. `logPredictiveOf k shape rate` constructs a λCh
expression for its log mass at `k`.

Positive `shape` and `rate` ensure that every argument to `log` and `lgamma`
is positive. In a `ch def` body use `logPredictiveAt`. -/
@[api distributions]
def logPredictiveOf (k : Val c .nat) (shape rate : Val c (.real .positive)) : Val c (.real .all) :=
  ch% ((toReal shape * log rate + (lgamma (shapeAfter shape k) - lgamma shape)) -
      lgamma (shiftedNat k)) - toReal (shapeAfter shape k) * log (rateAfter rate)

/-- The total of a list of counts. -/
def totalOf (counts : Val c (.list .nat)) : Val c .nat :=
  ch% foldr (fun current total => current + total) (0 : ℕ) counts

/-- `Σ log Γ(yᵢ + 1)` over a list of counts. -/
def logFactorialsOf (counts : Val c (.list .nat)) : Val c (.real .all) :=
  ch% foldr (fun current total => lgamma (shiftedNat current) + total) (0 : ℝ) counts

/-- Construct the log marginal likelihood of a list of Poisson counts that
share one gamma-distributed rate. We integrate out the shared rate once for
the whole list. The expression is defined for positive `shape` and `rate`,
including when the list is empty.

Use `logEvidenceOf counts shape rate` to build a λCh expression and
`logEvidenceAt` in a `ch def` body. -/
@[api distributions]
def logEvidenceOf (counts : Val c (.list .nat)) (shape rate : Val c (.real .positive)) :
    Val c (.real .all) :=
  let observations : Val c .nat := ch% (lengthFn : List ℕ → ℕ) counts
  ch% ((toReal shape * log rate + (lgamma (shapeAfter shape (totalOf counts)) - lgamma shape)) -
      logFactorialsOf counts) -
    toReal (shapeAfter shape (totalOf counts)) * log (shapeAfter rate observations)

/-- In a `ch def` body, `logPredictiveAt k shape rate` gives the log
probability of a single Poisson count after integrating out a
gamma-distributed rate. Both gamma parameters must be positive. -/
@[api distributions]
def logPredictiveAt : Val [.real .positive, .real .positive, .nat] (.real .all) :=
  ch% count, shape, rate ⊢ logPredictiveOf count shape rate

/-- In a `ch def` body, `logEvidenceAt counts shape rate` gives the log
probability of the sequence `counts` after integrating out the shared rate.
The gamma prior has positive shape and rate parameters. -/
@[api distributions]
def logEvidenceAt : Val [.real .positive, .real .positive, .list .nat] (.real .all) :=
  ch% counts, shape, rate ⊢ logEvidenceOf counts shape rate

end Code

/-! ### Equations -/

section Evaluation

variable {c : Ctx}

/-- A natural read as a nonnegative real and back is its count. -/
theorem natToReal_toNNReal (k : Nat) :
    NNReal.toReal (NNReal.ofReal (base.rat (k : Rat))) = count k :=
  NNReal.toReal_ofReal (Probability.Measure.Exchangeable.GammaPoisson.count_nonnegative k)

theorem shapeAfter_eval (shape : Val c (.real .positive)) (total : Val c .nat)
    (pure : Pure (shapeAfter shape total)) (shapePure : Pure shape) (totalPure : Pure total)
    (env : Env base c) :
    ((shapeAfter shape total).eval base pure env).val =
      add (shape.eval base shapePure env).val (count (total.eval base totalPure env)) := by
  simp only [shapeAfter, phrase_eval]
  exact congrArg (add _) (natToReal_toNNReal _)

/-- `shapeAfter` evaluates to the shape plus the count, as a positive. -/
theorem shapeAfter_eq (shape : Val c (.real .positive)) (total : Val c .nat)
    (pure : Pure (shapeAfter shape total)) (env : Env base c) :
    (shapeAfter shape total).eval base pure env =
      ⟨add (shape.eval base (Pure.left pure) env).val
          (count (total.eval base (Pure.right pure) env)),
        Probability.Measure.Exchangeable.GammaPoisson.add_count_positive
          (shape.eval base (Pure.left pure) env).property _⟩ :=
  Subtype.ext (shapeAfter_eval shape total pure (Pure.left pure) (Pure.right pure) env)

/-- `rateAfter` evaluates to the rate plus one, as a positive. -/
theorem rateAfter_eq (rate : Val c (.real .positive)) (pure : Pure (rateAfter rate))
    (env : Env base c) :
    (rateAfter rate).eval base pure env =
      ⟨add (rate.eval base (Pure.left pure) env).val one,
        Dedekind.add_positive (rate.eval base (Pure.left pure) env).property
          Dedekind.one_positive⟩ := by
  apply Subtype.ext
  simp only [rateAfter, phrase_eval]
  exact congrArg (add _) Dedekind.ofRat_one

/-- The length of a list read by `lengthFn`. -/
theorem lengthOf_eval {α : Ty} (values : Val c (.list α)) (pure : Pure (Phrase.app lengthFn values))
    (valuesPure : Pure values) (env : Env base c) :
    (Phrase.app lengthFn values).eval base pure env =
      (Surface.Derived.ListLaw.denoteDecode base α (values.eval base valuesPure env)).length := by
  simp only [phrase_eval]
  have read := lengthFn_eval env (Pure.left pure)
    (Surface.Derived.ListLaw.denoteDecode base α (values.eval base valuesPure env))
  rwa [Surface.Derived.ListLaw.denoteEncode_decode] at read

theorem totalOf_eval (counts : Val c (.list .nat)) (pure : Pure (totalOf counts))
    (countsPure : Pure counts) (env : Env base c) :
    (totalOf counts).eval base pure env =
      List.sum (α := Nat)
        (Surface.Derived.ListLaw.denoteDecode base .nat (counts.eval base countsPure env)) := by
  revert pure
  unfold totalOf
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share]
  induction Surface.Derived.ListLaw.denoteDecode base .nat (counts.eval base _ env) with
  | nil => rfl
  | cons head tail induction => simp only [List.foldr_cons, induction]; rfl

theorem logFactorialsOf_eval (counts : Val c (.list .nat)) (pure : Pure (logFactorialsOf counts))
    (countsPure : Pure counts) (env : Env base c) :
    ((logFactorialsOf counts).eval base pure env).val =
      logFactorials
        (Surface.Derived.ListLaw.denoteDecode base .nat (counts.eval base countsPure env)) := by
  revert pure
  unfold logFactorialsOf
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [shiftedNat, phrase_eval, Var.get, Ty.share, UnaryOp.eval, BinaryOp.eval]
  induction Surface.Derived.ListLaw.denoteDecode base .nat (counts.eval base _ env) with
  | nil => exact rat_zero
  | cons head tail induction =>
      simp only [List.foldr_cons, induction]
      exact congrArg (fun value => add value _)
        (congrArg Probability.Analysis.lgamma (shifted_value head))

/-- The log predictive's equation: Probability's `logPredictive` at the shape, the
rate and the count. -/
@[trust_claim] theorem logPredictiveOf_eval (k : Val c .nat) (shape rate : Val c (.real .positive))
    (pure : Pure (logPredictiveOf k shape rate)) (kPure : Pure k) (shapePure : Pure shape)
    (ratePure : Pure rate) (env : Env base c) :
    ((logPredictiveOf k shape rate).eval base pure env).val =
      logPredictive ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (k.eval base kPure env) := by
  revert pure
  unfold logPredictiveOf
  intro pure
  simp only [phrase_eval, UnaryOp.eval]
  rw [lgamma_shiftedNat k _ kPure, shapeAfter_eq shape k, rateAfter_eq rate]
  rfl

/-- The log evidence's equation: Probability's `logChain` at the shape, the rate and
the counts. -/
@[trust_claim] theorem logEvidenceOf_eval (counts : Val c (.list .nat))
    (shape rate : Val c (.real .positive)) (pure : Pure (logEvidenceOf counts shape rate))
    (countsPure : Pure counts) (shapePure : Pure shape) (ratePure : Pure rate) (env : Env base c) :
    ((logEvidenceOf counts shape rate).eval base pure env).val =
      logChain ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (Surface.Derived.ListLaw.denoteDecode base .nat (counts.eval base countsPure env)) := by
  revert pure
  unfold logEvidenceOf
  intro pure
  simp only [phrase_eval, UnaryOp.eval]
  rw [shapeAfter_eq shape (totalOf counts), shapeAfter_eq rate (Phrase.app lengthFn counts),
    totalOf_eval counts _ countsPure, lengthOf_eval counts _ countsPure,
    logFactorialsOf_eval counts _ countsPure]
  rfl

/-- At positive parameters the log predictive is the log of the urn's predictive. -/
@[trust_claim] theorem logPredictiveOf_log (k : Val c .nat) (shape rate : Val c (.real .positive))
    (pure : Pure (logPredictiveOf k shape rate)) (kPure : Pure k) (shapePure : Pure shape)
    (ratePure : Pure rate) (env : Env base c) (prior : Carrier × Carrier) :
    ((logPredictiveOf k shape rate).eval base pure env).val =
      logIntegral ((gammaPoissonUrn prior.1 prior.2).predictive
        ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (k.eval base kPure env)).toReal := by
  rw [logPredictiveOf_eval k shape rate pure kPure shapePure ratePure env]
  exact (Probability.Measure.Exchangeable.GammaPoisson.log_predictive
    (s := ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val))
    ⟨(show Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
        (shape.eval base shapePure env).val
        from (shape.eval base shapePure env).property),
      (show Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
        (rate.eval base ratePure env).val
        from (rate.eval base ratePure env).property)⟩
    _).symm

/-- At positive parameters the log evidence is the log of the urn's chain, the
mass that scoring the counts under the Gamma prior leaves. -/
@[trust_claim] theorem logEvidenceOf_log (counts : Val c (.list .nat))
    (shape rate : Val c (.real .positive)) (pure : Pure (logEvidenceOf counts shape rate))
    (countsPure : Pure counts) (shapePure : Pure shape) (ratePure : Pure rate) (env : Env base c)
    (prior : Carrier × Carrier) :
    ((logEvidenceOf counts shape rate).eval base pure env).val =
      logIntegral ((gammaPoissonUrn prior.1 prior.2).chain
        ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (Surface.Derived.ListLaw.denoteDecode base .nat
          (counts.eval base countsPure env))).toReal := by
  rw [logEvidenceOf_eval counts shape rate pure countsPure shapePure ratePure env]
  exact (Probability.Measure.Exchangeable.GammaPoisson.log_chain prior.1 prior.2
    (s := ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val))
    ⟨(show Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
        (shape.eval base shapePure env).val
        from (shape.eval base shapePure env).property),
      (show Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
        (rate.eval base ratePure env).val
        from (rate.eval base ratePure env).property)⟩
    _).symm

end Evaluation

end RePPL.Distributions.Conjugate.GammaPoisson

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
