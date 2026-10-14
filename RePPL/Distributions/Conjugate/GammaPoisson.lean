import RePPL.Functions.Gamma
import RePPL.Functions.List
import Problib.Measure.Exchangeable.Conjugate.GammaPoisson
import Trust.Claim

/-! # Gamma–Poisson evidence

Counts are Poisson at a Gamma rate. Problib's `gammaPoissonUrn` keeps the Gamma
parameters `(a, b)` as its statistic, and its `LocalLatent` step makes the
evidence of a list of counts the urn's chain: scoring the counts under the
Gamma prior gives the chain's mass times the Gamma law at the final statistic
(`Urn.Latent.collapse`). This file computes that mass as Church code.

- `logPredictiveOf k a b` is the log negative binomial mass of one count,
  `a log b + log Γ(a + k) - log Γ(a) - log Γ(k + 1) - (a + k) log(b + 1)`. Its
  equation is Problib's `logPredictive`, the log of the urn's predictive at a
  valid statistic (`logPredictiveOf_log`).
- `logEvidenceOf ys a b` is the log evidence of a runtime list of counts in
  closed form, from their number `n`, their total `S` and `Σ log Γ(yᵢ + 1)`:
  `a log b + log Γ(a + S) - log Γ(a) - Σ log yᵢ! - (a + S) log(b + n)`. Its
  equation is Problib's `logChain`, the log of the urn's chain
  (`logEvidenceOf_log`).

`logPredictiveAt` and `logEvidenceAt` are the two at their parameters, the
constants a `ch def` calls.

Every operand is a runtime value, and every equation is stated at `base`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Conjugate.GammaPoisson

open RePPL.Ch RePPL.Ch.Semantics RePPL.Functions
open Problib.Real Problib.Real.Construction
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add sub mul zero one le selection)
open Problib.Analysis.Logarithm (logIntegral)
open Problib.Measure.Exchangeable (gammaPoissonUrn)
open Problib.Measure.Exchangeable.GammaPoisson (count logPredictive logChain logFactorials Valid)

section Code

variable {c : Ctx}

/-- `a + k`, a positive shape moved by a count. -/
def shapeAfter (shape : Val c .positive) (total : Val c .nat) : Val c .positive :=
  .positiveAddNNReal shape (.toNNReal (.natToReal total))

/-- `b + 1`, a positive rate moved by one observation. -/
def rateAfter (rate : Val c .positive) : Val c .positive :=
  .positiveAdd rate (.positive ⟨1, by decide⟩)

/-- The log negative binomial mass of the count `k` at `(a, b)`. -/
def logPredictiveOf (k : Val c .nat) (shape rate : Val c .positive) : Val c .real :=
  .realSub
    (.realSub
      (.realAdd (.realMul (.positiveToReal shape) (.logPositive rate))
        (.realSub (.lgamma (shapeAfter shape k)) (.lgamma shape)))
      (.lgamma (shiftedNat k)))
    (.realMul (.positiveToReal (shapeAfter shape k))
      (.logPositive (rateAfter rate)))

/-- The total of a list of counts. -/
def totalOf (counts : Val c (.list .nat)) : Val c .nat :=
  .listFold (.lam (.lam (.natAdd (.var (.tail .head)) (.var .head)))) (.nat 0) counts

/-- `Σ log Γ(yᵢ + 1)` over a list of counts. -/
def logFactorialsOf (counts : Val c (.list .nat)) : Val c .real :=
  .listFold (.lam (.lam (.realAdd (.lgamma (shiftedNat (.var (.tail .head)))) (.var .head))))
    (.real 0) counts

/-- The log evidence of a list of counts at `(a, b)`, in closed form. -/
def logEvidenceOf (counts : Val c (.list .nat)) (shape rate : Val c .positive) : Val c .real :=
  .realSub
    (.realSub
      (.realAdd (.realMul (.positiveToReal shape) (.logPositive rate))
        (.realSub (.lgamma (shapeAfter shape (totalOf counts))) (.lgamma shape)))
      (logFactorialsOf counts))
    (.realMul (.positiveToReal (shapeAfter shape (totalOf counts)))
      (.logPositive (shapeAfter rate (.app lengthFn counts))))

/-- `logPredictiveOf` at its parameters `(k : ℕ) (shape rate : ℝ>0)`, the
constant a `ch def` calls as `logPredictiveAt k shape rate`. λCh has no surface
spelling for `logPositive`, so it is written here and not as a `ch def`. -/
def logPredictiveAt : Val [.positive, .positive, .nat] .real :=
  logPredictiveOf (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head)

/-- `logEvidenceOf` at its parameters `(counts : List ℕ) (shape rate : ℝ>0)`,
the constant a `ch def` calls as `logEvidenceAt counts shape rate`. -/
def logEvidenceAt : Val [.positive, .positive, .list .nat] .real :=
  logEvidenceOf (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head)

end Code

/-! ### Equations -/

section Evaluation

variable {c : Ctx}

/-- A natural read as a nonnegative real and back is its count. -/
theorem natToReal_toNNReal (k : Nat) :
    NNReal.toReal (NNReal.ofReal (base.natToReal k)) = count k :=
  NNReal.toReal_ofReal (Problib.Measure.Exchangeable.GammaPoisson.count_nonnegative k)

theorem shapeAfter_eval (shape : Val c .positive) (total : Val c .nat)
    (pure : Pure (shapeAfter shape total)) (shapePure : Pure shape) (totalPure : Pure total)
    (env : Env base c) :
    ((shapeAfter shape total).eval base pure env).val =
      add (shape.eval base shapePure env).val (count (total.eval base totalPure env)) :=
  congrArg (add _) (natToReal_toNNReal _)

/-- `shapeAfter` evaluates to the shape plus the count, as a positive. -/
theorem shapeAfter_eq (shape : Val c .positive) (total : Val c .nat)
    (pure : Pure (shapeAfter shape total)) (env : Env base c) :
    (shapeAfter shape total).eval base pure env =
      ⟨add (shape.eval base (Pure.left pure) env).val (count (total.eval base (Pure.right pure) env)),
        Problib.Measure.Exchangeable.GammaPoisson.add_count_positive
          (shape.eval base (Pure.left pure) env).property _⟩ :=
  Subtype.ext (shapeAfter_eval shape total pure (Pure.left pure) (Pure.right pure) env)

/-- `rateAfter` evaluates to the rate plus one, as a positive. -/
theorem rateAfter_eq (rate : Val c .positive) (pure : Pure (rateAfter rate)) (env : Env base c) :
    (rateAfter rate).eval base pure env =
      ⟨add (rate.eval base (Pure.left pure) env).val one,
        Dedekind.add_positive (rate.eval base (Pure.left pure) env).property Dedekind.one_positive⟩ :=
  Subtype.ext (congrArg (add _) Dedekind.ofRat_one)

/-- The length of a list read by `lengthFn`. -/
theorem lengthOf_eval {α : Ty} (values : Val c (.list α)) (pure : Pure (Phrase.app lengthFn values))
    (valuesPure : Pure values) (env : Env base c) :
    (Phrase.app lengthFn values).eval base pure env = (values.eval base valuesPure env).length :=
  lengthFn_eval env (Pure.left pure) _

theorem totalOf_eval (counts : Val c (.list .nat)) (pure : Pure (totalOf counts))
    (countsPure : Pure counts) (env : Env base c) :
    (totalOf counts).eval base pure env = (show List Nat from counts.eval base countsPure env).sum := by
  revert pure
  unfold totalOf
  intro pure
  simp only [Phrase.eval, Var.get]
  induction counts.eval base countsPure env with
  | nil => rfl
  | cons head tail induction => simp only [List.foldr_cons, induction]; rfl

theorem logFactorialsOf_eval (counts : Val c (.list .nat)) (pure : Pure (logFactorialsOf counts))
    (countsPure : Pure counts) (env : Env base c) :
    (logFactorialsOf counts).eval base pure env = logFactorials (counts.eval base countsPure env) := by
  revert pure
  unfold logFactorialsOf
  intro pure
  simp only [Phrase.eval, Var.get]
  induction counts.eval base countsPure env with
  | nil => exact realLiteral_zero
  | cons head tail induction =>
      simp only [List.foldr_cons, induction]
      exact congrArg (fun value => add value _) (congrArg Problib.Analysis.lgamma (shifted_value head))

/-- The log predictive's equation: Problib's `logPredictive` at the shape, the
rate and the count. -/
@[trust_claim] theorem logPredictiveOf_eval (k : Val c .nat) (shape rate : Val c .positive)
    (pure : Pure (logPredictiveOf k shape rate)) (kPure : Pure k) (shapePure : Pure shape)
    (ratePure : Pure rate) (env : Env base c) :
    (logPredictiveOf k shape rate).eval base pure env =
      logPredictive ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (k.eval base kPure env) := by
  revert pure
  unfold logPredictiveOf
  intro pure
  simp only [Phrase.eval, UnaryOp.eval]
  rw [lgamma_shiftedNat k _ kPure, shapeAfter_eq shape k, rateAfter_eq rate]
  rfl

/-- The log evidence's equation: Problib's `logChain` at the shape, the rate and
the counts. -/
@[trust_claim] theorem logEvidenceOf_eval (counts : Val c (.list .nat)) (shape rate : Val c .positive)
    (pure : Pure (logEvidenceOf counts shape rate)) (countsPure : Pure counts)
    (shapePure : Pure shape) (ratePure : Pure rate) (env : Env base c) :
    (logEvidenceOf counts shape rate).eval base pure env =
      logChain ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (counts.eval base countsPure env) := by
  revert pure
  unfold logEvidenceOf
  intro pure
  simp only [Phrase.eval, UnaryOp.eval]
  rw [shapeAfter_eq shape (totalOf counts), shapeAfter_eq rate (Phrase.app lengthFn counts),
    totalOf_eval counts _ countsPure, lengthOf_eval counts _ countsPure,
    logFactorialsOf_eval counts _ countsPure]
  rfl

/-- At positive parameters the log predictive is the log of the urn's predictive. -/
@[trust_claim] theorem logPredictiveOf_log (k : Val c .nat) (shape rate : Val c .positive)
    (pure : Pure (logPredictiveOf k shape rate)) (kPure : Pure k) (shapePure : Pure shape)
    (ratePure : Pure rate) (env : Env base c) (prior : Carrier × Carrier) :
    (logPredictiveOf k shape rate).eval base pure env =
      logIntegral ((gammaPoissonUrn prior.1 prior.2).predictive
        ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (k.eval base kPure env)).toReal := by
  rw [logPredictiveOf_eval k shape rate pure kPure shapePure ratePure env]
  exact (Problib.Measure.Exchangeable.GammaPoisson.log_predictive
    ⟨(shape.eval base shapePure env).property, (rate.eval base ratePure env).property⟩ _).symm

/-- At positive parameters the log evidence is the log of the urn's chain, the
mass that scoring the counts under the Gamma prior leaves. -/
@[trust_claim] theorem logEvidenceOf_log (counts : Val c (.list .nat)) (shape rate : Val c .positive)
    (pure : Pure (logEvidenceOf counts shape rate)) (countsPure : Pure counts)
    (shapePure : Pure shape) (ratePure : Pure rate) (env : Env base c) (prior : Carrier × Carrier) :
    (logEvidenceOf counts shape rate).eval base pure env =
      logIntegral ((gammaPoissonUrn prior.1 prior.2).chain
        ((shape.eval base shapePure env).val, (rate.eval base ratePure env).val)
        (counts.eval base countsPure env)).toReal := by
  rw [logEvidenceOf_eval counts shape rate pure countsPure shapePure ratePure env]
  exact (Problib.Measure.Exchangeable.GammaPoisson.log_chain prior.1 prior.2
    ⟨(shape.eval base shapePure env).property, (rate.eval base ratePure env).property⟩ _).symm

end Evaluation

end RePPL.Distributions.Conjugate.GammaPoisson
