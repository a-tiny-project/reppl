module
public import RePPL.Api
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Formula
public import RePPL.Ch.Carrier.PAP.Analytic
public import Probability.Analysis.Sqrt
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
meta import RePPL.Ch.Surface

@[expose] public section

/-! The Gaussian log density as a Church function.

`logGaussian μ v x` is the logarithm of the Gaussian density's formula
`exp(-(x - μ)² ⊘ (2 · v)) / √(2 · π · v)` at a mean, a positive variance and a
point, in the order of Probability's `Gaussian.density` and of the draw
`gaussian (μ, v)`, with the point last. A model calls it wherever it reads a
Gaussian log density, as `logGaussian μ v x`. Every row is total on its carrier,
so it needs no clamp, and the continuous ADEV fold differentiates every row.

`logGaussian_eval` reads the function as the logarithm of Probability's
`Gaussian.density` at every argument, and `logGaussian_call_eval` reads every
call: the function under any substitution of pure values for its parameters.
`log_quotient` writes the logarithm of the formula as
`-(x - μ)² ⊘ (2 · v) - log(2 · π · v) / 2`, a quadratic in the point, which is
the form an ELBO's interchange reads (`logDensity`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.LogDensity

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm
open RePPL.Distributions.Normal.Formula

/-- Evaluates the log-likelihood (log probability density) of a point `x` under a
Gaussian distribution with mean `μ` and positive variance `v`, used in
log-density queries, ELBO objectives, and gradient-based inference to avoid
numerical underflow.

Evaluates `log (exp (-(x - μ)² / (2 * v)) / √(2 * π * v))` in `ℝ`.

**Obligations.** Positive variance `v : ℝ>0` ensures a strictly positive
denominator and well-defined logarithm at every real `μ` and `x`.

**Surface spelling.** `RePPL.Distributions.Normal.LogDensity.logGaussian μ v x`
inside a `ch def` or `ch%` expression. -/
@[api distributions, trust_claim] ch def logGaussian (μ : ℝ) (v : ℝ>0) (x : ℝ) ⊢ ℝ :=
  log (exp (-((x - μ) * (x - μ) / (2 * v))) / sqrt (2 * π * v))

/-- A positive spread's square root squares back to it. -/
@[trust_claim] theorem sqrt_mul_sqrt (spread : selection.Carrier) (positive : lt zero spread) :
    mul ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val)
        ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val) = spread := by
  have squared := congrArg NNReal.toReal (Probability.Analysis.sqrt_square (NNReal.ofReal spread))
  rw [NNReal.toReal_mul, NNReal.toReal_ofReal positive.1] at squared
  exact squared

/-- The logarithm of the formula `exp e / √s` at a positive spread `s` is
`e - log s / 2`. -/
@[trust_claim] theorem log_quotient (exponent spread : selection.Carrier)
    (positive : lt zero spread) :
    logIntegral (div (exp exponent) ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val)) =
      sub exponent (div (logIntegral spread) (selection.ofRat 2)) := by
  have rootPositive : lt zero ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val) :=
    Carrier.Uniform.sqrt_ofReal_positive spread positive
  have doubled : logIntegral spread =
      add (logIntegral ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val))
        (logIntegral ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val)) := by
    rw [← log_mul _ _ rootPositive rootPositive, sqrt_mul_sqrt spread positive]
  rw [div_eq_mul_inverse,
    log_mul _ _ (exp_positive exponent) (inverse_of_positive_positive rootPositive), log_exp,
    log_inverse _ rootPositive, doubled]
  generalize logIntegral ((Probability.Analysis.sqrt (NNReal.ofReal spread)).val) = root
  real_grind

/-- The Gaussian log density at a point, a mean and a variance, written out:
`-(point - mean)² ⊘ (2 · variance) - log(2 · π · variance) / 2`. -/
noncomputable def logDensity (point mean variance : selection.Carrier) : selection.Carrier :=
  sub (neg (div (mul (sub point mean) (sub point mean)) (mul (selection.ofRat 2) variance)))
    (div (logIntegral (mul (mul (selection.ofRat 2) pi) variance)) (selection.ofRat 2))

/-- The log density's function computes `logDensity` at its arguments. -/
@[trust_claim] theorem logGaussian_eval_expand (pure : Pure logGaussian) (x : base.Refined .all)
    (v : base.Refined .positive) (μ : base.Refined .all) :
    (logGaussian.eval base pure (x, v, μ, ())).val = logDensity x.val μ.val v.val := by
  simp only [logGaussian, phrase_eval, UnaryOp.eval, BinaryOp.eval, NullaryOp.eval,
    LiteralForm.denote, Var.get]
  exact log_quotient
    (neg (div (mul (sub x.val μ.val) (sub x.val μ.val)) (mul (selection.ofRat 2) v.val)))
    (mul (mul (selection.ofRat 2) pi) v.val)
    (mul_positive (mul_positive ofRat_two_positive pi_positive) v.property)

/-- At a positive variance, `logDensity` is the logarithm of Probability's Gaussian
density. -/
@[trust_claim] theorem logDensity_eq (point mean variance : selection.Carrier)
    (positive : lt zero variance) :
    logDensity point mean variance =
      logIntegral (NNReal.toReal (Gaussian.density mean variance point)) := by
  rw [Gaussian.density_toReal]
  exact (log_quotient _ _
    (mul_positive (mul_positive ofRat_two_positive pi_positive) positive)).symm

/-- The log density's function computes the logarithm of Probability's Gaussian
density at every mean, positive variance and point. -/
@[trust_claim] theorem logGaussian_eval (pure : Pure logGaussian) (x : base.Refined .all)
    (v : base.Refined .positive) (μ : base.Refined .all) :
    (logGaussian.eval base pure (x, v, μ, ())).val =
      logIntegral (NNReal.toReal (Gaussian.density μ.val v.val x.val)) :=
  (logGaussian_eval_expand pure x v μ).trans (logDensity_eq x.val μ.val v.val v.property)

section Call

/-! A call `logGaussian μ v x` in a program elaborates to `Phrase.call` over
the assignment writing `x`, `v`, and `μ` over an empty base. The laws below
read such a call at any arguments in any context. -/

variable {target : Ctx} {μ x : target ⊢ ℝ} {v : target ⊢ ℝ>0} {start : Substitution [] target}

/-- Phrases equal as trees evaluate alike. -/
theorem eval_congr {context : Ctx} {ty : Ty} {first second : context ⊢ ty}
    (same : first = second) (firstPure : Pure first) (secondPure : Pure second)
    (input : Env base context) :
    first.eval base firstPure input = second.eval base secondPure input := by
  subst same
  rfl

/-- Every parameter occurs in the log density, so a pure substitution into it
has a pure image at each parameter. -/
theorem logGaussian_images_pure
    {substitution : Substitution [.real .all, .real .positive, .real .all] target}
    (pure : Pure (logGaussian.subst substitution)) :
    Pure (substitution .head) ∧
      Pure (substitution (.tail .head)) ∧
      Pure (substitution (.tail (.tail .head))) := by
  simp_all [Syntax.Core.Pure, logGaussian, phrase_walk, Phrase.admitted]

/-- A pure call has pure arguments: the mean, -/
theorem logGaussian_mean_pure
    (pure : Pure (logGaussian.call (.cons x (.cons v (.cons μ (.base start)))))) : Pure μ :=
  (logGaussian_images_pure pure).2.2

/-- the variance, -/
theorem logGaussian_variance_pure
    (pure : Pure (logGaussian.call (.cons x (.cons v (.cons μ (.base start)))))) : Pure v :=
  (logGaussian_images_pure pure).2.1

/-- and the point. -/
theorem logGaussian_point_pure
    (pure : Pure (logGaussian.call (.cons x (.cons v (.cons μ (.base start)))))) : Pure x :=
  (logGaussian_images_pure pure).1

/-- Every call of the log density computes `logDensity` at its arguments'
values, at any pure arguments in any context. -/
@[trust_claim] theorem logGaussian_call_eval
    (pure : Pure (logGaussian.call (.cons x (.cons v (.cons μ (.base start))))))
    (input : Env base target) :
    ((logGaussian.call (.cons x (.cons v (.cons μ (.base start))))).eval
        base pure input).val =
      logDensity (x.eval base (logGaussian_point_pure pure) input).val
        (μ.eval base (logGaussian_mean_pure pure) input).val
        (v.eval base (logGaussian_variance_pure pure) input).val := by
  have agrees : Substitution.Agrees base
      (Assignment.cons x (Assignment.cons v (Assignment.cons μ (.base start)))).substitution
      (x.eval base (logGaussian_point_pure pure) input,
        v.eval base (logGaussian_variance_pure pure) input,
        μ.eval base (logGaussian_mean_pure pure) input, ())
      input := by
    intro ty parameter
    cases parameter with
    | head => intro _; rfl
    | tail parameter =>
        cases parameter with
        | head => intro _; rfl
        | tail parameter =>
            cases parameter with
            | head => intro _; rfl
            | tail parameter => exact nomatch parameter
  have read := Phrase.eval_subst base logGaussian _ _ input agrees rfl pure
  simp only [JDen.Agree] at read
  exact (congrArg Subtype.val read).trans (logGaussian_eval_expand rfl _ _ _)

end Call

end RePPL.Distributions.Normal.LogDensity
