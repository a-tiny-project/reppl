module
public import RePPL.Ch.Surface
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Measurable.Substitution
import RePPL.Ch.Meaning.Safe.TacticAttr
public import Probability.Analysis.Gaussian.Density
meta import Trust.Claim
meta import RePPL.Ch.Meaning.Safe.TacticAttr
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Gaussian density formulas as pure deterministic Church values. -/

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

open Ch.Syntax.Binding Ch.Meaning.Measurable.Substitution

variable {context : Ctx} {environment : FirstOrderContext context}

namespace Formula

namespace GaussianCode

/-- The environment after the point, the mean and the variance are bound, the
variance nearest. -/
abbrev bound (environment : FirstOrderContext context) :=
  FirstOrderContext.cons (.real .positive)
    (FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) environment))

/-- The positive literal two. -/
def two : RatIn .positive := ⟨2, rfl⟩

/-- `-(point - mean)² ⊘ (2 · variance)`. -/
def exponent : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ :=
  ch% point, mean, variance ⊢
    -(((point - mean) * (point - mean)) / ((two : ℝ>0) * variance))

/-- `2 · π · variance`. -/
def spread : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ>0 := ch% point, mean, variance ⊢ ((two : ℝ>0) * π) * variance

/-- The exponential over the normalizer, `exp exponent / √spread`. -/
def quotient : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ>0 := ch% (exp exponent : ℝ>0) / sqrt spread

@[trust_claim] theorem quotient_measurable :
    ValueMeasurable (bound environment) (.real .positive) quotient rfl :=
  Meaning.Measurable.Evidence.valueMeasurable _ _ _ _

/-- The quotient is the Gaussian density at the bound point, mean and
variance. -/
@[trust_claim] theorem quotient_eval (variance : base.Refined .positive)
    (mean point : base.Refined .all) (input : Env base context) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
        (quotient.eval base rfl (variance, mean, point, input)) =
      Gaussian.density mean.val variance.val point.val := by
  apply NNReal.ext
  simp only [quotient, exponent, spread, phrase_eval, Var.get]
  rw [Gaussian.density_toReal]
  rfl

end GaussianCode

end Formula

namespace Likelihood

open Formula

/-- The Gaussian density's formula as a closed Church function of a point, a
mean and a positive variance, declared in that order. -/
@[trust_claim] def gaussianFormula :
    Val [.real .positive, .real .all, .real .all] (.real .positive) :=
  ch% observation, mean, variance ⊢ GaussianCode.quotient

@[safe_rule] theorem gaussianFormula_safe :
    Meaning.Safe gaussianFormula Probability.Measure.Set.univ :=
  Meaning.Safe.of_pure rfl _

end Likelihood

namespace Formula

open Likelihood (gaussianFormula)

/-- `exp(-(point - mean)² ⊘ (2 · variance)) / √(2 · π · variance)`, read as a
weight. Every row is total on its carrier, so the formula needs no clamp. -/
def gaussianWeight (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) : context ⊢ ℝ≥0 :=
  ch% toNNReal (gaussianFormula point mean variance)

variable {point mean : context ⊢ ℝ} {variance : context ⊢ ℝ>0}

private theorem arguments_pure (hp : Pure point) (hm : Pure mean) (hv : Pure variance) :
    ∀ {ty : Syntax.Type.Ty} (v : Var [.real .positive, .real .all, .real .all] ty),
      Pure ((Assignment.cons variance (.cons mean (.cons point .nil))).get v) :=
  Assignment.pure_cons hv (Assignment.pure_cons hm (Assignment.pure_cons hp Assignment.pure_nil))

theorem gaussianWeight_pure (hp : Pure point) (hm : Pure mean) (hv : Pure variance) :
    Pure (gaussianWeight point mean variance) :=
  call_pure (value := gaussianFormula) rfl
    (.cons variance (.cons mean (.cons point .nil))) (arguments_pure hp hm hv)

@[trust_claim] theorem gaussianFormula_eval (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0)
    (hp : Pure point) (hm : Pure mean) (hv : Pure variance)
    (pure : Pure (gaussianFormula.call (.cons variance (.cons mean (.cons point .nil)))))
    (input : Env base context) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
      ((gaussianFormula.call (.cons variance (.cons mean (.cons point .nil)))).eval base pure input) =
    Gaussian.density (mean.eval base hm input).val
      (variance.eval base hv input).val (point.eval base hp input).val := by
  refine (congrArg (UnaryOp.eval base (.widen (e := .nonneg) rfl))
    (eval_call_pure (value := gaussianFormula) rfl
      (.cons variance (.cons mean (.cons point .nil))) (arguments_pure hp hm hv) pure input)).trans ?_
  exact GaussianCode.quotient_eval (context := []) _ _ _ ()

end Formula

end RePPL.Distributions.Normal

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
