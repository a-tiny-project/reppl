module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Normal.Formula
public import RePPL.Inference.Exact.Deterministic
public import Probability.Analysis.Gaussian.Density
meta import Trust.Claim

@[expose] public section

/-! Gaussian densities as deterministic Church code.

`gaussianPositiveCode` computes the Gaussian density's formula on the positive
reals, reading the point and the mean from two real values and the variance
from a positive one. The exponential is `expPositive`, the normalizer is
`positiveSqrt` of `2 · π · variance` with `positivePi`, and their quotient is
`positiveDiv`. Every row is total on its carrier, so the formula needs no
clamp. Its law is the Dirac at Probability's `Gaussian.density` at every input.
The density code reads that positive value as a weight through
`positiveToNNReal`. The ratio code divides two of them first.

The native evaluation of exp, π and √ is not proved against the real
functions.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Gaussian

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {context : Ctx} {environment : FirstOrderContext context}

namespace GaussianCode
export RePPL.Distributions.Normal.Formula.GaussianCode (bound two exponent spread quotient quotient_measurable quotient_eval)
end GaussianCode

export RePPL.Distributions.Normal.Formula (gaussianWeight)

open RePPL.Distributions.Normal.Formula (gaussianWeight_pure gaussianFormula_eval)
open RePPL.Distributions.Normal.Formula.GaussianCode

/-- The Gaussian density at delivered values of the point, the mean and the
variance. -/
def gaussianWeightValue (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive)) :
    Exact.Plan.ChurchValue environment (.real .nonneg) :=
  let pure := gaussianWeight_pure point.evidence.pure mean.evidence.pure variance.evidence.pure
  ⟨_, ⟨pure, Meaning.Measurable.Evidence.valueMeasurable _ _ _ _⟩⟩

/-- The value is Probability's Gaussian density. -/
theorem gaussianWeightValue_eval (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive))
    (input : Env base context) :
    (gaussianWeightValue point mean variance).eval input =
      Gaussian.density (mean.eval input).val (variance.eval input).val (point.eval input).val := by
  simp only [Exact.Plan.ChurchValue.eval, gaussianWeightValue, gaussianWeight, phrase_eval]
  exact gaussianFormula_eval point.value mean.value variance.value point.evidence.pure
    mean.evidence.pure variance.evidence.pure _ input

/-- The Gaussian density's formula at a point, a mean and a positive variance:
`exp(-(point - mean)² ⊘ (2 · variance)) / √(2 · π · variance)`. -/
@[trust_claim] def gaussianPositiveCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) :
    context ⊢ Prob ℝ>0 :=
  ch% do
    let pointValue ← pure point
    let meanValue ← pure (mean.weaken (.real .all))
    let varianceValue ← pure ((variance.weaken (.real .all)).weaken (.real .all))
    pure quotient

@[trust_claim] theorem gaussianPositiveInterpretation
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive)) :
    FirstOrderInterpretation environment (.real .positive)
      (gaussianPositiveCode point.value mean.value variance.value) :=
  (FirstOrderInterpretation.ret (e := environment) (o := (.real .all)) point.evidence.pure).bind
    ((FirstOrderInterpretation.ret (o := (.real .all))
        (mean.weaken (.real .all)).evidence.pure).bind
      ((FirstOrderInterpretation.ret (o := (.real .positive))
          ((variance.weaken (.real .all)).weaken (.real .all)).evidence.pure).bind
        (FirstOrderInterpretation.ret (o := (.real .positive)) (value := quotient) rfl)))

/-- The positive code's law is the Dirac at the formula, read at the bound
point, mean and variance. -/
@[trust_claim] theorem gaussianPositiveInterpretation_apply
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive))
    (input : Env base context) :
    (gaussianPositiveInterpretation point mean variance).kernel input =
      Measure.dirac (FirstOrder.real .positive).space
        (quotient.eval base rfl
          (variance.eval input, mean.eval input, point.eval input, input)) := by
  let last := FirstOrderInterpretation.ret
    (e := FirstOrderContext.cons (.real .positive)
      (FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) environment)))
    (o := (.real .positive)) (value := quotient) rfl
  let third :=
    (FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) environment))
        (o := (.real .positive))
        ((variance.weaken (.real .all)).weaken (.real .all)).evidence.pure).bind
      last
  let second :=
    (FirstOrderInterpretation.ret (e := FirstOrderContext.cons (.real .all) environment)
        (o := (.real .all)) (mean.weaken (.real .all)).evidence.pure).bind
      third
  erw [FirstOrderInterpretation.kernel_ret_bind (.real .all) point.evidence.pure _ second,
    FirstOrderInterpretation.kernel_ret_bind (.real .all) (mean.weaken (.real .all)).evidence.pure second third,
    FirstOrderInterpretation.kernel_ret_bind (.real .positive)
      ((variance.weaken (.real .all)).weaken (.real .all)).evidence.pure third last,
    FirstOrderInterpretation.kernel_ret_eval (value := quotient) (o := (.real .positive)) rfl]
  simp only [Exact.Plan.ChurchValue.weaken_value_eval, Exact.Plan.ChurchValue.weaken_eval]
  rfl

/-- The Gaussian density at a point, a mean and a positive variance, read as a
weight with no clamp. -/
@[trust_claim] def gaussianDensityCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) :
    context ⊢ Prob ℝ≥0 :=
  ch% do
    let density ← gaussianPositiveCode point mean variance
    pure (toNNReal density)

@[trust_claim] theorem gaussianDensityInterpretation
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive)) :
    FirstOrderInterpretation environment (.real .nonneg)
      (gaussianDensityCode point.value mean.value variance.value) :=
  (gaussianPositiveInterpretation point mean variance).bind (FirstOrderInterpretation.ret
    (o := (.real .nonneg)) (value := .widen (e := .nonneg) rfl (.var .head)) rfl)

/-- The density code's law is the Dirac at the Gaussian density, at every
input. -/
@[trust_claim] theorem gaussianDensityInterpretation_apply
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive))
    (input : Env base context) :
    (gaussianDensityInterpretation point mean variance).kernel input =
      Measure.dirac (realSpace .nonneg)
        (Gaussian.density (mean.eval input).val (variance.eval input).val
          (point.eval input).val) := by
  let continuation := FirstOrderInterpretation.ret
    (e := FirstOrderContext.cons (.real .positive) environment) (o := (.real .nonneg))
    (value := .widen (e := .nonneg) rfl (.var .head)) rfl
  refine (FirstOrderInterpretation.kernel_bind_point (.real .positive)
      (gaussianDensityInterpretation point mean variance)
      (gaussianPositiveInterpretation point mean variance) continuation
      (gaussianPositiveInterpretation_apply point mean variance input)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval (value := .widen (e := .nonneg) rfl (.var .head))
      (o := (.real .nonneg)) rfl continuation _).trans
    ?_
  simp only [phrase_eval, Var.get]
  exact congrArg (Measure.dirac (realSpace .nonneg)) (quotient_eval _ _ _ input)

/-- The quotient of two Gaussian densities, each at its own point, mean and
variance. Both are positive, so their quotient is too. -/
@[trust_claim] def gaussianRatioCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0)
    (point₀ mean₀ : context ⊢ ℝ) (variance₀ : context ⊢ ℝ>0) : context ⊢ Prob ℝ≥0 :=
  ch% do
    let numerator ← gaussianPositiveCode point mean variance
    let denominator ← gaussianPositiveCode (point₀.weaken (.real .positive))
      (mean₀.weaken (.real .positive)) (variance₀.weaken (.real .positive))
    pure (toNNReal (numerator / denominator))

@[trust_claim] theorem gaussianRatioInterpretation
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive))
    (point₀ mean₀ : Exact.Plan.ChurchValue environment (.real .all))
    (variance₀ : Exact.Plan.ChurchValue environment (.real .positive)) :
    FirstOrderInterpretation environment (.real .nonneg)
      (gaussianRatioCode point.value mean.value variance.value point₀.value mean₀.value
        variance₀.value) :=
  (gaussianPositiveInterpretation point mean variance).bind
    ((gaussianPositiveInterpretation (point₀.weaken (.real .positive))
        (mean₀.weaken (.real .positive)) (variance₀.weaken (.real .positive))).bind
      (FirstOrderInterpretation.ret (o := (.real .nonneg))
        (value := .widen (e := .nonneg) rfl (.div rfl (.var (.tail .head)) (.var .head))) rfl))

/-- A quotient of two positive reals read as a weight is the quotient of their
real readings. -/
private theorem positive_ratio (left right : base.Refined .positive) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
        (BinaryOp.eval base (.div (d := .positive) (e := .positive) rfl) left right) =
      NNReal.ofReal (div left.val right.val) :=
  NNReal.ext (NNReal.toReal_ofReal
    (Probability.Real.Construction.Dedekind.div_positive left.property right.property).1).symm

/-- The ratio code's law is the Dirac at the quotient of the two densities'
real readings, converted once. -/
@[trust_claim] theorem gaussianRatioInterpretation_apply
    (point mean : Exact.Plan.ChurchValue environment (.real .all))
    (variance : Exact.Plan.ChurchValue environment (.real .positive))
    (point₀ mean₀ : Exact.Plan.ChurchValue environment (.real .all))
    (variance₀ : Exact.Plan.ChurchValue environment (.real .positive))
    (input : Env base context) :
    (gaussianRatioInterpretation point mean variance point₀ mean₀ variance₀).kernel input =
      Measure.dirac (realSpace .nonneg)
        (NNReal.ofReal (div
          (Gaussian.density (mean.eval input).val (variance.eval input).val
            (point.eval input).val).toReal
          (Gaussian.density (mean₀.eval input).val (variance₀.eval input).val
            (point₀.eval input).val).toReal)) := by
  let output := FirstOrderInterpretation.ret
    (e := FirstOrderContext.cons (.real .positive)
      (FirstOrderContext.cons (.real .positive) environment))
    (o := (.real .nonneg))
    (value := .widen (e := .nonneg) rfl (.div rfl (.var (.tail .head)) (.var .head))) rfl
  let second := gaussianPositiveInterpretation (point₀.weaken (.real .positive))
    (mean₀.weaken (.real .positive)) (variance₀.weaken (.real .positive))
  refine (FirstOrderInterpretation.kernel_bind_point (.real .positive)
      (gaussianRatioInterpretation point mean variance point₀ mean₀ variance₀)
      (gaussianPositiveInterpretation point mean variance) (second.bind output)
      (gaussianPositiveInterpretation_apply point mean variance input)).trans
    ?_
  refine (Exact.Deterministic.dirac_bind_apply second output
      (gaussianPositiveInterpretation_apply _ _ _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval
      (value := .widen (e := .nonneg) rfl (.div rfl (.var (.tail .head)) (.var .head)))
      (o := (.real .nonneg)) rfl output _).trans
    ?_
  simp only [Exact.Plan.ChurchValue.weaken_eval, phrase_eval, Var.get]
  apply congrArg (Measure.dirac (realSpace .nonneg))
  refine (positive_ratio _ _).trans ?_
  rw [← quotient_eval (variance.eval input) (mean.eval input) (point.eval input) input,
    ← quotient_eval (context := (.real .positive) :: context) (variance₀.eval input)
      (mean₀.eval input) (point₀.eval input)
      (quotient.eval base rfl (variance.eval input, mean.eval input, point.eval input, input),
        input)]
  rfl

/-- A Gaussian density delivered as code, from the values that spell its
point, mean and positive variance over the point and the parameters. The
density only states the realization, so it never reaches compiled code. -/
@[macro_inline, trust_claim] def gaussianDensityRealizer {encode : α → Env base context}
    (point mean : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .all))
    (variance : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .positive))
    {density : α → Carrier → ENNReal}
    (agreement : ∀ parameter value,
      ENNReal.finite (Gaussian.density (mean.eval (⟨value, trivial⟩, encode parameter)).val
          (variance.eval (⟨value, trivial⟩, encode parameter)).val
          (point.eval (⟨value, trivial⟩, encode parameter)).val) = density parameter value) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment (.real .all) encode)
      (fun parameter value => density parameter value.val) :=
  Exact.Deterministic.densityCodeRealizer
    (gaussianDensityCode point.value mean.value variance.value)
    (fun pair =>
      Gaussian.density (mean.eval (Exact.Deterministic.densityEncode encode pair)).val
        (variance.eval (Exact.Deterministic.densityEncode encode pair)).val
        (point.eval (Exact.Deterministic.densityEncode encode pair)).val)
    ⟨gaussianDensityInterpretation point mean variance,
      fun pair =>
        gaussianDensityInterpretation_apply point mean variance
          (Exact.Deterministic.densityEncode encode pair)⟩
    (fun parameter value => agreement parameter value.val)

/-- A quotient of two Gaussian densities delivered as code. -/
@[macro_inline, trust_claim] def gaussianRatioRealizer {encode : α → Env base context}
    (point mean : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .all))
    (variance : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .positive))
    (point₀ mean₀ : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .all))
    (variance₀ : Exact.Plan.ChurchValue (FirstOrderContext.cons (.real .all) environment)
      (.real .positive))
    {density : α → Carrier → ENNReal}
    (agreement : ∀ parameter value,
      ENNReal.finite (NNReal.ofReal (div
          (Gaussian.density (mean.eval (⟨value, trivial⟩, encode parameter)).val
            (variance.eval (⟨value, trivial⟩, encode parameter)).val
            (point.eval (⟨value, trivial⟩, encode parameter)).val).toReal
          (Gaussian.density (mean₀.eval (⟨value, trivial⟩, encode parameter)).val
            (variance₀.eval (⟨value, trivial⟩, encode parameter)).val
            (point₀.eval (⟨value, trivial⟩, encode parameter)).val).toReal)) =
        density parameter value) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment (.real .all) encode)
      (fun parameter value => density parameter value.val) :=
  Exact.Deterministic.densityCodeRealizer
    (gaussianRatioCode point.value mean.value variance.value point₀.value mean₀.value
      variance₀.value)
    (fun pair =>
      NNReal.ofReal (div
        (Gaussian.density (mean.eval (Exact.Deterministic.densityEncode encode pair)).val
          (variance.eval (Exact.Deterministic.densityEncode encode pair)).val
          (point.eval (Exact.Deterministic.densityEncode encode pair)).val).toReal
        (Gaussian.density (mean₀.eval (Exact.Deterministic.densityEncode encode pair)).val
          (variance₀.eval (Exact.Deterministic.densityEncode encode pair)).val
          (point₀.eval (Exact.Deterministic.densityEncode encode pair)).val).toReal))
    ⟨gaussianRatioInterpretation point mean variance point₀ mean₀ variance₀,
      fun pair =>
        gaussianRatioInterpretation_apply point mean variance point₀ mean₀ variance₀
          (Exact.Deterministic.densityEncode encode pair)⟩
    (fun parameter value => agreement parameter value.val)

end RePPL.Inference.Density.Densities.Gaussian
