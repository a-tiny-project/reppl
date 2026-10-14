import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.Semantics.Conditioning
import Problib.Analysis.Gaussian.Density
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Gaussian densities as deterministic Church code.

`gaussianPositiveCode` computes the Gaussian density's formula on the positive
reals, reading the point and the mean from two real values and the variance
from a positive one. The exponential is `expPositive`, the normalizer is
`positiveSqrt` of `2 · π · variance` with `positivePi`, and their quotient is
`positiveDiv`. Every row is total on its carrier, so the formula needs no
clamp. Its law is the Dirac at Problib's `Gaussian.density` at every input.
The density code reads that positive value as a weight through
`positiveToNNReal`. The ratio code divides two of them first.

The native evaluation of exp, π and √ is not proved against the real
functions.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis
open Problib.Inference
open Ch Ch.Semantics

variable {α : Type} {context : Ctx} {environment : FirstOrderContext context}

namespace GaussianCode

/-- The environment after the point, the mean and the variance are bound, the
variance nearest. -/
abbrev bound (environment : FirstOrderContext context) :=
  FirstOrderContext.cons .positive
    (FirstOrderContext.cons .real (FirstOrderContext.cons .real environment))

/-- The positive literal two. -/
def two : PosRat := ⟨2, by decide⟩

/-- `-(point - mean)² ⊘ (2 · variance)`. -/
def exponent : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ :=
  .realNeg (.realDivPositive
    (.realMul (.realSub (.var (.tail (.tail .head))) (.var (.tail .head)))
      (.realSub (.var (.tail (.tail .head))) (.var (.tail .head))))
    (.positiveMul (.positive two) (.var .head)))

/-- `2 · π · variance`. -/
def spread : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ>0 :=
  .positiveMul (.positiveMul (.positive two) .positivePi) (.var .head)

/-- The exponential over the normalizer, `exp exponent / √spread`. -/
def quotient : (context, ℝ, ℝ, ℝ>0) ⊢ ℝ>0 :=
  .positiveDiv (.expPositive exponent) (.positiveSqrt spread)

@[trust_claim] theorem quotient_measurable :
    ValueMeasurable (bound environment) .positive quotient rfl :=
  ValueMeasurable.positiveDiv
    (ValueMeasurable.expPositive (ValueMeasurable.realNeg (ValueMeasurable.realDivPositive
      (ValueMeasurable.realMul
        (ValueMeasurable.realSub (ValueMeasurable.var _ _) (ValueMeasurable.var _ _))
        (ValueMeasurable.realSub (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)))
      (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _) (ValueMeasurable.var _ _)))))
    (ValueMeasurable.positiveSqrt (ValueMeasurable.positiveMul
      (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _) (ValueMeasurable.nullary _ _))
      (ValueMeasurable.var _ _)))

/-- The quotient is the Gaussian density at the bound point, mean and
variance. -/
@[trust_claim] theorem quotient_eval (variance : base.positive) (mean point : Carrier) (input : Env base context) :
    base.positiveToNNReal (quotient.eval base rfl (variance, mean, point, input)) =
      Gaussian.density mean variance.val point := by
  apply NNReal.ext
  rw [Gaussian.density_toReal]
  rfl

end GaussianCode

open GaussianCode

/-- `exp(-(point - mean)² ⊘ (2 · variance)) / √(2 · π · variance)`, read as a
weight. Every row is total on its carrier, so the formula needs no clamp. -/
def gaussianWeight (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) : context ⊢ ℝ≥0 :=
  .positiveToNNReal (.positiveDiv
    (.expPositive (.realNeg (.realDivPositive
      (.realMul (.realSub point mean) (.realSub point mean))
      (.positiveMul (.positive GaussianCode.two) variance))))
    (.positiveSqrt (.positiveMul (.positiveMul (.positive GaussianCode.two) .positivePi)
      variance)))

/-- The Gaussian density at delivered values of the point, the mean and the
variance. -/
def gaussianWeightValue (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) : ChurchValue environment .nnreal :=
  ⟨gaussianWeight point.value mean.value variance.value,
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.positiveDiv
      (ValueMeasurable.expPositive (ValueMeasurable.realNeg (ValueMeasurable.realDivPositive
        (ValueMeasurable.realMul
          (ValueMeasurable.realSub point.evidence.measurable mean.evidence.measurable)
          (ValueMeasurable.realSub point.evidence.measurable mean.evidence.measurable))
        (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _)
          variance.evidence.measurable))))
      (ValueMeasurable.positiveSqrt (ValueMeasurable.positiveMul
        (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _)
          (ValueMeasurable.nullary _ _))
        variance.evidence.measurable)))⟩⟩

/-- The value is Problib's Gaussian density. -/
theorem gaussianWeightValue_eval (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) (input : Env base context) :
    (gaussianWeightValue point mean variance).eval input =
      Gaussian.density (mean.eval input) (variance.eval input).val (point.eval input) :=
  GaussianCode.quotient_eval (variance.eval input) (mean.eval input) (point.eval input) input

/-- The Gaussian density's formula at a point, a mean and a positive variance:
`exp(-(point - mean)² ⊘ (2 · variance)) / √(2 · π · variance)`. -/
@[trust_claim] def gaussianPositiveCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) :
    context ⊢ Prob ℝ>0 :=
  .bind (.ret point) (.bind (.ret (mean.weaken .real))
    (.bind (.ret ((variance.weaken .real).weaken .real)) (.ret quotient)))

@[trust_claim] noncomputable def gaussianPositiveInterpretation (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) :
    Interpretation environment .positive
      (gaussianPositiveCode point.value mean.value variance.value) :=
  (Interpretation.ret _ point.evidence.measurable).bind
    ((Interpretation.ret _ (mean.weaken .real).evidence.measurable).bind
      ((Interpretation.ret _ ((variance.weaken .real).weaken .real).evidence.measurable).bind
        (Interpretation.ret quotient (quotient_measurable (environment := environment)))))

/-- The positive code's law is the Dirac at the formula, read at the bound
point, mean and variance. -/
@[trust_claim] theorem gaussianPositiveInterpretation_apply (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) (input : Env base context) :
    ⟦gaussianPositiveInterpretation point mean variance⟧ input =
      Measure.dirac FirstOrder.positive.space
        (quotient.eval base rfl (variance.eval input, mean.eval input, point.eval input, input)) := by
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (Kernel.deterministic_apply _ (quotient_measurable (environment := environment)) _).trans ?_
  simp only [ChurchValue.weaken_value_eval, ChurchValue.weaken_eval]
  rfl

/-- The Gaussian density at a point, a mean and a positive variance, read as a
weight with no clamp. -/
@[trust_claim] def gaussianDensityCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0) :
    context ⊢ Prob ℝ≥0 :=
  .bind (gaussianPositiveCode point mean variance) (.ret (.positiveToNNReal (.var .head)))

@[trust_claim] noncomputable def gaussianDensityInterpretation (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) :
    Interpretation environment .nnreal
      (gaussianDensityCode point.value mean.value variance.value) :=
  (gaussianPositiveInterpretation point mean variance).bind
    (Interpretation.ret _ (ValueMeasurable.positiveToNNReal (ValueMeasurable.var _ .head)))

/-- The density code's law is the Dirac at the Gaussian density, at every
input. -/
@[trust_claim] theorem gaussianDensityInterpretation_apply (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) (input : Env base context) :
    ⟦gaussianDensityInterpretation point mean variance⟧ input =
      Measure.dirac weightSpace
        (Gaussian.density (mean.eval input) (variance.eval input).val (point.eval input)) :=
  (dirac_bind_apply _ _ (gaussianPositiveInterpretation_apply point mean variance input)).trans
    (congrArg (Measure.dirac weightSpace) (quotient_eval _ _ _ input))

/-- The quotient of two Gaussian densities, each at its own point, mean and
variance. Both are positive, so their quotient is too. -/
@[trust_claim] def gaussianRatioCode (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0)
    (point₀ mean₀ : context ⊢ ℝ) (variance₀ : context ⊢ ℝ>0) :
    context ⊢ Prob ℝ≥0 :=
  .bind (gaussianPositiveCode point mean variance)
    (.bind (gaussianPositiveCode (point₀.weaken .positive) (mean₀.weaken .positive)
        (variance₀.weaken .positive))
      (.ret (.positiveToNNReal (.positiveDiv (.var (.tail .head)) (.var .head)))))

@[trust_claim] noncomputable def gaussianRatioInterpretation (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) (point₀ mean₀ : ChurchValue environment .real)
    (variance₀ : ChurchValue environment .positive) :
    Interpretation environment .nnreal
      (gaussianRatioCode point.value mean.value variance.value point₀.value mean₀.value
        variance₀.value) :=
  (gaussianPositiveInterpretation point mean variance).bind
    ((gaussianPositiveInterpretation (point₀.weaken .positive) (mean₀.weaken .positive)
        (variance₀.weaken .positive)).bind
      (Interpretation.ret _ (ValueMeasurable.positiveToNNReal
        (ValueMeasurable.positiveDiv (ValueMeasurable.var _ _) (ValueMeasurable.var _ .head)))))

/-- A quotient of two positive reals read as a weight is the quotient of their
real readings. -/
private theorem positive_ratio (left right : base.positive) :
    base.positiveToNNReal (base.positiveDiv left right) =
      NNReal.ofReal (div left.val right.val) :=
  NNReal.ext (NNReal.toReal_ofReal (base.positiveDiv left right).property.1).symm

/-- The ratio code's law is the Dirac at the quotient of the two densities'
real readings, converted once. -/
@[trust_claim] theorem gaussianRatioInterpretation_apply (point mean : ChurchValue environment .real)
    (variance : ChurchValue environment .positive) (point₀ mean₀ : ChurchValue environment .real)
    (variance₀ : ChurchValue environment .positive) (input : Env base context) :
    ⟦gaussianRatioInterpretation point mean variance point₀ mean₀ variance₀⟧ input =
      Measure.dirac weightSpace (NNReal.ofReal (div
        (Gaussian.density (mean.eval input) (variance.eval input).val (point.eval input)).toReal
        (Gaussian.density (mean₀.eval input) (variance₀.eval input).val
          (point₀.eval input)).toReal)) := by
  refine (dirac_bind_apply _ _
    (gaussianPositiveInterpretation_apply point mean variance input)).trans ?_
  refine (dirac_bind_apply _ _ (gaussianPositiveInterpretation_apply _ _ _ _)).trans ?_
  refine (Kernel.deterministic_apply _ (ValueMeasurable.positiveToNNReal
    (ValueMeasurable.positiveDiv (ValueMeasurable.var _ _) (ValueMeasurable.var _ .head))) _).trans ?_
  simp only [ChurchValue.weaken_eval]
  apply congrArg (Measure.dirac weightSpace)
  refine (positive_ratio _ _).trans ?_
  rw [← quotient_eval (variance.eval input) (mean.eval input) (point.eval input) input,
    ← quotient_eval (variance₀.eval input) (mean₀.eval input) (point₀.eval input) input]
  rfl

/-- A Gaussian density delivered as code, from the values that spell its
point, mean and positive variance over the point and the parameters. The
density only states the realization, so it never reaches compiled code. -/
@[macro_inline, trust_claim] def gaussianDensityRealizer {encode : α → Env base context}
    (point mean : ChurchValue (FirstOrderContext.cons .real environment) .real)
    (variance : ChurchValue (FirstOrderContext.cons .real environment) .positive)
    {density : α → Carrier → ENNReal}
    (agreement : ∀ parameter value, ENNReal.finite (Gaussian.density
      (mean.eval (value, encode parameter)) (variance.eval (value, encode parameter)).val
      (point.eval (value, encode parameter))) = density parameter value) :
    Realizer (churchDensityCode environment .real encode) density :=
  densityCodeRealizer (gaussianDensityCode point.value mean.value variance.value)
    (fun pair => Gaussian.density (mean.eval (densityEncode encode pair))
      (variance.eval (densityEncode encode pair)).val (point.eval (densityEncode encode pair)))
    ⟨gaussianDensityInterpretation point mean variance, fun pair =>
      gaussianDensityInterpretation_apply point mean variance (densityEncode encode pair)⟩
    agreement

/-- A quotient of two Gaussian densities delivered as code. -/
@[macro_inline, trust_claim] def gaussianRatioRealizer {encode : α → Env base context}
    (point mean : ChurchValue (FirstOrderContext.cons .real environment) .real)
    (variance : ChurchValue (FirstOrderContext.cons .real environment) .positive)
    (point₀ mean₀ : ChurchValue (FirstOrderContext.cons .real environment) .real)
    (variance₀ : ChurchValue (FirstOrderContext.cons .real environment) .positive)
    {density : α → Carrier → ENNReal}
    (agreement : ∀ parameter value, ENNReal.finite (NNReal.ofReal (div
      (Gaussian.density (mean.eval (value, encode parameter))
        (variance.eval (value, encode parameter)).val
        (point.eval (value, encode parameter))).toReal
      (Gaussian.density (mean₀.eval (value, encode parameter))
        (variance₀.eval (value, encode parameter)).val
        (point₀.eval (value, encode parameter))).toReal)) = density parameter value) :
    Realizer (churchDensityCode environment .real encode) density :=
  densityCodeRealizer
    (gaussianRatioCode point.value mean.value variance.value point₀.value mean₀.value
      variance₀.value)
    (fun pair => NNReal.ofReal (div
      (Gaussian.density (mean.eval (densityEncode encode pair))
        (variance.eval (densityEncode encode pair)).val
        (point.eval (densityEncode encode pair))).toReal
      (Gaussian.density (mean₀.eval (densityEncode encode pair))
        (variance₀.eval (densityEncode encode pair)).val
        (point₀.eval (densityEncode encode pair))).toReal))
    ⟨gaussianRatioInterpretation point mean variance point₀ mean₀ variance₀, fun pair =>
      gaussianRatioInterpretation_apply point mean variance point₀ mean₀ variance₀
        (densityEncode encode pair)⟩
    agreement

end RePPL.Ag.Continuous
