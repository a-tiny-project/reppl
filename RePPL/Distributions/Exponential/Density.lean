import RePPL.Distributions.Exponential.Law
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Registry
import Trust.Claim

/-! # The exponential density

At a rate the exponential law has density `rate e^(-rate x)` against Lebesgue
measure on positive points, and zero elsewhere: Problib's Gamma density at
shape one (`density_eval`). A model scores an observation with the Church
function `exponentialDensity`.

At a call `exponential argument` the density registers under `@[church]` as a
certificate (`exponentialCallCertificate`) and as Church code
(`exponentialCallRealizer`), both read from `exponential_kernel`. The registry
reads a law only as `⟦i⟧ = K`, so `exponential_call_law` restates the kernel in
that form until the registry reads the law-native one.

The log density `log rate - rate x` is the logarithm of the density on the
support (`exponentialLogDensity_realizes`). It has no registry kind yet, so it
stays a tagged claim.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Exponential

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The exponential density at a rate, read at the point at the head of the
context: `rate e^(-rate x)` at a positive point and zero elsewhere. -/
@[trust_claim] def densityValue (rate : context ⊢ ℝ>0) : (context, ℝ) ⊢ ℝ≥0 :=
  .ite (.realLt (.real 0) (.var .head))
    (.positiveToNNReal (.positiveMul (rate.weaken .real)
      (.expPositive (.realNeg (.realMul (.positiveToReal (rate.weaken .real)) (.var .head))))))
    (.nnrat 0)

/-- The density value at a delivered rate, as a delivered value over the point. -/
@[trust_claim] def density (rate : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .real environment) .nnreal where
  value := densityValue rate.value
  evidence :=
    ⟨_, ValueMeasurable.ite
      (ValueMeasurable.realLt (ValueMeasurable.real _ _) (ValueMeasurable.var _ .head))
      (ValueMeasurable.positiveToNNReal (ValueMeasurable.positiveMul
        (rate.weaken .real).evidence.measurable
        (ValueMeasurable.expPositive (ValueMeasurable.realNeg (ValueMeasurable.realMul
          (ValueMeasurable.positiveToReal (rate.weaken .real).evidence.measurable)
          (ValueMeasurable.var _ .head))))))
      (ValueMeasurable.nnrat _ _)⟩

theorem density_eval (rate : ChurchValue environment .positive) (value : Carrier)
    (input : Env base context) :
    ENNReal.finite ((density rate).eval (value, input)) =
      ENNReal.finite (Problib.Analysis.Gamma.density one (rate.eval input).val value) := by
  have read : (rate.weaken .real).eval (value, input) = rate.eval input :=
    rate.weaken_eval .real value input
  have weakened : ∀ pure, Phrase.eval base (Phrase.weaken Ty.real rate.value) pure (value, input) =
      rate.eval input := fun _ => read
  simp only [density, densityValue, ChurchValue.eval, Phrase.eval, weakened]
  by_cases positive : lt zero value
  · have test : BinaryOp.eval base BinaryOp.realLt (base.realLiteral 0)
        (Var.get base Var.head (value, input)) = true := by
      show Problib.Measure.boolIndicator (fun point => lt point value) (selection.ofRat 0) = true
      simp only [Problib.Measure.boolIndicator, decide_eq_true_eq]
      rw [ofRat_zero]
      exact positive
    simp only [test]
    refine Eq.trans ?_
      (Problib.Analysis.Gamma.density_one (rate.eval input).property.1 positive).symm
    unfold Problib.Analysis.Exponential.weight
    rw [← Problib.Measure.Real.ofReal_mul (rate.eval input).property.1 (Problib.Analysis.exp_positive _).1]
    exact (ENNReal.ofReal_of_nonnegative _).symm
  · have test : BinaryOp.eval base BinaryOp.realLt (base.realLiteral 0)
        (Var.get base Var.head (value, input)) = false := by
      show Problib.Measure.boolIndicator (fun point => lt point value) (selection.ofRat 0) = false
      simp only [Problib.Measure.boolIndicator, decide_eq_false_iff_not]
      rw [ofRat_zero]
      exact positive
    simp only [test]
    rw [Problib.Analysis.Gamma.density_of_nonpositive one _ (not_lt_iff_le.mp positive)]
    exact congrArg ENNReal.finite NNReal.ofRat_zero

/-- The density as a Church function of a rate and a point, which a model
calls to score an observation. -/
@[trust_claim] ch def exponentialDensity (rate : ℝ>0) (x : ℝ) ⊢ ℝ≥0 :=
  if 0 < x then toNNReal (rate * exp (-(toReal rate * x))) else 0

/-- The Church function is the density value at its own rate. -/
theorem exponentialDensity_eq : exponentialDensity = densityValue (.var .head) :=
  rfl

/-- The Church function's value is Problib's Gamma density at shape one. -/
@[trust_claim] theorem exponentialDensity_eval (pure : Pure exponentialDensity) (value : Carrier)
    (rate : base.positive) :
    ENNReal.finite (exponentialDensity.eval base pure (value, rate, ())) =
      ENNReal.finite (Problib.Analysis.Gamma.density one rate.val value) :=
  density_eval (environment := rateEnvironment) ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩
    value (rate, ())

/-! ### At a call -/

/-- The Gamma density at shape one and a call's rate, at every encoded point. -/
noncomputable def exponentialCallDensity (argument : context ⊢ ℝ>0)
    (evidence : ValueEvidence environment .positive argument) (encode : α → Env base context) :
    α → Carrier → ENNReal :=
  fun parameter value => ENNReal.finite (Problib.Analysis.Gamma.density one
    (argument.eval base evidence.pure (encode parameter)).val value)

/-- A call's density is jointly measurable, through its argument's evidence. -/
@[trust_claim] theorem exponentialCallDensity_measurable (argument : context ⊢ ℝ>0)
    (evidence : ValueEvidence environment .positive argument) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source borel)
      (fun pair => exponentialCallDensity argument evidence encode pair.1 pair.2) :=
  ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Problib.Analysis.Gamma.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : α × Carrier =>
      ((one, (argument.eval base evidence.pure (encode pair.1)).val), pair.2))
    Problib.Analysis.Gamma.density_measurable
    (Space.pair_measurable
      (Space.pair_measurable (MeasurableMap.constant _ borel one)
        (MeasurableMap.comp positiveToReal_measurable
          (MeasurableMap.comp (MeasurableMap.comp evidence.measurable measurable)
            (Space.first_measurable source borel))))
      (Space.second_measurable source borel))

/-- The density of `exponential argument` against Lebesgue measure, at every
encoded point. It reads the call's kernel through `exponential_kernel`. -/
@[church, trust_claim]
noncomputable def exponentialCallCertificate {argument : context ⊢ ℝ>0}
    (evidence : ValueEvidence environment .positive argument)
    (interpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (exponential.subst (callSubstitution argument)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source volume) where
  density := exponentialCallDensity argument evidence encode
  density_measurable := exponentialCallDensity_measurable argument evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) volume _
    rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
      exponential_kernel evidence.pure]
    exact Problib.Analysis.Gamma.law_eq_withDensity one_positive
      (argument.eval base evidence.pure (encode parameter)).property

/-- A call's density as Church code: `densityValue` at the call's rate. -/
@[church, macro_inline, trust_claim]
def exponentialCallRealizer {argument : context ⊢ ℝ>0}
    {evidence : ValueEvidence environment .positive argument} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .real encode)
      (exponentialCallDensity argument evidence encode) :=
  densityCodeRealizer (density ⟨argument, evidence⟩).toCode
    (fun pair => (density ⟨argument, evidence⟩).eval (densityEncode encode pair))
    ((density ⟨argument, evidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter value => density_eval ⟨argument, evidence⟩ value (encode parameter))

/-- Registry adapter. `@[church]` reads a law only as `⟦i⟧ = K` today, so this
restates `exponential_kernel` in that form at every interpretation of a call.
It adds no mathematics. The registry's maintainers own its removal, once the
registry reads the law-native form. -/
@[church, trust_claim] theorem exponential_call_law {argument : context ⊢ ℝ>0}
    (evidence : ValueEvidence environment .positive argument)
    (interpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (exponential.subst (callSubstitution argument))) :
    ⟦interpretation⟧ = kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  show interpretation.meaning.kernel input = _
  rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
    exponential_kernel evidence.pure]
  rfl

/-! ### The log density -/

/-- The log density as Church code over a point and a rate, `log rate - rate x`. -/
@[trust_claim] def exponentialLogDensity : Val [.real, .positive] .real :=
  .realSub (.logPositive (.var (.tail .head)))
    (.realMul (.positiveToReal (.var (.tail .head))) (.var .head))

/-- On the support the code is the logarithm of the density. -/
@[trust_claim] theorem exponentialLogDensity_realizes (pure : Pure exponentialLogDensity)
    (rate : base.positive) {value : Carrier} (positive : lt zero value) :
    exponentialLogDensity.eval base pure (value, rate, ()) =
      Problib.Analysis.Logarithm.logIntegral
        (Problib.Analysis.Gamma.density one rate.val value).toReal := by
  rw [Problib.Analysis.Gamma.density_one_toReal rate.property.1 positive,
    Problib.Analysis.Logarithm.log_mul _ _ rate.property (Problib.Analysis.exp_positive _),
    Problib.Analysis.log_exp]
  exact sub_eq_add_neg _ _

end RePPL.Distributions.Exponential
