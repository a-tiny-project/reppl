module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Exponential.Law
public import RePPL.Inference.Density.Distributions.GammaRealizer
public import RePPL.Inference.Density.Request
public import RePPL.Inference.Exact.Deterministic
import RePPL.Inference.Density.Registry
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The exponential density

At a rate the exponential law has density `rate e^(-rate x)` against Lebesgue
measure on positive points, and zero elsewhere: Probability's Gamma density at
shape one (`density_eval`). A model scores an observation with the Church
function `exponentialDensity`.

At a call `exponential argument` the density registers under `@[church]` as a
certificate (`exponentialCallCertificate`), as Church code
(`exponentialCallRealizer`) and as a Church value
(`exponentialCallValueRealizer`), all read from `exponential_kernel`. The call's
kernel equation (`exponential_call_law`) holds at every law reading of the call.
The certificate reads the same law kernel at every first-order reading.

The log density `log rate - rate x` is the logarithm of the density on the
support (`exponentialLogDensity_realizes`). It has no registry kind yet, so it
stays a tagged claim.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Exponential

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

-- Calls obtain the canonical source's safety beside its density rules.
attribute [church] RePPL.Distributions.Exponential.Law.exponential_safe

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The exponential density at a rate, read at the point at the head of the
context: `rate e^(-rate x)` at a positive point and zero elsewhere. -/
@[trust_claim] def densityValue (rate : context ⊢ ℝ>0) : (context, ℝ) ⊢ ℝ≥0 :=
  ch% point ⊢
    if 0 < point then toNNReal (rate * exp (-(toReal rate * point))) else 0

/-- The density value at a delivered rate, as a delivered value over the point. -/
@[trust_claim] def density (rate : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons (.real .all) environment) (.real .nonneg) where
  value := densityValue rate.value
  evidence :=
    ⟨_,
      ValueMeasurable.ite
        (ValueMeasurable.binary (.lt .all) (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
          (ValueMeasurable.var _ .head))
        (ValueMeasurable.unary (.widen rfl)
          (ValueMeasurable.binary (.mul rfl) (rate.weaken (.real .all)).evidence.measurable
            (ValueMeasurable.unary .exp
              (ValueMeasurable.unary .neg
                (ValueMeasurable.binary (.mul rfl)
                  (ValueMeasurable.unary (.widen (e := .all) rfl)
                    (rate.weaken (.real .all)).evidence.measurable)
                  (ValueMeasurable.var _ .head))))))
        (ValueMeasurable.literal _ (.real .nonneg) ⟨0, rfl⟩)⟩

theorem density_eval (rate : ChurchValue environment (.real .positive)) (value : base.Refined .all)
    (input : Env base context) :
    ENNReal.finite ((density rate).eval (value, input)) =
      ENNReal.finite (Probability.Analysis.Gamma.density one (rate.eval input).val value.val) := by
  have read : (rate.weaken (.real .all)).eval (value, input) = rate.eval input :=
    rate.weaken_eval (.real .all) value input
  have weakened : ∀ pure,
      Phrase.eval base (Phrase.weaken (Ty.real .all) rate.value) pure
          ((value, input) : Env base (.real .all :: context)) = rate.eval input := fun _ => read
  simp only [density, densityValue, ChurchValue.eval, phrase_eval, weakened, LiteralForm.denote]
  by_cases positive : lt zero value.val
  · have test : base.lt (base.rat 0)
          (Var.get base Var.head ((value, input) : Env base (.real .all :: context))).val =
        true := by
      show Probability.Measure.boolIndicator (fun point => lt point value.val) (selection.ofRat 0) =
        true
      simp only [Probability.Measure.boolIndicator, decide_eq_true_eq]
      rw [ofRat_zero]
      exact positive
    simp only [test]
    refine Eq.trans ?_
      (Probability.Analysis.Gamma.density_one (rate.eval input).property.1 positive).symm
    unfold Probability.Analysis.Exponential.weight
    rw [← Probability.Measure.Real.ofReal_mul (rate.eval input).property.1
        (Probability.Analysis.exp_positive _).1]
    exact (ENNReal.ofReal_of_nonnegative _).symm
  · have test : base.lt (base.rat 0)
          (Var.get base Var.head ((value, input) : Env base (.real .all :: context))).val =
        false := by
      show Probability.Measure.boolIndicator (fun point => lt point value.val) (selection.ofRat 0) =
        false
      simp only [Probability.Measure.boolIndicator, decide_eq_false_iff_not]
      rw [ofRat_zero]
      exact positive
    simp only [test]
    rw [Probability.Analysis.Gamma.density_of_nonpositive one _ (not_lt_iff_le.mp positive)]
    exact congrArg ENNReal.finite NNReal.ofRat_zero

/-- The density as a Church function of a rate and a point, which a model
calls to score an observation. -/
@[trust_claim] ch def exponentialDensity (rate : ℝ>0) (x : ℝ) ⊢ ℝ≥0 :=
  if 0 < x then toNNReal (rate * exp (-(toReal rate * x))) else 0

/-- The Church function's value is Probability's Gamma density at shape one. -/
@[trust_claim] theorem exponentialDensity_eval (pure : Pure exponentialDensity)
    (value : base.Refined .all) (rate : base.Refined .positive) :
    ENNReal.finite (exponentialDensity.eval base pure (value, rate, ())) =
      ENNReal.finite (Probability.Analysis.Gamma.density one rate.val value.val) :=
  (density_eval (environment := RePPL.Distributions.Exponential.Law.rateEnvironment) ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩
      value (rate, ())).trans
    (by simp only [ChurchValue.eval, phrase_eval, Var.get])

/-- The exponential family's density at every rate. -/
@[trust_claim] noncomputable def densityCertificate :
    Kernel.RadonNikodymDerivative RePPL.Distributions.Exponential.Code.kernel
      (Kernel.const (FirstOrder.real .positive).space Carrier.Stock.Real.real.measure) where
  density := fun rate value =>
    ENNReal.finite (Probability.Analysis.Gamma.density one rate.val value.val)
  density_measurable := ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Probability.Analysis.Gamma.density triple.1.1 triple.1.2 triple.2))
    (before := fun pair : base.Refined .positive × base.Refined .all =>
      ((one, pair.1.val), pair.2.val))
    Probability.Analysis.Gamma.density_measurable
    (Space.pair_measurable (MeasurableMap.comp RePPL.Distributions.Exponential.Code.rate_measurable (Space.first_measurable _ _))
      (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _)))
  reconstruct rate := by
    show (Probability.Analysis.Gamma.law one rate.val).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable = Carrier.Stock.Real.real.measure.withDensity _
    rw [Probability.Analysis.Gamma.law_eq_withDensity one_positive rate.property]
    change (volume.withDensity _).map Carrier.Stock.Real.realEquivalence.inverse
      Carrier.Stock.Real.realEquivalence.inverse_measurable = _
    rw [← Measure.comap_equivalence,
      RePPL.Inference.Density.Distributions.Gamma.comap_withDensity volume _
        (Probability.Analysis.Gamma.density_measurable_slice one rate.val)]
    rfl

/-! ### At a call -/

/-- The Gamma density at shape one and a call's rate, at every encoded point. -/
noncomputable def exponentialCallDensity (argument : context ⊢ ℝ>0)
    (evidence : ValueEvidence environment (.real .positive) argument)
    (encode : α → Env base context) : α → base.Refined .all → ENNReal :=
  fun parameter value =>
    ENNReal.finite (Probability.Analysis.Gamma.density one
      (argument.eval base evidence.pure (encode parameter)).val value.val)

/-- The kernel of a call `exponential argument` at every law reading: the
exponential kernel precomposed with the argument's value. -/
@[church, trust_claim] theorem exponential_call_law {argument : context ⊢ ℝ>0}
    (evidence : ValueEvidence environment (.real .positive) argument)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ))
      (ch% RePPL.Distributions.Exponential.Code.exponential argument : Code context .prob (.real .all))) :
    interpretation.kernel = RePPL.Distributions.Exponential.Code.kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  exact (RePPL.Distributions.Exponential.Law.exponential_kernel (context := context) (environment := environment)
      (argument := argument) evidence.pure
      (Meaning.Safe.of_pure (phrase := argument) evidence.pure Probability.Measure.Set.univ)
      interpretation input).trans
    rfl

/-- The density of `exponential argument` against Lebesgue measure, at every
encoded point: the family's certificate at the call's rate. -/
@[church, trust_claim]
noncomputable def exponentialCallCertificate {argument : context ⊢ ℝ>0}
    (evidence : ValueEvidence environment (.real .positive) argument)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ))
      (ch% RePPL.Distributions.Exponential.Code.exponential argument : Code context .prob (.real .all)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source Carrier.Stock.Real.real.measure) where
  density := exponentialCallDensity argument evidence encode
  density_measurable :=
    (densityCertificate.precomp _
      (MeasurableMap.comp evidence.measurable measurable)).density_measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter))
      Carrier.Stock.Real.real.measure _
    rw [exponential_call_law evidence]
    exact densityCertificate.reconstruct _

/-- A call's density as Church code: `densityValue` at the call's rate. -/
@[church, macro_inline, trust_claim]
def exponentialCallRealizer {argument : context ⊢ ℝ>0}
    {evidence : ValueEvidence environment (.real .positive) argument}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .all) encode)
      (exponentialCallDensity argument evidence encode) :=
  densityCodeRealizer (density ⟨argument, evidence⟩).toCode
    (fun pair => (density ⟨argument, evidence⟩).eval (densityEncode encode pair))
    ((density ⟨argument, evidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter value => density_eval ⟨argument, evidence⟩ value (encode parameter))

/-- A call's density as a Church value: `densityValue` at the call's rate. -/
@[church, macro_inline, trust_claim]
def exponentialCallValueRealizer {argument : context ⊢ ℝ>0}
    {evidence : ValueEvidence environment (.real .positive) argument}
    {encode : α → Env base context} :
    Realizer (churchDensityFamily environment (.real .all) encode)
      (exponentialCallDensity argument evidence encode) where
  exhibit := density ⟨argument, evidence⟩
  realization parameter value := density_eval ⟨argument, evidence⟩ value (encode parameter)

/-! ### The log density -/

/-- The log density as Church code over a point and a rate, `log rate - rate x`. -/
@[trust_claim] def exponentialLogDensity : Val [.real .all, .real .positive] (.real .all) :=
  ch% rate, point ⊢ log rate - toReal rate * point

/-- On the support the code is the logarithm of the density. -/
@[trust_claim] theorem exponentialLogDensity_realizes (pure : Pure exponentialLogDensity)
    (rate : base.Refined .positive) {value : base.Refined .all} (positive : lt zero value.val) :
    (exponentialLogDensity.eval base pure (value, rate, ())).val =
      Probability.Analysis.Logarithm.logIntegral
        (Probability.Analysis.Gamma.density one rate.val value.val).toReal := by
  rw [Probability.Analysis.Gamma.density_one_toReal rate.property.1 positive,
    Probability.Analysis.Logarithm.log_mul _ _ rate.property (Probability.Analysis.exp_positive _),
    Probability.Analysis.log_exp]
  simp only [exponentialLogDensity, phrase_eval, Var.get]
  exact sub_eq_add_neg _ _

end RePPL.Inference.Density.Distributions.Exponential

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
