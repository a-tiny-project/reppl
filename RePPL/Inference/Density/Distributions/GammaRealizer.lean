module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Density.Distributions.Gamma
public import RePPL.Inference.Exact.Deterministic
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

/-! # The Gamma density as Church code

A model scores a positive observation `x` under Gamma(`a`, `r`) with its log
density `(a-1) log x + a log r - r x - lgamma a`, which `logDensityValue`
computes through the `lgamma` row. The density is positive on all of `ℝ>0`, so
its code is the exponential of the log density, with no test on the point. Its
value is Probability's Gamma density (`density_eval`).

At a call `gamma shape rate` the code realizes `gammaCallDensity`, the density
`gammaCallCertificate` names, and registers under `@[church]` keyed by that
density (`gammaCallRealizer`). A density request on the call then closes at
runtime arguments. The log density has no registry kind, so it stays a tagged
claim (`gammaLogDensity_realizes`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.GammaRealizer

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- `exp L` read as a weight is the nonnegative real whose positive value has
logarithm `L`. Every density code here is built on this step. -/
theorem expWeight_eq {weight : NNReal} {logWeight : Carrier} (positive : lt zero weight.toReal)
    (read : Analysis.Logarithm.logIntegral weight.toReal = logWeight) :
    UnaryOp.eval base (.widen (d := .positive) (e := .nonneg) rfl)
        (UnaryOp.eval base .exp ⟨logWeight, True.intro⟩) = weight := NNReal.ext (by
  show Analysis.exp logWeight = weight.toReal
  rw [← read, Analysis.exp_log _ positive])

/-- The real literal one is one. -/
theorem realLiteral_one : base.rat 1 = one := ofRat_one

/-- `exp L` read as a weight is the extended real `exp L`. -/
theorem finite_expWeight (logWeight : Carrier) :
    ENNReal.finite (UnaryOp.eval base (.widen (d := .positive) (e := .nonneg) rfl)
        (UnaryOp.eval base .exp ⟨logWeight, True.intro⟩)) =
      ENNReal.ofReal (Analysis.exp logWeight) :=
  (ENNReal.ofReal_of_nonnegative (Analysis.exp_positive logWeight).1).symm

/-- On the positive reals the Gamma density is positive. -/
theorem density_toReal_positive {shape rate value : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) (positive : lt zero value) :
    lt zero (NNReal.toReal (Analysis.Gamma.density shape rate value)) := by
  have formula := div_positive
    (mul_positive (Analysis.rpow_positive ratePositive shape)
      (mul_positive (Analysis.rpow_positive positive (sub shape one))
        (Analysis.exp_positive (neg (mul rate value)))))
    (Analysis.gamma_positive shapePositive)
  rw [Analysis.Gamma.density_of_positive shape rate positive, NNReal.toReal_ofReal formula.1]
  exact formula

section Code

variable {context : Ctx}

/-- The log density at a shape and rate, read at the point at the head of the
context: `(a-1) log x + a log r - r x - lgamma a`. -/
@[trust_claim] def logDensityValue (shape rate : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ :=
  ch% point ⊢
    ((toReal shape - 1) * log point + toReal shape * log rate -
      toReal rate * toReal point) - lgamma shape

/-- The density at a shape and rate, as the exponential of the log density. -/
@[trust_claim] def densityValue (shape rate : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ≥0 :=
  ch% toNNReal (exp (logDensityValue shape rate) : ℝ>0)

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The log density's code is measurable where its shape and rate are. -/
theorem logDensityValue_measurable (shape rate : ChurchValue environment (.real .positive)) :
    ∃ pure,
      ValueMeasurable (FirstOrderContext.cons (.real .positive) environment) (.real .all)
        (logDensityValue shape.value rate.value) pure :=
  have shapeRead : ValueMeasurable (FirstOrderContext.cons (.real .positive) environment)
      (.real .positive) (shape.value.weaken (.real .positive))
      (shape.weaken (.real .positive)).evidence.pure :=
    (shape.weaken (.real .positive)).evidence.measurable
  have rateRead : ValueMeasurable (FirstOrderContext.cons (.real .positive) environment)
      (.real .positive) (rate.value.weaken (.real .positive))
      (rate.weaken (.real .positive)).evidence.pure :=
    (rate.weaken (.real .positive)).evidence.measurable
  ⟨_,
    ValueMeasurable.binary .sub
      (ValueMeasurable.binary .sub
        (ValueMeasurable.binary (.add rfl)
          (ValueMeasurable.binary (.mul rfl)
            (ValueMeasurable.binary .sub (ValueMeasurable.unary (.widen (e := .all) rfl) shapeRead)
              (ValueMeasurable.literal _ (.real .all) ⟨1, rfl⟩))
            (ValueMeasurable.unary .log (ValueMeasurable.var _ .head)))
          (ValueMeasurable.binary (.mul rfl)
            (ValueMeasurable.unary (.widen (e := .all) rfl) shapeRead)
            (ValueMeasurable.unary .log rateRead)))
        (ValueMeasurable.binary (.mul rfl) (ValueMeasurable.unary (.widen (e := .all) rfl) rateRead)
          (ValueMeasurable.unary (.widen (e := .all) rfl) (ValueMeasurable.var _ .head))))
      (ValueMeasurable.unary .lgamma shapeRead)⟩

/-- The density at a delivered shape and rate, as a delivered value over the
point. -/
@[trust_claim] def density (shape rate : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons (.real .positive) environment) (.real .nonneg) where
  value := densityValue shape.value rate.value
  evidence :=
    ⟨_,
      ValueMeasurable.unary (.widen rfl)
        (ValueMeasurable.unary .exp (logDensityValue_measurable shape rate).choose_spec)⟩

/-- The log density's code is the logarithm of Probability's Gamma density. -/
@[trust_claim] theorem logDensityValue_eval (shape rate : ChurchValue environment (.real .positive))
    (pure : Pure (logDensityValue shape.value rate.value)) (point : base.Refined .positive)
    (input : Env base context) :
    ((logDensityValue shape.value rate.value).eval base pure (point, input)).val =
      Analysis.Logarithm.logIntegral (NNReal.toReal
        (Analysis.Gamma.density (shape.eval input).val (rate.eval input).val point.val)) := by
  have shapeRead : ∀ pure,
      Phrase.eval base (Phrase.weaken (Ty.real .positive) shape.value) pure (point, input) =
        shape.eval input := fun _ => shape.weaken_eval (.real .positive) point input
  have rateRead : ∀ pure,
      Phrase.eval base (Phrase.weaken (Ty.real .positive) rate.value) pure (point, input) =
        rate.eval input := fun _ => rate.weaken_eval (.real .positive) point input
  rw [RePPL.Inference.Density.Distributions.Gamma.logDensity_eq (shape.eval input).property (rate.eval input).property point.property]
  simp only [logDensityValue, phrase_eval, shapeRead, rateRead, LiteralForm.denote, realLiteral_one]
  rfl

/-- The density's code is Probability's Gamma density. -/
theorem density_eval (shape rate : ChurchValue environment (.real .positive))
    (point : base.Refined .positive) (input : Env base context) :
    (density shape rate).eval (point, input) =
      Analysis.Gamma.density (shape.eval input).val (rate.eval input).val point.val := by
  show Phrase.eval base (densityValue shape.value rate.value) _ (point, input) = _
  simp only [densityValue, phrase_eval]
  exact expWeight_eq
    (density_toReal_positive (shape.eval input).property (rate.eval input).property point.property)
    (logDensityValue_eval shape rate _ point input).symm

/-- A call's density as Church code: `densityValue` at the call's shape and
rate. -/
@[church, macro_inline, trust_claim]
def gammaCallRealizer {shape rate : context ⊢ ℝ>0}
    {shapeEvidence : ValueEvidence environment (.real .positive) shape}
    {rateEvidence : ValueEvidence environment (.real .positive) rate}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .positive) encode)
      (RePPL.Inference.Density.Distributions.Gamma.gammaCallDensity shape rate shapeEvidence rateEvidence encode) :=
  densityCodeRealizer (density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).toCode
    (fun pair =>
      (density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).eval (densityEncode encode pair))
    ((density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point =>
      congrArg ENNReal.finite
        (density_eval ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩ point (encode parameter)))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point, a rate and a shape, the order
a call `gamma shape rate` binds them in. -/
@[trust_claim] def gammaLogDensity :
    Val [.real .positive, .real .positive, .real .positive] (.real .all) :=
  logDensityValue (ch% shape, rate ⊢ shape) (ch% shape, rate ⊢ rate)

/-- The code is the logarithm of the Gamma density at every positive point. -/
@[trust_claim] theorem gammaLogDensity_realizes (pure : Pure gammaLogDensity)
    (point rate shape : base.Refined .positive) :
    (gammaLogDensity.eval base pure (point, rate, shape, ())).val =
      Analysis.Logarithm.logIntegral
        (NNReal.toReal (Analysis.Gamma.density shape.val rate.val point.val)) :=
  (logDensityValue_eval (environment := RePPL.Distributions.Gamma.Code.gammaEnvironment)
      ⟨.var (.tail .head), ⟨rfl, ValueMeasurable.var _ _⟩⟩
      ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩ pure point (rate, shape, ())).trans
    (by simp only [ChurchValue.eval, phrase_eval, Var.get])

end RePPL.Inference.Density.Distributions.GammaRealizer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
