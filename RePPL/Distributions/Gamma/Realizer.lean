import RePPL.Distributions.Gamma.Density
import RePPL.Ag.Continuous.Deterministic
import Trust.Claim

/-! # The Gamma density as Church code

A model scores a positive observation `x` under Gamma(`a`, `r`) with its log
density `(a-1) log x + a log r - r x - lgamma a`, which `logDensityValue`
computes through the `lgamma` row. The density is positive on all of `ℝ>0`, so
its code is the exponential of the log density, with no test on the point. Its
value is Problib's Gamma density (`density_eval`).

At a call `gamma shape rate` the code realizes `gammaCallDensity`, the density
`gammaCallCertificate` names, and registers under `@[church]` keyed by that
density (`gammaCallRealizer`). A density request on the call then closes at
runtime arguments. The log density has no registry kind, so it stays a tagged
claim (`gammaLogDensity_realizes`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- `exp L` read as a weight is the nonnegative real whose positive value has
logarithm `L`. Every density code here is built on this step. -/
theorem expWeight_eq {weight : NNReal} {logWeight : Carrier} (positive : lt zero weight.toReal)
    (read : Analysis.Logarithm.logIntegral weight.toReal = logWeight) :
    base.positiveToNNReal (base.expPositive logWeight) = weight :=
  NNReal.ext (by
    show Analysis.exp logWeight = weight.toReal
    rw [← read, Analysis.exp_log _ positive])

/-- The real literal one is one. -/
theorem realLiteral_one : base.realLiteral 1 = one :=
  ofRat_one

/-- `exp L` read as a weight is the extended real `exp L`. -/
theorem finite_expWeight (logWeight : Carrier) :
    ENNReal.finite (base.positiveToNNReal (base.expPositive logWeight)) =
      ENNReal.ofReal (Analysis.exp logWeight) :=
  (ENNReal.ofReal_of_nonnegative (Analysis.exp_positive logWeight).1).symm

/-- On the positive reals the Gamma density is positive. -/
theorem density_toReal_positive {shape rate value : Carrier} (shapePositive : lt zero shape)
    (ratePositive : lt zero rate) (positive : lt zero value) :
    lt zero (NNReal.toReal (Analysis.Gamma.density shape rate value)) := by
  have formula := div_positive (mul_positive (Analysis.rpow_positive ratePositive shape)
    (mul_positive (Analysis.rpow_positive positive (sub shape one))
      (Analysis.exp_positive (neg (mul rate value))))) (Analysis.gamma_positive shapePositive)
  rw [Analysis.Gamma.density_of_positive shape rate positive, NNReal.toReal_ofReal formula.1]
  exact formula

section Code

variable {context : Ctx}

/-- The log density at a shape and rate, read at the point at the head of the
context: `(a-1) log x + a log r - r x - lgamma a`. -/
@[trust_claim] def logDensityValue (shape rate : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ :=
  .realSub
    (.realSub
      (.realAdd
        (.realMul (.realSub (.positiveToReal (shape.weaken .positive)) (.real 1))
          (.logPositive (.var .head)))
        (.realMul (.positiveToReal (shape.weaken .positive))
          (.logPositive (rate.weaken .positive))))
      (.realMul (.positiveToReal (rate.weaken .positive)) (.positiveToReal (.var .head))))
    (.lgamma (shape.weaken .positive))

/-- The density at a shape and rate, as the exponential of the log density. -/
@[trust_claim] def densityValue (shape rate : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ≥0 :=
  .positiveToNNReal (.expPositive (logDensityValue shape rate))

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The log density's code is measurable where its shape and rate are. -/
theorem logDensityValue_measurable (shape rate : ChurchValue environment .positive) :
    ∃ pure, ValueMeasurable (FirstOrderContext.cons .positive environment) .real
      (logDensityValue shape.value rate.value) pure :=
  have shapeRead : ValueMeasurable (FirstOrderContext.cons .positive environment) .positive
      (shape.value.weaken .positive) (shape.weaken .positive).evidence.pure :=
    (shape.weaken .positive).evidence.measurable
  have rateRead : ValueMeasurable (FirstOrderContext.cons .positive environment) .positive
      (rate.value.weaken .positive) (rate.weaken .positive).evidence.pure :=
    (rate.weaken .positive).evidence.measurable
  ⟨_, ValueMeasurable.realSub
    (ValueMeasurable.realSub
      (ValueMeasurable.realAdd
        (ValueMeasurable.realMul
          (ValueMeasurable.realSub (ValueMeasurable.positiveToReal shapeRead)
            (ValueMeasurable.real _ _))
          (ValueMeasurable.logPositive (ValueMeasurable.var _ .head)))
        (ValueMeasurable.realMul (ValueMeasurable.positiveToReal shapeRead)
          (ValueMeasurable.logPositive rateRead)))
      (ValueMeasurable.realMul (ValueMeasurable.positiveToReal rateRead)
        (ValueMeasurable.positiveToReal (ValueMeasurable.var _ .head))))
    (ValueMeasurable.lgamma shapeRead)⟩

/-- The density at a delivered shape and rate, as a delivered value over the
point. -/
@[trust_claim] def density (shape rate : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .positive environment) .nnreal where
  value := densityValue shape.value rate.value
  evidence :=
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.expPositive
      (logDensityValue_measurable shape rate).choose_spec)⟩

/-- The log density's code is the logarithm of Problib's Gamma density. -/
@[trust_claim] theorem logDensityValue_eval (shape rate : ChurchValue environment .positive)
    (pure : Pure (logDensityValue shape.value rate.value)) (point : base.positive)
    (input : Env base context) :
    (logDensityValue shape.value rate.value).eval base pure (point, input) =
      Analysis.Logarithm.logIntegral (NNReal.toReal
        (Analysis.Gamma.density (shape.eval input).val (rate.eval input).val point.val)) := by
  have shapeRead : ∀ pure, Phrase.eval base (Phrase.weaken Ty.positive shape.value) pure
      (point, input) = shape.eval input := fun _ => shape.weaken_eval .positive point input
  have rateRead : ∀ pure, Phrase.eval base (Phrase.weaken Ty.positive rate.value) pure
      (point, input) = rate.eval input := fun _ => rate.weaken_eval .positive point input
  rw [logDensity_eq (shape.eval input).property (rate.eval input).property point.property]
  simp only [logDensityValue, Phrase.eval, shapeRead, rateRead, realLiteral_one]
  rfl

/-- The density's code is Problib's Gamma density. -/
theorem density_eval (shape rate : ChurchValue environment .positive) (point : base.positive)
    (input : Env base context) :
    (density shape rate).eval (point, input) =
      Analysis.Gamma.density (shape.eval input).val (rate.eval input).val point.val :=
  expWeight_eq
    (density_toReal_positive (shape.eval input).property (rate.eval input).property point.property)
    (logDensityValue_eval shape rate _ point input).symm

/-- A call's density as Church code: `densityValue` at the call's shape and
rate. -/
@[church, macro_inline, trust_claim]
def gammaCallRealizer {shape rate : context ⊢ ℝ>0}
    {shapeEvidence : ValueEvidence environment .positive shape}
    {rateEvidence : ValueEvidence environment .positive rate} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .positive encode)
      (gammaCallDensity shape rate shapeEvidence rateEvidence encode) :=
  densityCodeRealizer (density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).toCode
    (fun pair => (density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).eval (densityEncode encode pair))
    ((density ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point => congrArg ENNReal.finite
      (density_eval ⟨shape, shapeEvidence⟩ ⟨rate, rateEvidence⟩ point (encode parameter)))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point, a rate and a shape, the order
a call `gamma shape rate` binds them in. -/
@[trust_claim] def gammaLogDensity : Val [.positive, .positive, .positive] .real :=
  logDensityValue (.var (.tail .head)) (.var .head)

/-- The code is the logarithm of the Gamma density at every positive point. -/
@[trust_claim] theorem gammaLogDensity_realizes (pure : Pure gammaLogDensity)
    (point rate shape : base.positive) :
    gammaLogDensity.eval base pure (point, rate, shape, ()) =
      Analysis.Logarithm.logIntegral
        (NNReal.toReal (Analysis.Gamma.density shape.val rate.val point.val)) :=
  logDensityValue_eval (environment := gammaEnvironment)
    ⟨.var (.tail .head), ⟨rfl, ValueMeasurable.var _ _⟩⟩ ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩
    pure point (rate, shape, ())

end RePPL.Distributions.Gamma
