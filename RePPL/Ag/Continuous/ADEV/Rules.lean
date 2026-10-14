import RePPL.Ag.Continuous.ADEV.Code
import RePPL.Ag.Continuous.ADEV.Readout
import Problib.Inference.Derivative.Continuous.Interchange
import Problib.Analysis.Exponential.Derivative
import Problib.Analysis.Logarithm.Derivative
import Problib.Analysis.Real.Composition
import RePPL.Ag.Continuous.Tools
import RePPL.Ch.Semantics.Slope
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The relation of the continuous ADEV fold and its rules.

A generated program is sound for its source against a loss. A loss reads a
real from each result in each environment, and its dual reads a jet from each
dual result in each dual environment. The loss is related: along related curves
of environments and results, its value curve is related to its dual jet. The
generated program is sound when, at every dual environment related to a curve
of source environments, its law estimates two readouts of the weighted loss.
The primal readout's mean is the source's expectation of the loss at step zero,
and the tangent readout's mean is that expectation's derivative. The source's
expectation is certified only near zero, where the curve stays.

The relation is the forward-mode logical relation of ADEV instantiated top
down. A site's premises are stated against the loss its continuation induces.
The root loss is the identity on reals. A bind hands its source the loss whose
value is the continuation's expectation and whose dual is the mean of the
continuation's generated readouts. That loss is related exactly because the
continuation is sound at every related curve, which is why `Sound` quantifies
over curves. A normalization divides by a mass jet that its rule requires to be
the source's exact mass and derivative, so the quotient rule acts on
deterministic coefficients.

Each rule is a specialization of Problib's interchange theorem. A site with a
fixed law (a return, a score, a library call) is its exact case through
`Sound.atom_estimates`: the point mass carries the objective's jet. A uniform
draw is its Leibniz case. The premise is domination of the loss's difference
quotients, each draw's derivative comes from the loss relation, and the
expectation's derivative is derived rather than assumed.

Estimates and jets are Problib's `Inference.Derivative.Continuous` contract. Signed
integrals are relational there, so `signedIntegral` gives the function the bind
rule's loss needs. It agrees with every certified integral and is measurable in
a kernel's input.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.AC
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics
open Problib.Inference.Derivative.Continuous (Estimates)

/-! ### Signed integrals as functions -/

section SignedIntegral

variable {α β : Type} {space : Space α} {target : Space β}

/-- The signed integral as the difference of its two part integrals. Where the
integrand is not integrable the value carries no meaning, and every statement
below reads it only where a certified integral exists. -/
noncomputable def signedIntegral (measure : Measure space) (integrand : α → selection.Carrier) :
    selection.Carrier :=
  sub (ENNReal.toReal (lintegral measure fun point => ENNReal.ofReal (integrand point)))
    (ENNReal.toReal (lintegral measure fun point => ENNReal.ofReal (neg (integrand point))))

/-- The function agrees with every certified integral of a measurable integrand. -/
@[trust_claim] theorem signedIntegral_eq {measure : Measure space} {integrand : α → selection.Carrier}
    {value : selection.Carrier} (measurable : MeasurableMap space borel integrand)
    (integral : HasRealIntegral measure integrand value) :
    signedIntegral measure integrand = value := by
  obtain ⟨parts, same⟩ := integral
  let canonical := IntegralParts.ofSizeFinite measurable parts.lintegral_abs_finite
  change sub (ENNReal.toReal (lintegral measure fun point =>
      ENNReal.finite (canonical.positive point)))
    (ENNReal.toReal (lintegral measure fun point =>
      ENNReal.finite (canonical.negative point))) = value
  rw [canonical.positive_integral, canonical.negative_integral]
  exact (canonical.unique parts).trans same

/-- A kernel's signed integral of a measurable integrand is measurable in the
kernel's input. -/
theorem signedIntegral_measurable (kernel : Kernel space target)
    {integrand : β → selection.Carrier} (measurable : MeasurableMap target borel integrand) :
    MeasurableMap space borel fun input => signedIntegral (kernel input) integrand :=
  measurable_sub
    (MeasurableMap.comp toReal_measurable
      (kernel.lintegral_measurable
        (ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable measurable)).measurableMap)
    (MeasurableMap.comp toReal_measurable
      (kernel.lintegral_measurable
        (ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
          (MeasurableMap.comp neg_measurable measurable))).measurableMap)

end SignedIntegral

variable {side : Side}

/-! ### Losses and the relation -/

/-- A premise that holds at every dual environment related to a curve that
stays in the domain near zero. -/
def AlongRelated (context : Ctx) (domain : Env base context → Prop)
    (property : (selection.Carrier → Env base context) → Env base (dualCtx context) → Prop)
    (side : Side := .two) :
    Prop :=
  ∀ (curve : selection.Carrier → Env base context) (dualInput : Env base (dualCtx context)),
    EnvRelated side context curve dualInput → NearZeroOn side (fun step => domain (curve step)) →
      property curve dualInput

/-- The data of a loss on the results of code at a context: a measurable real
reading of each result in each environment, a measurable jet reading of each
dual result in each dual environment, and the domain of environments it is asked
about. A fold builds this data from syntax and from its children's nodes, and
proves the relation below separately. -/
@[trust_claim] structure LossData (context : Ctx) {ty : Ty} (result : FirstOrder ty) : Type where
  value : Env base context → ty.denote base → selection.Carrier
  dual : Env base (dualCtx context) → (dualTy ty).denote base →
    selection.Carrier × selection.Carrier
  value_measurable : ∀ input, MeasurableMap result.space borel (value input)
  dual_measurable : ∀ input,
    MeasurableMap (dual_firstOrder result).space jetFirstOrder.space (dual input)
  domain : Env base context → Prop

/-- The dual reads the value's jets along curves related at the selected side
that stay in the domain near zero on that side. -/
@[trust_claim] def LossData.Related {context : Ctx} {ty : Ty} {result : FirstOrder ty}
    (data : LossData context result) (side : Side := .two) : Prop :=
  AlongRelated (side := side) context data.domain fun curve dualInput =>
    ∀ (outcome : selection.Carrier → ty.denote base) (dualOutcome : (dualTy ty).denote base),
      ADEV.Related side ty outcome dualOutcome →
        ADEV.Related side .real (fun step => data.value (curve step) (outcome step))
          (data.dual dualInput dualOutcome)

/-- A loss on the results of code at a context: a measurable real reading of
each result in each environment, a measurable jet reading of each dual result
in each dual environment, the domain of environments it is asked about, and the
relation between the two along related curves that stay in the domain near
zero. The domain rides with the loss because the fold hands a loss down to
every node, and a node's soundness is asked only where its loss's domain holds
near the curve's origin. -/
structure Loss (context : Ctx) {ty : Ty} (result : FirstOrder ty) (side : Side := .two) : Type
    extends LossData context result where
  related : AlongRelated (side := side) context domain fun curve dualInput =>
    ∀ (outcome : selection.Carrier → ty.denote base) (dualOutcome : (dualTy ty).denote base),
      Related side ty outcome dualOutcome →
        Related side (ty% ℝ) (fun step => value (curve step) (outcome step))
          (dual dualInput dualOutcome)

namespace LossData

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- The weighted primal: the loss's value jet times the weight's value. -/
noncomputable def primalReadout (loss : LossData context result) (dualInput : Env base (dualCtx context))
    (outcome : (dualTy ty).denote base × (selection.Carrier × selection.Carrier)) :
    selection.Carrier :=
  mul (loss.dual dualInput outcome.1).1 outcome.2.1

/-- The weighted tangent: the product rule on the loss's jet and the weight's. -/
noncomputable def tangentReadout (loss : LossData context result) (dualInput : Env base (dualCtx context))
    (outcome : (dualTy ty).denote base × (selection.Carrier × selection.Carrier)) :
    selection.Carrier :=
  add (mul (loss.dual dualInput outcome.1).2 outcome.2.1)
    (mul (loss.dual dualInput outcome.1).1 outcome.2.2)

theorem primalReadout_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    MeasurableMap (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder)) borel
      (loss.primalReadout dualInput) :=
  measurable_mul
    (MeasurableMap.comp (Space.first_measurable _ _)
      (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
    (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))

theorem tangentReadout_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    MeasurableMap (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder)) borel
      (loss.tangentReadout dualInput) :=
  measurable_add
    (measurable_mul
      (MeasurableMap.comp (Space.second_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
    (measurable_mul
      (MeasurableMap.comp (Space.first_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))

/-- The weighted primal summed over a count of entries. -/
noncomputable def entriesPrimal (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (count : Nat) → (entriesTy (.product (dualTy ty) Jet) count).denote base → selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.primalReadout dualInput entries.1) (loss.entriesPrimal dualInput count entries.2)

/-- The weighted tangent summed over a count of entries. -/
noncomputable def entriesTangent (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (count : Nat) → (entriesTy (.product (dualTy ty) Jet) count).denote base → selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.tangentReadout dualInput entries.1) (loss.entriesTangent dualInput count entries.2)

theorem entriesPrimal_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) : (count : Nat) →
    MeasurableMap (entries_firstOrder (.product (dual_firstOrder result) jetFirstOrder) count).space
      borel (loss.entriesPrimal dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 => measurable_add
      (MeasurableMap.comp (loss.primalReadout_measurable dualInput) (Space.first_measurable _ _))
      (MeasurableMap.comp (loss.entriesPrimal_measurable dualInput count)
        (Space.second_measurable _ _))

theorem entriesTangent_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) : (count : Nat) →
    MeasurableMap (entries_firstOrder (.product (dual_firstOrder result) jetFirstOrder) count).space
      borel (loss.entriesTangent dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 => measurable_add
      (MeasurableMap.comp (loss.tangentReadout_measurable dualInput) (Space.first_measurable _ _))
      (MeasurableMap.comp (loss.entriesTangent_measurable dualInput count)
        (Space.second_measurable _ _))

/-- The primal reading of what a shape delivers: the weighted primal at a
point, and the sum of the entries' weighted primals at terms. -/
@[reducible] noncomputable def primalReading (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (shape : ReadoutShape) → (shape.outputTy ty).denote base → selection.Carrier
  | .point => loss.primalReadout dualInput
  | .terms count => loss.entriesPrimal dualInput count

/-- The tangent reading of what a shape delivers: the weighted tangent at a
point, and the sum of the entries' weighted tangents at terms. -/
@[reducible] noncomputable def tangentReading (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (shape : ReadoutShape) → (shape.outputTy ty).denote base → selection.Carrier
  | .point => loss.tangentReadout dualInput
  | .terms count => loss.entriesTangent dualInput count

theorem primalReading_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) : (shape : ReadoutShape) →
    MeasurableMap (shape.output_firstOrder result).space borel (loss.primalReading dualInput shape)
  | .point => loss.primalReadout_measurable dualInput
  | .terms count => loss.entriesPrimal_measurable dualInput count

theorem tangentReading_measurable (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) : (shape : ReadoutShape) →
    MeasurableMap (shape.output_firstOrder result).space borel (loss.tangentReading dualInput shape)
  | .point => loss.tangentReadout_measurable dualInput
  | .terms count => loss.entriesTangent_measurable dualInput count

/-- Loss data read beneath one more binder, which it ignores. -/
@[trust_claim] def weaken (loss : LossData context result) (bound : Ty) : LossData (bound :: context) result where
  value input := loss.value input.2
  dual input := loss.dual input.2
  value_measurable input := loss.value_measurable input.2
  dual_measurable input := loss.dual_measurable input.2
  domain input := loss.domain input.2

theorem weaken_entriesPrimal (loss : LossData context result) (bound : Ty)
    (dualInput : Env base (dualCtx (bound :: context))) :
    (count : Nat) → (entries : (entriesTy (entryTy ty) count).denote base) →
    (loss.weaken bound).entriesPrimal dualInput count entries =
      loss.entriesPrimal dualInput.2 count entries
  | 0, _ => rfl
  | count + 1, entries =>
      congrArg (add _) (weaken_entriesPrimal loss bound dualInput count entries.2)

theorem weaken_entriesTangent (loss : LossData context result) (bound : Ty)
    (dualInput : Env base (dualCtx (bound :: context))) :
    (count : Nat) → (entries : (entriesTy (entryTy ty) count).denote base) →
    (loss.weaken bound).entriesTangent dualInput count entries =
      loss.entriesTangent dualInput.2 count entries
  | 0, _ => rfl
  | count + 1, entries =>
      congrArg (add _) (weaken_entriesTangent loss bound dualInput count entries.2)

/-- A loss beneath a bound variable reads what a shape delivers as the loss
reads it at the rest of the dual environment. -/
theorem weaken_estimates (loss : LossData context result) (bound : Ty)
    {dualInput : Env base (dualCtx (bound :: context))} {shape : ReadoutShape}
    {measure : Measure (FirstOrder.space (shape.output_firstOrder result))}
    {value slope : selection.Carrier}
    (estimates : Estimates measure ((loss.weaken bound).primalReading dualInput shape)
      ((loss.weaken bound).tangentReading dualInput shape) value slope) :
    Estimates measure (loss.primalReading dualInput.2 shape)
      (loss.tangentReading dualInput.2 shape) value slope := by
  cases shape with
  | point => exact estimates
  | terms count =>
      exact estimates.congr (weaken_entriesPrimal loss bound dualInput count)
        (weaken_entriesTangent loss bound dualInput count)

end LossData

namespace Loss

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- A loss read beneath one more binder, which it ignores. -/
def weaken (loss : Loss context result side) (bound : Ty) : Loss (bound :: context) result side where
  toLossData := loss.toLossData.weaken bound
  related curve dualInput related inside :=
    loss.related (fun step => (curve step).2) dualInput.2 related.2 inside

/-- The identity loss on a real result, asked about a domain of environments,
every environment by default. Its objective is the result's mean, and its
readouts are the generated result jet scaled by the weight jet. -/
@[trust_claim] def identity (context : Ctx) (domain : Env base context → Prop := fun _ => True)
    (side : Side := .two) : Loss context FirstOrder.real side where
  value _ outcome := outcome
  dual _ dualOutcome := dualOutcome
  value_measurable _ := MeasurableMap.identity _
  dual_measurable _ := MeasurableMap.identity _
  domain := domain
  related _ _ _ _ _ _ outcomeRelated := outcomeRelated

end Loss

/-- A generated program is sound for its source against a loss, on the loss's
domain. At every dual environment related to a curve of source environments
that stays in the domain near zero, the source's expectation of the loss is
certified near zero, it has a derivative at zero on the selected side, and the generated law
estimates the weighted readouts with the expectation's value and derivative at
zero. The domain of every environment asks this along every related curve. -/
def Sound {context : Ctx} {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {shape : ReadoutShape} {code : Code context grade ty}
    (source : Interpretation environment result code)
    (generated : Generated environment result shape) (loss : Loss context result side) : Prop :=
  AlongRelated (side := side) context loss.domain fun curve dualInput =>
    ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
      NearZeroOn side (fun step =>
        HasRealIntegral (⟦source⟧ (curve step)) (loss.value (curve step)) (objective step)) ∧
      HasDerivativeOn side objective zero slope ∧
      Estimates (⟦generated.interpretation⟧ dualInput) (loss.primalReading dualInput shape)
        (loss.tangentReading dualInput shape) (objective zero) slope

/-! ### Kernels of generated programs -/

/-- Binding a meaning into a return pushes the meaning forward along the
returned value, read with the captured environment. -/
theorem bind_return_apply {context : Ctx} {first ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} (source : Meaning environment firstType grade)
    (value : (context, first) ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable (FirstOrderContext.cons firstType environment) result value pure)
    (input : Env base context) :
    (source.bind (Meaning.ret value measurable)).kernel input =
      (source.kernel input).map (fun point => value.eval base pure (point, input))
        (MeasurableMap.comp measurable (Space.pair_measurable
          (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space environment.space input))) := by
  rw [Meaning.bind_apply]
  have same : (Meaning.ret value measurable).kernel.precomp (fun point => (point, input))
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input)) =
      Kernel.deterministic (fun point => value.eval base pure (point, input))
        (MeasurableMap.comp measurable (Space.pair_measurable
          (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space environment.space input))) :=
    Kernel.ext fun _ => rfl
  rw [same, Measure.bind_deterministic]

/-- A library call's kernel is the point mass at the call's value. -/
theorem realFn_kernel_apply {context : Ctx} {environment : FirstOrderContext context}
    (function : RealFunction) (argument : context ⊢ ℝ) {pure : Pure argument}
    (measurable : ValueMeasurable environment .real argument pure) (input : Env base context) :
    (Meaning.realFn function argument measurable).kernel input =
      Measure.dirac FirstOrder.real.space
        (realFunction function (argument.eval base pure input)) := rfl

/-! ### Library calls -/

/-- The generated tangent is the slope times the operand's tangent. -/
theorem realFnTangent_eval {context : Ctx} (function : RealFunction)
    (pure : Pure (Generated.realFnTangent (context := context) function))
    (jet : selection.Carrier × selection.Carrier) (rest : Env base context) :
    (Generated.realFnTangent function).eval base pure
        (realFunction function jet.1, jet, rest) =
      mul (realFnSlope function jet.1) jet.2 := by
  cases function with
  | exp => rfl
  | log =>
      show div jet.2 jet.1 = mul (inverse jet.1) jet.2
      rw [div_eq_mul_inverse, mul_comm]
  | sqrt =>
      show div jet.2 (mul (base.realLiteral 2) (realFunction .sqrt jet.1)) =
        mul (inverse (mul (base.realLiteral 2) (realFunction .sqrt jet.1))) jet.2
      rw [div_eq_mul_inverse, mul_comm]
  | pi =>
      show base.realLiteral 0 = mul zero jet.2
      rw [zero_mul]
      exact ofRat_zero

/-! ### The rules -/

namespace Sound

variable {context : Ctx}

/-- The unit weight leaves the loss's value as it is. -/
theorem unit_primal (value : selection.Carrier) : mul value (base.realLiteral 1) = value := by
  have one : base.realLiteral 1 = one := ofRat_one
  rw [one, mul_one]

/-- The unit weight's zero tangent leaves the loss's tangent as it is. -/
theorem unit_tangent (value slope : selection.Carrier) :
    add slope (mul value (base.realLiteral 0)) = slope := by
  have nothing : base.realLiteral 0 = zero := ofRat_zero
  rw [nothing, mul_zero, add_zero]

/-- A point mass estimates an objective whose jet its readouts carry. This is
the interchange theorem's exact case, and every site with a fixed law is an
instance. -/
@[trust_claim] theorem atom_estimates {ty : Ty} {result : FirstOrder ty} (loss : LossData context result)
    (dualInput : Env base (dualCtx context))
    (atom : (dualTy ty).denote base × (selection.Carrier × selection.Carrier))
    {objective : selection.Carrier → selection.Carrier}
    (jet : Problib.Inference.Derivative.Continuous.Jet objective
      (loss.primalReadout dualInput atom) (loss.tangentReadout dualInput atom) side) :
    Estimates (Measure.dirac (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder))
        atom)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) (objective zero)
      (loss.tangentReadout dualInput atom) :=
  (Estimates.interchange_dirac atom (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput) jet).1

/-- At the unit weight the readouts are the loss's jet, so a point mass at a
dual outcome estimates the objective the loss relates to that jet. -/
@[trust_claim] theorem unit_estimates {ty : Ty} {result : FirstOrder ty} (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) (outcome : (dualTy ty).denote base)
    {objective : selection.Carrier → selection.Carrier}
    (jet : Problib.Inference.Derivative.Continuous.Jet objective
      (loss.dual dualInput outcome).1 (loss.dual dualInput outcome).2 side) :
    Estimates (Measure.dirac (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder))
        (outcome, (base.realLiteral 1, base.realLiteral 0)))
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) (objective zero)
      (loss.dual dualInput outcome).2 := by
  have slope : loss.tangentReadout dualInput (outcome, (base.realLiteral 1, base.realLiteral 0)) =
      (loss.dual dualInput outcome).2 := by
    show add (mul _ (base.realLiteral 1)) (mul _ (base.realLiteral 0)) = _
    rw [unit_primal, unit_tangent]
  have estimates := atom_estimates loss dualInput (outcome, (base.realLiteral 1, base.realLiteral 0))
    (objective := objective)
    ⟨by show _ = mul _ (base.realLiteral 1); rw [unit_primal]; exact jet.base,
      by rw [slope]; exact jet.derivative⟩
  rwa [slope] at estimates

/-- A return is sound wherever its value is admissible: the dual value is
related to the value's curve, and the loss carries the relation to the jet the
point mass estimates. -/
@[trust_claim] theorem ret {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) (sourceEvidence : ValueEvidence environment result value)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue value))
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Admissible side value sourceEvidence.pure (curve zero)) :
    Sound (Interpretation.ret value sourceEvidence.measurable)
      (Generated.ret value dualEvidence) loss := by
  intro curve dualInput related inside
  have valueRelated := dualValue_related value sourceEvidence.pure related
    (admissible curve dualInput related inside)
  have lossRelated := loss.related curve dualInput related inside _ _ valueRelated
  refine ⟨fun step => loss.value (curve step) (value.eval base sourceEvidence.pure (curve step)),
    (loss.dual dualInput ((dualValue value).eval base dualEvidence.pure dualInput)).2,
    ⟨one, one_positive, fun step _ => Problib.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (loss.value_measurable (curve (side.along step)))⟩, lossRelated.2, ?_⟩
  rw [Generated.ret_kernel]
  exact unit_estimates loss.toLossData dualInput _
    (objective := fun step => loss.value (curve step) (value.eval base sourceEvidence.pure
      (curve step))) ⟨lossRelated.1, lossRelated.2⟩

/-- Grade inclusion keeps the source kernel, so it keeps soundness. -/
@[trust_claim] theorem lift {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : context ⊢ Prob ty} {source : Interpretation environment result code}
    {shape : ReadoutShape} {generated : Generated environment result shape}
    {loss : Loss context result side}
    (sound : Sound source generated loss) : Sound (Interpretation.lift source) generated loss :=
  sound

/-- A score is sound wherever its weight is admissible. The source weights the
unit by the weight, and the product rule on the weight's jet and the loss's
jet at the unit is the generated readouts' mean. -/
@[trust_claim] theorem score {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
    (sourceEvidence : ValueEvidence environment .nnreal weight)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue weight))
    (loss : Loss context FirstOrder.unit side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Admissible side weight sourceEvidence.pure (curve zero)) :
    Sound (Interpretation.score weight sourceEvidence.measurable)
      (Generated.score (environment := environment) weight dualEvidence) loss := by
  intro curve dualInput related inside
  have weightRelated := dualValue_related weight sourceEvidence.pure related
    (admissible curve dualInput related inside)
  have unitRelated : Related side .unit (fun _ => ()) () := ⟨LocallyConstant.const (), rfl⟩
  have lossRelated := loss.related curve dualInput related inside _ _ unitRelated
  let weightJet := (dualValue weight).eval base dualEvidence.pure dualInput
  let lossJet := loss.dual dualInput ()
  have weightAtZero : NNReal.toReal (weight.eval base sourceEvidence.pure (curve zero)) =
      weightJet.1 := weightRelated.1
  have lossAtZero : loss.value (curve zero) () = lossJet.1 := lossRelated.1
  have derivative := hasDerivativeOn_mul weightRelated.2 lossRelated.2
  simp only [] at derivative
  rw [weightAtZero, lossAtZero] at derivative
  refine ⟨fun step => mul (NNReal.toReal (weight.eval base sourceEvidence.pure (curve step)))
      (loss.value (curve step) ()),
    add (mul lossJet.2 weightJet.1) (mul lossJet.1 weightJet.2),
    ⟨one, one_positive, fun step _ => ?_⟩, ?_, ?_⟩
  · change HasRealIntegral ((Meaning.score weight sourceEvidence.measurable).kernel
      (curve (side.along step)))
      _ _
    rw [Meaning.score_apply]
    exact smul_hasRealIntegral _ _ _ (Problib.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (loss.value_measurable (curve (side.along step))))
  · rw [add_comm, mul_comm lossJet.2, mul_comm lossJet.1]
    exact derivative
  · rw [Generated.score_kernel]
    refine atom_estimates (side := side) loss.toLossData dualInput ((), weightJet)
      (objective := fun step => mul (NNReal.toReal (weight.eval base sourceEvidence.pure
        (curve step))) (loss.value (curve step) ())) ⟨?_, ?_⟩
    · show mul (NNReal.toReal (weight.eval base sourceEvidence.pure (curve zero)))
        (loss.value (curve zero) ()) = mul lossJet.1 weightJet.1
      rw [weightAtZero, lossAtZero, mul_comm]
    · show HasDerivativeOn side _ zero (add (mul lossJet.2 weightJet.1) (mul lossJet.1 weightJet.2))
      rw [add_comm, mul_comm lossJet.2, mul_comm lossJet.1]
      exact derivative

/-- A uniform draw is sound wherever the loss's difference quotients along the
curve are dominated. The draw carries no tangent, so each draw's derivative is
the loss's tangent, which the loss relation supplies, and the interchange
theorem's Leibniz case makes its mean the derivative of the expectation. -/
@[trust_claim] theorem uniform (environment : FirstOrderContext context)
    (loss : Loss context FirstOrder.unitInterval side)
    (dominated : AlongRelated (side := side) context loss.domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
          HasDominatedDifferenceQuotients family zero side) :
    Sound (Interpretation.uniform environment) (Generated.uniform environment) loss := by
  intro curve dualInput related inside
  obtain ⟨family, integrand, bounded⟩ := dominated curve dualInput related inside
  have drawRelated : ∀ draw, Related side (ty% ℝ) (fun step => family.integrand step draw)
      (loss.dual dualInput draw) := by
    intro draw
    have same : (fun step => family.integrand step draw) =
        fun step => loss.value (curve step) draw :=
      funext fun step => integrand step draw
    rw [same]
    exact loss.related curve dualInput related inside (fun _ => draw) draw
      ⟨LocallyConstant.const draw, rfl⟩
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated bounded
    (fun draw => (drawRelated draw).2)
    (MeasurableMap.comp (Space.second_measurable _ _) (loss.dual_measurable dualInput))
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, jet.derivative, ?_⟩
  · exact (family.certified (side.along step)).congr (integrand (side.along step))
  · change Estimates (((Meaning.uniform _).bind (Meaning.ret _ _)).kernel dualInput) _ _ _ _
    rw [bind_return_apply, Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
      (loss.tangentReadout_measurable dualInput)]
    refine ⟨?_, ?_⟩
    · refine (estimates.primalMean.congr fun draw => (drawRelated draw).1).congr fun draw => ?_
      show _ = mul (loss.dual dualInput draw).1 (base.realLiteral 1)
      rw [unit_primal]
    · refine estimates.tangentMean.congr fun draw => ?_
      show _ = add (mul (loss.dual dualInput draw).2 (base.realLiteral 1))
        (mul (loss.dual dualInput draw).1 (base.realLiteral 0))
      rw [unit_primal, unit_tangent]

/-- A library call is sound wherever its operand is admissible and the
function is smooth at the operand: the chain rule relates the call's curve to
the generated jet. -/
@[trust_claim] theorem realFn {environment : FirstOrderContext context} (function : RealFunction)
    (argument : context ⊢ ℝ) (sourceEvidence : ValueEvidence environment .real argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue argument))
    (loss : Loss context FirstOrder.real side)
    (smooth : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      Admissible side argument sourceEvidence.pure (curve zero) ∧
        RealFunction.Smooth function
          ((dualValue argument).eval base dualEvidence.pure dualInput).1) :
    Sound (Interpretation.realFn function argument sourceEvidence.measurable)
      (Generated.realFn (environment := environment) function argument dualEvidence) loss := by
  intro curve dualInput related inside
  obtain ⟨admissible, outer⟩ := smooth curve dualInput related inside
  have argumentRelated := dualValue_related argument sourceEvidence.pure related admissible
  let jet := (dualValue argument).eval base dualEvidence.pure dualInput
  have atZero : argument.eval base sourceEvidence.pure (curve zero) = jet.1 := argumentRelated.1
  have outerAt : HasDerivative (realFunction function)
      (argument.eval base sourceEvidence.pure (curve zero)) (realFnSlope function jet.1) := by
    rw [atZero]
    exact real_fn_hasDerivative outer
  have chain := hasDerivativeOn_comp
    (inner := fun step => argument.eval base sourceEvidence.pure (curve step)) (point := zero)
    outerAt argumentRelated.2
  have callRelated : Related side .real
      (fun step => realFunction function (argument.eval base sourceEvidence.pure (curve step)))
      (realFunction function jet.1, mul (realFnSlope function jet.1) jet.2) :=
    ⟨congrArg (realFunction function) atZero, chain⟩
  have lossRelated := loss.related curve dualInput related inside _ _ callRelated
  refine ⟨fun step => loss.value (curve step)
      (realFunction function (argument.eval base sourceEvidence.pure (curve step))),
    (loss.dual dualInput (realFunction function jet.1, mul (realFnSlope function jet.1) jet.2)).2,
    ⟨one, one_positive, fun step _ => Problib.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (loss.value_measurable (curve (side.along step)))⟩, lossRelated.2, ?_⟩
  simp only [Generated.realFn, Interpretation.kernel, Interpretation.bind, Interpretation.ret,
    Interpretation.realFn]
  rw [Meaning.ret_bind_apply, bind_return_apply, realFn_kernel_apply, Measure.map_dirac]
  show Estimates (Measure.dirac _ ((realFunction function jet.1,
      (Generated.realFnTangent function).eval base
        (Generated.realFnTangentEvidence (dual_firstOrderContext environment) function).pure
        (realFunction function jet.1, jet, dualInput)),
      (base.realLiteral 1, base.realLiteral 0))) _ _ _ _
  rw [realFnTangent_eval]
  exact unit_estimates loss.toLossData dualInput _
    (objective := fun step => loss.value (curve step)
      (realFunction function (argument.eval base sourceEvidence.pure (curve step))))
    ⟨lossRelated.1, lossRelated.2⟩

/-- A case split is sound wherever its scrutinee is admissible, given sound
branches against the loss beneath the payload. Near zero the scrutinee stays in
the branch its dual names, and both the source and the generated program enter
that branch there. -/
@[trust_claim] theorem sumCases {left right ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
    (leftType : FirstOrder left) (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right)
    (sourceEvidence : ValueEvidence environment (.sum leftType rightType) scrutinee)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (.sum (dual_firstOrder leftType) (dual_firstOrder rightType)) (dualValue scrutinee))
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {firstSource : Interpretation (FirstOrderContext.cons leftType environment) result first}
    {secondSource : Interpretation (FirstOrderContext.cons rightType environment) result second}
    {shape : ReadoutShape}
    {firstGenerated : Generated (FirstOrderContext.cons leftType environment) result shape}
    {secondGenerated : Generated (FirstOrderContext.cons rightType environment) result shape}
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Admissible side scrutinee sourceEvidence.pure (curve zero))
    (firstSound : Sound firstSource firstGenerated (loss.weaken left))
    (secondSound : Sound secondSource secondGenerated (loss.weaken right)) :
    Sound (Interpretation.sumCases leftType rightType scrutinee sourceEvidence.measurable
        firstSource secondSource)
      (Generated.sumCases (environment := environment) leftType rightType scrutinee
        dualEvidence firstGenerated secondGenerated) loss := by
  intro curve dualInput related inside
  have scrutineeRelated := dualValue_related scrutinee sourceEvidence.pure related
    (admissible curve dualInput related inside)
  have sourceAt : ∀ input, ⟦Interpretation.sumCases leftType rightType scrutinee
      sourceEvidence.measurable firstSource secondSource⟧ input =
      Sum.elim (fun value => ⟦firstSource⟧ (value, input))
        (fun value => ⟦secondSource⟧ (value, input))
        (scrutinee.eval base sourceEvidence.pure input) :=
    Meaning.sumCases_apply leftType rightType scrutinee sourceEvidence.measurable
      firstSource.meaning secondSource.meaning
  have generatedAt : ⟦(Generated.sumCases (environment := environment) leftType rightType
      scrutinee dualEvidence firstGenerated secondGenerated).interpretation⟧ dualInput =
      Sum.elim (fun value => ⟦firstGenerated.interpretation⟧ (value, dualInput))
        (fun value => ⟦secondGenerated.interpretation⟧ (value, dualInput))
        ((dualValue scrutinee).eval base dualEvidence.pure dualInput) :=
    Meaning.sumCases_apply (environment := dual_firstOrderContext environment)
      (dual_firstOrder leftType) (dual_firstOrder rightType) (dualValue scrutinee)
      dualEvidence.measurable firstGenerated.interpretation.meaning
      secondGenerated.interpretation.meaning dualInput
  rw [generatedAt]
  revert scrutineeRelated
  cases (dualValue scrutinee).eval base dualEvidence.pure dualInput with
  | inl payload =>
      rintro ⟨branch, agree, branchRelated⟩
      obtain ⟨objective, slope, near, derivative, estimates⟩ :=
        firstSound (fun step => (branch step, curve step)) (payload, dualInput)
          ⟨branchRelated, related⟩ inside
      refine ⟨objective, slope, ?_, derivative,
        LossData.weaken_estimates loss.toLossData left estimates⟩
      obtain ⟨radius, positive, holds⟩ := NearZeroOn.and agree near
      refine ⟨radius, positive, fun step small => ?_⟩
      obtain ⟨selected, integral⟩ := holds step small
      have selectedAt : scrutinee.eval base sourceEvidence.pure (curve (side.along step)) = _ := selected
      rw [sourceAt, selectedAt]
      exact integral
  | inr payload =>
      rintro ⟨branch, agree, branchRelated⟩
      obtain ⟨objective, slope, near, derivative, estimates⟩ :=
        secondSound (fun step => (branch step, curve step)) (payload, dualInput)
          ⟨branchRelated, related⟩ inside
      refine ⟨objective, slope, ?_, derivative,
        LossData.weaken_estimates loss.toLossData right estimates⟩
      obtain ⟨radius, positive, holds⟩ := NearZeroOn.and agree near
      refine ⟨radius, positive, fun step small => ?_⟩
      obtain ⟨selected, integral⟩ := holds step small
      have selectedAt : scrutinee.eval base sourceEvidence.pure (curve (side.along step)) = _ := selected
      rw [sourceAt, selectedAt]
      exact integral

end Sound

/-! ### Binds -/

namespace LossData

variable {context : Ctx} {first ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {firstType : FirstOrder first}
  {result : FirstOrder ty} {shape : ReadoutShape}

/-- The loss data a bind hands its source. Its value is the continuation's
expectation of the loss, and its dual is the mean of the continuation's
generated readouts. -/
@[trust_claim] noncomputable def bind (loss : LossData context result) {code : Code (first :: context) grade ty}
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result code)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape) :
    LossData context firstType where
  value input point := signedIntegral (⟦continuation⟧ (point, input)) (loss.value input)
  dual dualInput point :=
    (signedIntegral (⟦generated.interpretation⟧ (point, dualInput)) (loss.primalReading dualInput shape),
      signedIntegral (⟦generated.interpretation⟧ (point, dualInput))
        (loss.tangentReading dualInput shape))
  domain := loss.domain
  value_measurable input :=
    signedIntegral_measurable (⟦continuation⟧.precomp (fun point => (point, input))
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input)))
      (loss.value_measurable input)
  dual_measurable dualInput :=
    Space.pair_measurable
      (signedIntegral_measurable (⟦generated.interpretation⟧.precomp
        (fun point => (point, dualInput))
        (Space.pair_measurable (MeasurableMap.identity (dual_firstOrder firstType).space)
          (MeasurableMap.constant (dual_firstOrder firstType).space
            (dual_firstOrderContext environment).space dualInput)))
        (loss.primalReading_measurable dualInput shape))
      (signedIntegral_measurable (⟦generated.interpretation⟧.precomp
        (fun point => (point, dualInput))
        (Space.pair_measurable (MeasurableMap.identity (dual_firstOrder firstType).space)
          (MeasurableMap.constant (dual_firstOrder firstType).space
            (dual_firstOrderContext environment).space dualInput)))
        (loss.tangentReading_measurable dualInput shape))

/-- The bind's loss data is related when the continuation is sound along every
related curve. -/
@[trust_claim] theorem bind_related (loss : Loss context result side) {code : Code (first :: context) grade ty}
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result code)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape)
    (sound : Sound continuation generated (loss.weaken first)) :
    (loss.toLossData.bind (environment := environment) (firstType := firstType) continuation
      generated).Related side := by
  intro curve dualInput related inside outcome dualOutcome outcomeRelated
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound (fun step => (outcome step, curve step)) (dualOutcome, dualInput)
      ⟨outcomeRelated, related⟩ inside
  have agree : AgreeNear side
      (fun step => signedIntegral (⟦continuation⟧ (outcome step, curve step))
        (loss.value (curve step))) objective := by
    obtain ⟨radius, positive, holds⟩ := near
    exact ⟨radius, positive, fun step small =>
      signedIntegral_eq (loss.value_measurable _) (holds step small)⟩
  refine ⟨?_, ?_⟩
  · show signedIntegral (⟦continuation⟧ (outcome zero, curve zero)) (loss.value (curve zero)) =
      signedIntegral (⟦generated.interpretation⟧ (dualOutcome, dualInput))
        (loss.primalReading dualInput shape)
    rw [signedIntegral_eq (loss.primalReading_measurable dualInput shape)
      (LossData.weaken_estimates loss.toLossData first estimates).primalMean]
    exact agree.at_zero
  · show HasDerivativeOn side _ zero (signedIntegral (⟦generated.interpretation⟧ (dualOutcome, dualInput))
      (loss.tangentReading dualInput shape))
    rw [signedIntegral_eq (loss.tangentReading_measurable dualInput shape)
      (LossData.weaken_estimates loss.toLossData first estimates).tangentMean]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)

end LossData

namespace Loss

variable {context : Ctx} {first ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {firstType : FirstOrder first}
  {result : FirstOrder ty} {shape : ReadoutShape}

/-- The loss a bind hands its source: the bind's loss data, related because the
continuation is sound along every related curve. -/
@[trust_claim] noncomputable def bind (loss : Loss context result side) {code : Code (first :: context) grade ty}
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result code)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape)
    (sound : Sound continuation generated (loss.weaken first)) : Loss context firstType side where
  toLossData := loss.toLossData.bind (environment := environment) (firstType := firstType)
    continuation generated
  related := LossData.bind_related loss continuation generated sound

end Loss

/-- Each entry of a row of delivered entries has a dual result with a
property. -/
def ReadoutShape.entriesEach {ty : Ty} (holds : (dualTy ty).denote base → Prop) :
    (count : Nat) → (entriesTy (entryTy ty) count).denote base → Prop
  | 0, _ => True
  | count + 1, entries => holds entries.1.1 ∧ entriesEach holds count entries.2

/-- Every dual result a delivery holds has a property: the one entry's, or each
entry's in a row. -/
def ReadoutShape.EachPoint {ty : Ty} (holds : (dualTy ty).denote base → Prop) :
    (shape : ReadoutShape) → (shape.outputTy ty).denote base → Prop
  | .point, output => holds output.1
  | .terms count, output => entriesEach holds count output

/-- Two properties of every entry of a row give a third that follows from
them pointwise. -/
theorem ReadoutShape.entriesEach_zip {ty : Ty}
    {first second third : (dualTy ty).denote base → Prop}
    (combine : ∀ point, first point → second point → third point) :
    (count : Nat) → (entries : (entriesTy (entryTy ty) count).denote base) →
      entriesEach first count entries → entriesEach second count entries →
        entriesEach third count entries
  | 0, _, _, _ => trivial
  | count + 1, entries, ⟨firstHead, firstRest⟩, ⟨secondHead, secondRest⟩ =>
      ⟨combine _ firstHead secondHead,
        entriesEach_zip combine count entries.2 firstRest secondRest⟩

/-- The integrability a bind consumes at one related curve: the loss has finite
size under the source bind near zero, and the generated readouts have finite
size under the generated bind and certified means under the generated
continuation at almost every point the generated source delivers. The loss's
expectation under almost every source fiber follows from its size under the
source bind, so it is not asked. -/
structure BindIntegrable {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {sourceShape continuationShape : ReadoutShape}
    (source : Interpretation environment firstType sourceCode)
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode)
    (sourceGenerated : Generated environment firstType sourceShape)
    (continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result
      continuationShape)
    (loss : LossData context result) (curve : selection.Carrier → Env base context)
    (dualInput : Env base (dualCtx context)) (side : Side := .two) : Prop where
  source_size : NearZeroOn side fun step => ENNReal.Finite
    (lintegral (⟦Interpretation.bind source continuation⟧ (curve step))
      fun outcome => ENNReal.ofReal (abs (loss.value (curve step) outcome)))
  primal_size : ENNReal.Finite
    (lintegral (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.primalReading dualInput (sourceShape.bind continuationShape) outcome)))
  tangent_size : ENNReal.Finite
    (lintegral (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.tangentReading dualInput (sourceShape.bind continuationShape) outcome)))
  primal_fibers : (⟦sourceGenerated.interpretation⟧ dualInput).AE
    (sourceShape.EachPoint fun point => ∃ value : selection.Carrier,
      HasRealIntegral (⟦continuationGenerated.interpretation⟧ (point, dualInput))
        (loss.primalReading dualInput continuationShape) value)
  tangent_fibers : (⟦sourceGenerated.interpretation⟧ dualInput).AE
    (sourceShape.EachPoint fun point => ∃ value : selection.Carrier,
      HasRealIntegral (⟦continuationGenerated.interpretation⟧ (point, dualInput))
        (loss.tangentReading dualInput continuationShape) value)

/-- The renaming beneath a generated bind's pair drops the pair. -/
@[trust_claim] theorem skipPair_eval {context : Ctx} {first pair : Ty} (value : first.denote base)
    (pairValue : pair.denote base) (input : Env base (dualCtx context)) :
    Renaming.eval base (Generated.skipPair (context := context) (first := first) pair)
      (value, pairValue, input) = (value, input) := by
  exact (Renaming.eval_lift base (Renaming.weaken pair) value (pairValue, input)).trans
    (congrArg (Prod.mk value) (Renaming.eval_tail base pairValue input))

/-- Reading the rest of a row beneath the entry it has just run keeps the
rest's input and the dual environment. -/
theorem skipEntry_eval {context : Ctx} {output drawn entries rest : Ty}
    (value : rest.denote base) (outputValue : output.denote base) (drawnValue : drawn.denote base)
    (entriesValue : entries.denote base) (input : Env base (dualCtx context)) :
    Renaming.eval base (Generated.skipEntry (context := context) (output := output)
      (drawn := drawn) (entries := entries) (rest := rest))
      (value, outputValue, drawnValue, entriesValue, input) = (value, input) :=
  (Renaming.eval_lift base
      (Renaming.skip output (Renaming.skip drawn (Renaming.weaken (context := dualCtx context) entries)))
      value (outputValue, drawnValue, entriesValue, input)).trans
    (congrArg (Prod.mk value)
      ((Renaming.eval_skip base
          (Renaming.skip drawn (Renaming.weaken (context := dualCtx context) entries))
          outputValue (drawnValue, entriesValue, input)).trans
        ((Renaming.eval_skip base (Renaming.weaken (context := dualCtx context) entries)
            drawnValue (entriesValue, input)).trans
          (Renaming.eval_weaken base entriesValue input))))

/-- Exchange the outer two factors of a triple product. -/
theorem mul_swap (first second third : selection.Carrier) :
    mul first (mul second third) = mul second (mul first third) := by
  rw [← mul_assoc, mul_comm first second, mul_assoc]

/-- Scaling an estimated jet by a weight jet regroups into the product rule
applied inside each readout. -/
@[trust_claim] theorem jet_scale (weight weightSlope lossValue lossSlope outcome outcomeSlope : selection.Carrier) :
    add (mul weightSlope (mul lossValue outcome))
        (mul weight (add (mul lossSlope outcome) (mul lossValue outcomeSlope))) =
      add (mul lossSlope (mul weight outcome))
        (mul lossValue (add (mul weightSlope outcome) (mul weight outcomeSlope))) := by
  rw [mul_add, mul_add, mul_swap weightSlope lossValue, mul_swap weight lossSlope,
    mul_swap weight lossValue]
  exact add_left_comm _ _ _

/-! ### Readings of scaled and laid-out entries -/

/-- A weight jet multiplying an entry's jet, by the product rule. This is what
the generated `Body.mul` computes. -/
noncomputable def scaleJet (weight jet : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  (mul weight.1 jet.1, add (mul weight.2 jet.1) (mul weight.1 jet.2))

section EntryValues

variable {ty : Ty}

/-- Every entry of a row of values scaled by one weight jet. -/
noncomputable def scaleEntriesValue (weight : selection.Carrier × selection.Carrier) :
    (count : Nat) → (entriesTy (entryTy ty) count).denote base →
      (entriesTy (entryTy ty) count).denote base
  | 0, entries => entries
  | count + 1, entries =>
      ((entries.1.1, scaleJet weight entries.1.2), scaleEntriesValue weight count entries.2)

/-- What a shape delivers, scaled by one weight jet. -/
noncomputable def scaleOutputValue (weight : selection.Carrier × selection.Carrier) :
    (shape : ReadoutShape) → (shape.outputTy ty).denote base → (shape.outputTy ty).denote base
  | .point, output => (output.1, scaleJet weight output.2)
  | .terms count, output => scaleEntriesValue weight count output

/-- What a shape delivers, laid out as a row of entries. -/
def asEntriesValue :
    (shape : ReadoutShape) → (shape.outputTy ty).denote base →
      (entriesTy (entryTy ty) shape.width).denote base
  | .point, output => (output, ())
  | .terms _, output => output

/-- A block of entry values followed by a rest. -/
def appendEntriesValue {rest : Nat} :
    (width : Nat) → (entriesTy (entryTy ty) width).denote base →
      (entriesTy (entryTy ty) rest).denote base →
      (entriesTy (entryTy ty) (entriesAppendWidth width rest)).denote base
  | 0, _, tail => tail
  | width + 1, block, tail => (block.1, appendEntriesValue width block.2 tail)

end EntryValues

section EntryEval

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty}

/-- A scaled entry evaluates to the entry with its jet scaled. -/
theorem scaleEntry_eval {weight : context ⊢ Jet} {entry : context ⊢ entryTy ty}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight)
    (entryEvidence : ValueEvidence environment (entry_firstOrder result) entry)
    (pure : Pure (scaleEntry weight entry)) (input : Env base context) :
    (scaleEntry weight entry).eval base pure input =
      ((entry.eval base entryEvidence.pure input).1,
        scaleJet (weight.eval base weightEvidence.pure input)
          (entry.eval base entryEvidence.pure input).2) :=
  rfl

theorem scaleEntries_eval {weight : context ⊢ Jet}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight) (input : Env base context) :
    (count : Nat) → {entries : context ⊢ entriesTy (entryTy ty) count} →
    (entriesEvidence :
      ValueEvidence environment (entries_firstOrder (entry_firstOrder result) count) entries) →
    (pure : Pure (scaleEntries weight count entries)) →
    (scaleEntries weight count entries).eval base pure input =
      scaleEntriesValue (weight.eval base weightEvidence.pure input) count
        (entries.eval base entriesEvidence.pure input)
  | 0, _, _, _ => rfl
  | count + 1, _, entriesEvidence, _ =>
      congrArg (Prod.mk _) (scaleEntries_eval weightEvidence input count
        ⟨_, ValueMeasurable.snd (leftType := entry_firstOrder result)
          (rightType := entries_firstOrder (entry_firstOrder result) count)
          entriesEvidence.measurable⟩ _)

theorem scaleOutput_eval {weight : context ⊢ Jet}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight) (input : Env base context) :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy ty} →
    (outputEvidence : ValueEvidence environment (shape.output_firstOrder result) output) →
    (pure : Pure (scaleOutput weight shape output)) →
    (scaleOutput weight shape output).eval base pure input =
      scaleOutputValue (weight.eval base weightEvidence.pure input) shape
        (output.eval base outputEvidence.pure input)
  | .point, _, _, _ => rfl
  | .terms count, _, outputEvidence, pure =>
      scaleEntries_eval (result := result) weightEvidence input count outputEvidence pure

theorem asEntries_eval (input : Env base context) :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy ty} →
    (outputEvidence : ValueEvidence environment (shape.output_firstOrder result) output) →
    (pure : Pure (asEntries shape output)) →
    (asEntries shape output).eval base pure input =
      asEntriesValue shape (output.eval base outputEvidence.pure input)
  | .point, _, _, _ => rfl
  | .terms _, _, _, _ => rfl

theorem appendEntries_eval {rest : Nat} {tail : context ⊢ entriesTy (entryTy ty) rest}
    (tailEvidence :
      ValueEvidence environment (entries_firstOrder (entry_firstOrder result) rest) tail)
    (input : Env base context) :
    (width : Nat) → {block : context ⊢ entriesTy (entryTy ty) width} →
    (blockEvidence :
      ValueEvidence environment (entries_firstOrder (entry_firstOrder result) width) block) →
    (pure : Pure (appendEntries width block tail)) →
    (appendEntries width block tail).eval base pure input =
      appendEntriesValue width (block.eval base blockEvidence.pure input)
        (tail.eval base tailEvidence.pure input)
  | 0, _, _, _ => rfl
  | width + 1, _, blockEvidence, _ =>
      congrArg (Prod.mk _) (appendEntries_eval tailEvidence input width
        ⟨_, ValueMeasurable.snd (leftType := entry_firstOrder result)
          (rightType := entries_firstOrder (entry_firstOrder result) width)
          blockEvidence.measurable⟩ _)

/-- A row's first entry lays out what the continuation delivered there,
scaled by the entry's weight jet, ahead of the rest of the row. -/
theorem rowValue_eval {first : Ty} (environment : FirstOrderContext context)
    (firstType : FirstOrder first) (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat)
    (pure : Pure (rowValue (context := context) (first := first) (ty := ty) shape count))
    (input : Env base (rowCtx context first ty shape count)) :
    (rowValue shape count).eval base pure input =
      appendEntriesValue shape.width
        (asEntriesValue shape (scaleOutputValue input.2.2.2.2.1.1.2 shape input.2.2.1)) input.1 :=
  let rowEnvironment := rowEnvironment environment firstType result shape count
  let outputEvidence := rowOutputEvidence environment firstType result shape count
  let weightEvidence := rowWeightEvidence environment firstType result shape count
  let scaled := scaleOutputEvidence (environment := rowEnvironment) (result := result)
    weightEvidence shape outputEvidence
  let block := asEntriesEvidence (environment := rowEnvironment) (result := result) shape scaled
  (appendEntries_eval (environment := rowEnvironment) (result := result)
      (rowRestEvidence environment firstType result shape count) input shape.width block pure).trans
    (congrArg (fun entries => appendEntriesValue shape.width entries input.1)
      ((asEntries_eval (environment := rowEnvironment) (result := result) input shape scaled
          block.pure).trans
        (congrArg (asEntriesValue shape)
          (scaleOutput_eval (environment := rowEnvironment) (result := result) weightEvidence
            input shape outputEvidence scaled.pure))))

end EntryEval

namespace LossData

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- Scaling an entry by a weight jet scales its primal by the weight. -/
theorem primalReadout_scale (loss : LossData context result) (dualInput : Env base (dualCtx context))
    (weight : selection.Carrier × selection.Carrier) (entry : (entryTy ty).denote base) :
    loss.primalReadout dualInput (entry.1, scaleJet weight entry.2) =
      mul weight.1 (loss.primalReadout dualInput entry) :=
  (mul_swap _ _ _).symm

/-- Scaling an entry by a weight jet applies the product rule to its readings. -/
theorem tangentReadout_scale (loss : LossData context result) (dualInput : Env base (dualCtx context))
    (weight : selection.Carrier × selection.Carrier) (entry : (entryTy ty).denote base) :
    loss.tangentReadout dualInput (entry.1, scaleJet weight entry.2) =
      add (mul weight.2 (loss.primalReadout dualInput entry))
        (mul weight.1 (loss.tangentReadout dualInput entry)) :=
  (jet_scale _ _ _ _ _ _).symm

theorem entriesPrimal_scale (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) (weight : selection.Carrier × selection.Carrier) :
    (count : Nat) → (entries : (entriesTy (entryTy ty) count).denote base) →
    loss.entriesPrimal dualInput count (scaleEntriesValue weight count entries) =
      mul weight.1 (loss.entriesPrimal dualInput count entries)
  | 0, _ => (mul_zero _).symm
  | count + 1, entries => by
      show add (loss.primalReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
        (loss.entriesPrimal dualInput count (scaleEntriesValue weight count entries.2)) = _
      rw [loss.primalReadout_scale, loss.entriesPrimal_scale dualInput weight count entries.2]
      exact (mul_add _ _ _).symm

theorem entriesTangent_scale (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) (weight : selection.Carrier × selection.Carrier) :
    (count : Nat) → (entries : (entriesTy (entryTy ty) count).denote base) →
    loss.entriesTangent dualInput count (scaleEntriesValue weight count entries) =
      add (mul weight.2 (loss.entriesPrimal dualInput count entries))
        (mul weight.1 (loss.entriesTangent dualInput count entries))
  | 0, _ => by
      show zero = add (mul weight.2 zero) (mul weight.1 zero)
      rw [mul_zero, mul_zero, add_zero]
  | count + 1, entries => by
      show add (loss.tangentReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
          (loss.entriesTangent dualInput count (scaleEntriesValue weight count entries.2)) =
        add (mul weight.2 (add _ _)) (mul weight.1 (add _ _))
      rw [loss.tangentReadout_scale, loss.entriesTangent_scale dualInput weight count entries.2,
        mul_add, mul_add]
      ac_rfl

theorem primalReading_scale (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) (weight : selection.Carrier × selection.Carrier) :
    (shape : ReadoutShape) → (output : (shape.outputTy ty).denote base) →
    loss.primalReading dualInput shape (scaleOutputValue weight shape output) =
      mul weight.1 (loss.primalReading dualInput shape output)
  | .point, output => loss.primalReadout_scale dualInput weight output
  | .terms count, output => loss.entriesPrimal_scale dualInput weight count output

theorem tangentReading_scale (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) (weight : selection.Carrier × selection.Carrier) :
    (shape : ReadoutShape) → (output : (shape.outputTy ty).denote base) →
    loss.tangentReading dualInput shape (scaleOutputValue weight shape output) =
      add (mul weight.2 (loss.primalReading dualInput shape output))
        (mul weight.1 (loss.tangentReading dualInput shape output))
  | .point, output => loss.tangentReadout_scale dualInput weight output
  | .terms count, output => loss.entriesTangent_scale dualInput weight count output

/-- Laid out as entries, a shape's result reads as it did. -/
theorem entriesPrimal_asEntries (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (shape : ReadoutShape) → (output : (shape.outputTy ty).denote base) →
    loss.entriesPrimal dualInput shape.width (asEntriesValue shape output) =
      loss.primalReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

theorem entriesTangent_asEntries (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) :
    (shape : ReadoutShape) → (output : (shape.outputTy ty).denote base) →
    loss.entriesTangent dualInput shape.width (asEntriesValue shape output) =
      loss.tangentReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

/-- A row read after a block reads as the block's reading plus the rest's. -/
theorem entriesPrimal_append (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) {rest : Nat}
    (tail : (entriesTy (entryTy ty) rest).denote base) :
    (width : Nat) → (block : (entriesTy (entryTy ty) width).denote base) →
    loss.entriesPrimal dualInput (entriesAppendWidth width rest)
        (appendEntriesValue width block tail) =
      add (loss.entriesPrimal dualInput width block) (loss.entriesPrimal dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _ (loss.entriesPrimal dualInput (entriesAppendWidth width rest)
        (appendEntriesValue width block.2 tail)) = _
      rw [loss.entriesPrimal_append dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

theorem entriesTangent_append (loss : LossData context result)
    (dualInput : Env base (dualCtx context)) {rest : Nat}
    (tail : (entriesTy (entryTy ty) rest).denote base) :
    (width : Nat) → (block : (entriesTy (entryTy ty) width).denote base) →
    loss.entriesTangent dualInput (entriesAppendWidth width rest)
        (appendEntriesValue width block tail) =
      add (loss.entriesTangent dualInput width block) (loss.entriesTangent dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _ (loss.entriesTangent dualInput (entriesAppendWidth width rest)
        (appendEntriesValue width block.2 tail)) = _
      rw [loss.entriesTangent_append dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

end LossData

namespace Sound

variable {context : Ctx}

/-- The mean readings of a continuation's generated law at one point: the
dual the bind's loss data reads there. -/
theorem fiber_estimates {first ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : ReadoutShape}
    {code : Code (first :: context) grade ty} (loss : LossData context result)
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result code)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape)
    (dualInput : Env base (dualCtx context)) (point : (dualTy first).denote base)
    (primalFiber : ∃ value : selection.Carrier,
      HasRealIntegral (⟦generated.interpretation⟧ (point, dualInput))
        (loss.primalReading dualInput shape) value)
    (tangentFiber : ∃ value : selection.Carrier,
      HasRealIntegral (⟦generated.interpretation⟧ (point, dualInput))
        (loss.tangentReading dualInput shape) value) :
    Estimates (⟦generated.interpretation⟧ (point, dualInput)) (loss.primalReading dualInput shape)
      (loss.tangentReading dualInput shape)
      ((LossData.bind (environment := environment) (firstType := firstType) loss continuation
        generated).dual dualInput point).1
      ((LossData.bind (environment := environment) (firstType := firstType) loss continuation
        generated).dual dualInput point).2 := by
  obtain ⟨primalValue, primalIntegral⟩ := primalFiber
  obtain ⟨tangentValue, tangentIntegral⟩ := tangentFiber
  show Estimates _ _ _ (signedIntegral _ _) (signedIntegral _ _)
  rw [signedIntegral_eq (loss.primalReading_measurable dualInput shape) primalIntegral,
    signedIntegral_eq (loss.tangentReading_measurable dualInput shape) tangentIntegral]
  exact ⟨primalIntegral, tangentIntegral⟩

/-- A row of continuation runs, one at each entry a source drew, estimates the
sum of the entries' readings under the bind's loss data when the continuation's
generated law estimates the dual at each entry's point. Each run is independent
of the rest, and its readings are the continuation's scaled by its entry's
weight jet. -/
theorem runEntries_estimates {first ty : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {shape : ReadoutShape}
    (loss : LossData context result) (bound : LossData context firstType)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape)
    (dualInput : Env base (dualCtx context)) :
    (count : Nat) → (entries : (entriesTy (entryTy first) count).denote base) →
    ReadoutShape.entriesEach (fun point =>
      Estimates (⟦generated.interpretation⟧ (point, dualInput))
        (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
        (bound.dual dualInput point).1 (bound.dual dualInput point).2) count entries →
    Estimates (⟦(Generated.runEntries (environment := environment) (firstType := firstType)
        generated count).interpretation⟧ (entries, dualInput))
      (loss.entriesPrimal dualInput (entriesBlocksWidth shape.width count))
      (loss.entriesTangent dualInput (entriesBlocksWidth shape.width count))
      (bound.entriesPrimal dualInput count entries)
      (bound.entriesTangent dualInput count entries)
  | 0, _, _ => Estimates.dirac _ (loss.entriesPrimal_measurable dualInput 0)
      (loss.entriesTangent_measurable dualInput 0)
  | count + 1, entries, each => by
      have rest := runEntries_estimates (environment := environment) (firstType := firstType)
        loss bound generated dualInput count entries.2 each.2
      have first := each.1.linear entries.1.2.1 entries.1.2.2
      let outer := (entries.2, entries.1.1, entries, dualInput)
      have valueEqual : bound.entriesPrimal dualInput (count + 1)
          entries = add (mul entries.1.2.1 (bound.dual dualInput
            entries.1.1).1) (bound.entriesPrimal dualInput count
              entries.2) :=
        congrArg (fun value => add value _) (mul_comm _ _)
      have slopeEqual : bound.entriesTangent dualInput (count + 1)
          entries = add (add (mul entries.1.2.2 (bound.dual dualInput
            entries.1.1).1) (mul entries.1.2.1 (bound.dual dualInput
              entries.1.1).2)) (bound.entriesTangent dualInput count
                entries.2) := by
        show add (add (mul _ entries.1.2.1) (mul _ entries.1.2.2)) _ = _
        rw [mul_comm _ entries.1.2.1, mul_comm _ entries.1.2.2, add_comm (mul entries.1.2.1 _)]
      rw [valueEqual, slopeEqual]
      simp only [Generated.runEntries, Interpretation.kernel, Interpretation.bind,
        Interpretation.ret]
      rw [Meaning.ret_bind_apply, Meaning.bind_apply, Interpretation.rename_apply, skipPair_eval]
      refine Estimates.independent _ (⟦(Generated.runEntries (environment := environment)
          (firstType := firstType) generated count).interpretation⟧ (entries.2, dualInput)) _
        (fun output rest => (rowValue shape count).eval base
          (rowEvidence environment firstType result shape count).pure
          (rest, entries.2, output, entries.1.1, entries, dualInput))
        (fun output => MeasurableMap.comp
          (rowEvidence environment firstType result shape count).measurable
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ _ (entries.2, output, entries.1.1, entries, dualInput))))
        (fun output => ?_) (Interpretation.probability _ _) (Interpretation.probability _ _)
        (loss.entriesPrimal_measurable dualInput _) (loss.entriesTangent_measurable dualInput _)
        (fun output rest => ?_) (fun output rest => ?_) first rest
      · rw [Kernel.precomp_apply, Meaning.ret_bind_apply, bind_return_apply,
          Interpretation.rename_apply, skipEntry_eval]
        rfl
      · rw [rowValue_eval environment firstType result shape count]
        refine (loss.entriesPrimal_append dualInput rest shape.width _).trans ?_
        rw [loss.entriesPrimal_asEntries, loss.primalReading_scale]
      · rw [rowValue_eval environment firstType result shape count]
        refine (loss.entriesTangent_append dualInput rest shape.width _).trans ?_
        rw [loss.entriesTangent_asEntries, loss.tangentReading_scale]

/-- The generated side of a bind whose source delivers a point and whose
continuation delivers a point: today's product rule on one fiber. -/
theorem bind_point_point_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : Interpretation environment firstType sourceCode}
    {continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceGenerated : Generated environment firstType}
    {continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (⟦sourceGenerated.interpretation⟧ dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).primalReading dualInput .point)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).tangentReading dualInput .point) value slope) :
    Estimates (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      (loss.primalReading dualInput (ReadoutShape.point.bind .point))
      (loss.tangentReading dualInput (ReadoutShape.point.bind .point)) value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  simp only [Interpretation.kernel, Generated.bind, Interpretation.bind, Interpretation.ret]
    at primalSize tangentSize ⊢
  rw [Meaning.bind_apply] at primalSize tangentSize ⊢
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.primalReading_measurable dualInput _)] at primalSize
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.tangentReading_measurable dualInput _)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReading_measurable dualInput _)
    (loss.tangentReading_measurable dualInput _) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun point fibers => ?_) estimates
  rw [Kernel.precomp_apply, Meaning.ret_bind_apply, bind_return_apply,
    Estimates.map_iff _ _ _ (loss.primalReading_measurable dualInput _)
      (loss.tangentReading_measurable dualInput _),
    Interpretation.rename_apply, skipPair_eval]
  have fiber := fiber_estimates (environment := environment) (firstType := firstType)
    loss.toLossData continuation continuationGenerated dualInput point.1 fibers.1 fibers.2
  have primalEqual : (Loss.bind (environment := environment) (firstType := firstType) loss
      continuation continuationGenerated continuationSound).primalReading dualInput .point point =
      mul point.2.1 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual dualInput
        point.1).1 :=
    mul_comm _ _
  have tangentEqual : (Loss.bind (environment := environment) (firstType := firstType) loss
      continuation continuationGenerated continuationSound).tangentReading dualInput .point point =
      add (mul point.2.2 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual dualInput
        point.1).1) (mul point.2.1 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual
          dualInput point.1).2) := by
    show add (mul _ point.2.1) (mul _ point.2.2) = _
    rw [add_comm, mul_comm _ point.2.1, mul_comm _ point.2.2]
    rfl
  rw [primalEqual, tangentEqual]
  refine (fiber.linear point.2.1 point.2.2).congr (fun outcome => ?_) (fun outcome => ?_)
  · exact mul_swap _ _ _
  · exact jet_scale _ _ _ _ _ _

/-- The generated side of a bind whose source delivers a point and whose
continuation delivers entries: every entry's jet is scaled by the source's. -/
theorem bind_point_terms_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : Interpretation environment firstType sourceCode}
    {continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode} {count : Nat}
    {sourceGenerated : Generated environment firstType}
    {continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result
      (.terms count)}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (⟦sourceGenerated.interpretation⟧ dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).primalReading dualInput .point)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).tangentReading dualInput .point) value slope) :
    Estimates (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      (loss.primalReading dualInput (ReadoutShape.point.bind (.terms count)))
      (loss.tangentReading dualInput (ReadoutShape.point.bind (.terms count))) value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  simp only [Interpretation.kernel, Generated.bind, Interpretation.bind, Interpretation.ret]
    at primalSize tangentSize ⊢
  rw [Meaning.bind_apply] at primalSize tangentSize ⊢
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.primalReading_measurable dualInput _)] at primalSize
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.tangentReading_measurable dualInput _)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReading_measurable dualInput _)
    (loss.tangentReading_measurable dualInput _) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun point fibers => ?_) estimates
  rw [Kernel.precomp_apply, Meaning.ret_bind_apply, bind_return_apply,
    Estimates.map_iff _ _ _ (loss.primalReading_measurable dualInput _)
      (loss.tangentReading_measurable dualInput _),
    Interpretation.rename_apply, skipPair_eval]
  have fiber := fiber_estimates (environment := environment) (firstType := firstType)
    loss.toLossData continuation continuationGenerated dualInput point.1 fibers.1 fibers.2
  have primalEqual : (Loss.bind (environment := environment) (firstType := firstType) loss
      continuation continuationGenerated continuationSound).primalReading dualInput .point point =
      mul point.2.1 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual dualInput
        point.1).1 :=
    mul_comm _ _
  have tangentEqual : (Loss.bind (environment := environment) (firstType := firstType) loss
      continuation continuationGenerated continuationSound).tangentReading dualInput .point point =
      add (mul point.2.2 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual dualInput
        point.1).1) (mul point.2.1 ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated).dual
          dualInput point.1).2) := by
    show add (mul _ point.2.1) (mul _ point.2.2) = _
    rw [add_comm, mul_comm _ point.2.1, mul_comm _ point.2.2]
    rfl
  rw [primalEqual, tangentEqual]
  let returned := FirstOrderContext.cons (entries_firstOrder (entry_firstOrder result) count)
    (FirstOrderContext.cons (dual_firstOrder firstType)
      (FirstOrderContext.cons (entry_firstOrder firstType) (dual_firstOrderContext environment)))
  have weightEvidence : ValueEvidence returned jetFirstOrder
      (.projectSecond (.var (.tail (.tail .head)))) :=
    ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder firstType) (rightType := jetFirstOrder)
      (ValueMeasurable.var returned (.tail (.tail .head)))⟩
  have entriesEvidence : ValueEvidence returned
      (entries_firstOrder (entry_firstOrder result) count) (.var .head) :=
    ⟨_, ValueMeasurable.var returned .head⟩
  refine (fiber.linear point.2.1 point.2.2).congr (fun outcome => ?_) (fun outcome => ?_)
  · exact (loss.entriesPrimal_scale dualInput point.2 count outcome).symm.trans
      (congrArg (loss.entriesPrimal dualInput count)
        (scaleEntries_eval (result := result) weightEvidence (outcome, point.1, point, dualInput)
          count entriesEvidence _).symm)
  · exact (loss.entriesTangent_scale dualInput point.2 count outcome).symm.trans
      (congrArg (loss.entriesTangent dualInput count)
        (scaleEntries_eval (result := result) weightEvidence (outcome, point.1, point, dualInput)
          count entriesEvidence _).symm)

/-- The generated side of a bind whose source delivers entries: the row of
continuation runs, one at each entry. -/
theorem bind_terms_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : Interpretation environment firstType sourceCode}
    {continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode} {count : Nat} {continuationShape : ReadoutShape}
    {sourceGenerated : Generated environment firstType (.terms count)}
    {continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result
      continuationShape}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (⟦sourceGenerated.interpretation⟧ dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).primalReading dualInput (.terms count))
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound).tangentReading dualInput (.terms count))
      value slope) :
    Estimates (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      (loss.primalReading dualInput ((ReadoutShape.terms count).bind continuationShape))
      (loss.tangentReading dualInput ((ReadoutShape.terms count).bind continuationShape))
      value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  simp only [Interpretation.kernel, Generated.bind, Interpretation.bind]
    at primalSize tangentSize ⊢
  rw [Meaning.bind_apply] at primalSize tangentSize ⊢
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.primalReading_measurable dualInput _)] at primalSize
  rw [Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
    (loss.tangentReading_measurable dualInput _)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReading_measurable dualInput _)
    (loss.tangentReading_measurable dualInput _) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun entries fibers => ?_)
    estimates
  rw [Kernel.precomp_apply]
  exact runEntries_estimates (environment := environment) (firstType := firstType)
    loss.toLossData (LossData.bind (environment := environment) (firstType := firstType)
      loss.toLossData continuation continuationGenerated) continuationGenerated dualInput count
    entries (ReadoutShape.entriesEach_zip (fun point primal tangent =>
      fiber_estimates (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated dualInput point primal tangent) count entries
      fibers.1 fibers.2)

/-- A bind is sound given a sound continuation, a source sound against the
loss the bind hands it, and the integrability of both binds at every related
curve in the loss's domain. Fubini moves the loss through the source bind. On
the generated side, a point source scales the continuation's readout means by
its weight jet, which is the product rule the generated code applies, and a
source of entries runs the continuation independently at each entry and adds
the scaled means. -/
@[trust_claim] theorem bind {first ty : Ty} {left right : Grade} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {source : Interpretation environment firstType sourceCode}
    {continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode} {sourceShape continuationShape : ReadoutShape}
    {sourceGenerated : Generated environment firstType sourceShape}
    {continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result
      continuationShape}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    (sourceSound : Sound source sourceGenerated
      (Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound))
    (integrable : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      BindIntegrable source continuation sourceGenerated continuationGenerated loss.toLossData
        curve dualInput side) :
    Sound (Interpretation.bind source continuation)
      (Generated.bind sourceGenerated continuationGenerated) loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ := sourceSound curve dualInput related inside
  have premises := integrable curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near premises.source_size
    refine ⟨radius, positive, fun step small => ?_⟩
    obtain ⟨outer, size⟩ := holds step small
    have kernelAt := Meaning.bind_apply source.meaning continuation.meaning
      (curve (side.along step))
    change HasRealIntegral ((source.meaning.bind continuation.meaning).kernel (curve (side.along step))) _ _
    change ENNReal.Finite (lintegral ((source.meaning.bind continuation.meaning).kernel
      (curve (side.along step))) _) at size
    rw [kernelAt] at size ⊢
    refine Problib.Inference.Derivative.Continuous.hasRealIntegral_bind _ _ (loss.value_measurable (curve (side.along step)))
      ((Problib.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
        (loss.value_measurable (curve (side.along step)))).mp size)
      ((Problib.Inference.Derivative.Continuous.ae_hasRealIntegral_of_sizeFinite_bind _ _
        (loss.value_measurable (curve (side.along step))) size).mono fun point fiber => ?_) outer
    obtain ⟨value, integral⟩ := fiber
    replace integral : HasRealIntegral (⟦continuation⟧ (point, curve (side.along step)))
        (loss.value (curve (side.along step))) value := integral
    show HasRealIntegral _ _ (signedIntegral (⟦continuation⟧ (point, curve (side.along step)))
      (loss.value (curve (side.along step))))
    rw [signedIntegral_eq (loss.value_measurable (curve (side.along step))) integral]
    exact integral
  · cases sourceShape with
    | point =>
        cases continuationShape with
        | point => exact bind_point_point_estimates loss continuationSound premises estimates
        | terms count => exact bind_point_terms_estimates loss continuationSound premises estimates
    | terms count => exact bind_terms_estimates loss continuationSound premises estimates

end Sound

/-! ### Normalization -/

/-- A weakened value reads the environment beneath its new binder. -/
theorem weaken_eval {context : Ctx} {bound ty : Ty} (value : context ⊢ ty) (pure : Pure value)
    (weakPure : Pure (value.weaken bound)) (point : bound.denote base) (input : Env base context) :
    (value.weaken bound).eval base weakPure (point, input) = value.eval base pure input := by
  exact (congrFun (Phrase.eval_rename base value (Renaming.weaken bound) weakPure)
    (point, input)).trans (congrArg (value.eval base pure) (Renaming.eval_tail base point input))

/-- The reciprocal of the mass scales a primal readout as the generated
division does. -/
theorem quotient_primal (mass lossValue weight : selection.Carrier) :
    mul (inverse mass) (mul lossValue weight) = mul lossValue (div weight mass) := by
  rw [div_eq_mul_inverse]
  ac_rfl

/-- Dividing a weight jet by an exact mass jet regroups into the quotient rule's
coefficients acting on the readouts. -/
@[trust_claim] theorem quotient_scale {mass massSlope lossValue lossSlope weight weightSlope : selection.Carrier}
    (nonzero : mass ≠ zero) :
    add (mul (neg (div massSlope (mul mass mass))) (mul lossValue weight))
        (mul (inverse mass) (add (mul lossSlope weight) (mul lossValue weightSlope))) =
      add (mul lossSlope (div weight mass))
        (mul lossValue (div (sub (mul weightSlope mass) (mul weight massSlope))
          (mul mass mass))) := by
  have reduce : mul (mul weightSlope mass) (mul (inverse mass) (inverse mass)) =
      mul weightSlope (inverse mass) := by
    calc mul (mul weightSlope mass) (mul (inverse mass) (inverse mass))
        = mul weightSlope (mul (inverse mass) (mul (inverse mass) mass)) := by ac_rfl
      _ = mul weightSlope (inverse mass) := by rw [inverse_mul_cancel nonzero, mul_one]
  simp only [div_eq_mul_inverse, sub_eq_add_neg, inverse_mul nonzero nonzero, add_mul, reduce, mul_add,
    neg_mul, mul_neg]
  ac_rfl

namespace Sound

variable {context : Ctx}

/-- A normalization is sound given a sound source and a mass jet that is exact
along every related curve in the loss's domain: its value is the source's positive mass and its
tangent the mass's derivative. The normalized objective is the source's
objective over the mass, and the quotient rule gives its derivative. -/
@[trust_claim] theorem normalize {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : context ⊢ Measure ty} {source : Interpretation environment result code}
    {generated : Generated environment result} (loss : Loss context result side)
    (sound : Sound source generated loss) (weights : UnnormalizedMass source)
    (mass : dualCtx context ⊢ Jet)
    (massEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder mass)
    (massRelated : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      Related side (ty% ℝ) (fun step => (weights.mass (curve step)).toReal)
        (mass.eval base massEvidence.pure dualInput)) :
    Sound (source.normalize weights.normalizable)
      (generated.normalize mass massEvidence) loss := by
  intro curve dualInput related inside
  obtain ⟨numerator, slope, near, derivative, estimates⟩ := sound curve dualInput related inside
  have massJet : Problib.Inference.Derivative.Continuous.Jet (fun step => (weights.mass (curve step)).toReal)
      (mass.eval base massEvidence.pure dualInput).1
      (mass.eval base massEvidence.pure dualInput).2 side :=
    ⟨(massRelated curve dualInput related inside).1, (massRelated curve dualInput related inside).2⟩
  have nonzero : (mass.eval base massEvidence.pure dualInput).1 ≠ zero := by
    rw [← massJet.base]
    exact NNReal.toReal_ne_zero (weights.positive (curve zero))
  obtain ⟨quotientEstimates, quotientJet⟩ :=
    Estimates.quotient (numerator := numerator) estimates ⟨rfl, derivative⟩ massJet nonzero
  have quotientBase : div (numerator zero) (weights.mass (curve zero)).toReal =
      mul (inverse (mass.eval base massEvidence.pure dualInput).1) (numerator zero) :=
    quotientJet.base
  refine ⟨fun step => div (numerator step) (weights.mass (curve step)).toReal, _, ?_,
    quotientJet.derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := near
    refine ⟨radius, positive, fun step small => ?_⟩
    show HasRealIntegral ((source.meaning.normalize weights.normalizable).kernel
      (curve (side.along step))) _ _
    rw [Meaning.normalize_apply]
    exact Problib.Measure.normalize_hasRealIntegral _ _ _ (weights.total (curve (side.along step)))
      (holds step small)
  · show Estimates _ _ _ (div (numerator zero) (weights.mass (curve zero)).toReal) _
    rw [quotientBase]
    simp only [Interpretation.kernel, Generated.normalize, Interpretation.bind,
      Interpretation.ret]
    rw [bind_return_apply, Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
      (loss.tangentReadout_measurable dualInput)]
    refine quotientEstimates.congr (fun point => ?_) (fun point => ?_)
    · simp only [LossData.primalReadout, Phrase.eval, Var.get, weaken_eval mass massEvidence.pure]
      exact quotient_primal _ _ _
    · simp only [LossData.primalReadout, LossData.tangentReadout, Phrase.eval, Var.get,
        weaken_eval mass massEvidence.pure]
      exact quotient_scale nonzero

end Sound

end RePPL.Ag.Continuous.ADEV
