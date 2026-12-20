module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Code
public import RePPL.Inference.ADEV.Readout
public import Probability.Inference.Derivative.Continuous.Interchange
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Logarithm.Derivative
public import Probability.Analysis.Real.Composition
public import RePPL.Inference.Exact.Mass
public import Probability.Measure.Normalization.Integral
public import RePPL.Ch.Carrier.PAP.Slope
public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim

@[expose] public section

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

Each rule is a specialization of Probability's interchange theorem. A site with a
fixed law (a return, a score, a library call) is its exact case through
`Sound.atom_estimates`: the point mass carries the objective's jet. A uniform
draw is its Leibniz case. The premise is domination of the loss's difference
quotients, each draw's derivative comes from the loss relation, and the
expectation's derivative is derived rather than assumed.

Estimates and jets are Probability's `Inference.Derivative.Continuous` contract. Signed
integrals are relational there, so `signedIntegral` gives the function the bind
rule's loss needs. It agrees with every certified integral and is measurable in
a kernel's input.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Inference.Derivative.Continuous (Estimates)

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
@[trust_claim] theorem signedIntegral_eq {measure : Measure space}
    {integrand : α → selection.Carrier} {value : selection.Carrier}
    (measurable : MeasurableMap space borel integrand)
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
theorem signedIntegral_measurable (kernel : Kernel space target) {integrand : β → selection.Carrier}
    (measurable : MeasurableMap target borel integrand) :
    MeasurableMap space borel fun input => signedIntegral (kernel input) integrand :=
  measurable_sub
    (MeasurableMap.comp toReal_measurable
      (kernel.lintegral_measurable (ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
        measurable)).measurableMap)
    (MeasurableMap.comp toReal_measurable
      (kernel.lintegral_measurable (ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
        (MeasurableMap.comp neg_measurable measurable))).measurableMap)

end SignedIntegral

variable {side : Side}

/-! ### Losses and the relation -/

/-- A premise that holds at every dual environment related to a curve that
stays in the domain near zero. -/
def AlongRelated (context : Ctx) (domain : Env base context → Prop)
    (property : (selection.Carrier → Env base context) →
      Env base (Dual.Core.dualCtx context) →
      Prop)
    (side : Side := .two) : Prop :=
  ∀ (curve : selection.Carrier → Env base context)
    (dualInput : Env base (Dual.Core.dualCtx context)),
    Dual.Relation.EnvRelated side context curve dualInput →
      NearZeroOn side (fun step => domain (curve step)) →
      property curve dualInput

/-- The data of a loss on the results of code at a context: a measurable real
reading of each result in each environment, a measurable jet reading of each
dual result in each dual environment, and the domain of environments it is asked
about. A fold builds this data from syntax and from its children's nodes, and
proves the relation below separately. -/
@[trust_claim] structure LossData (context : Ctx) {ty : Ty} (result : FirstOrder ty) : Type where
  value : Env base context → ty.denote base → selection.Carrier
  dual : Env base (Dual.Core.dualCtx context) → (Dual.Core.dualTy ty).denote base →
    selection.Carrier × selection.Carrier
  value_measurable : ∀ input, MeasurableMap result.space borel (value input)
  dual_measurable : ∀ input,
    MeasurableMap (Dual.Core.dual_firstOrder result).space (Space.product borel borel) (dual input)
  domain : Env base context → Prop

/-- The dual reads the value's jets along curves related at the selected side
that stay in the domain near zero on that side. -/
@[trust_claim] def LossData.Related {context : Ctx} {ty : Ty} {result : FirstOrder ty}
    (data : LossData context result) (side : Side := .two) : Prop :=
  AlongRelated (side := side) context data.domain fun curve dualInput =>
    ∀ (outcome : selection.Carrier → ty.denote base)
      (dualOutcome : (Dual.Core.dualTy ty).denote base),
      Dual.Relation.Related side ty outcome dualOutcome →
        (data.value (curve zero) (outcome zero) = (data.dual dualInput dualOutcome).1 ∧
          HasDerivativeOn side (fun step => data.value (curve step) (outcome step)) zero
            (data.dual dualInput dualOutcome).2)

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
    ∀ (outcome : selection.Carrier → ty.denote base) (dualOutcome : (Dual.Core.dualTy ty).denote base),
      Dual.Relation.Related side ty outcome dualOutcome →
        (value (curve zero) (outcome zero) = (dual dualInput dualOutcome).1 ∧
          HasDerivativeOn side (fun step => value (curve step) (outcome step)) zero
            (dual dualInput dualOutcome).2)

namespace LossData

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- The weighted primal: the loss's value jet times the weight's value. -/
noncomputable def primalReadout (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context))
    (outcome : (Dual.Core.dualTy ty).denote base × Dual.Core.Jet.denote base) : selection.Carrier :=
  mul (loss.dual dualInput outcome.1).1 outcome.2.1.val

/-- The weighted tangent: the product rule on the loss's jet and the weight's. -/
noncomputable def tangentReadout (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context))
    (outcome : (Dual.Core.dualTy ty).denote base × Dual.Core.Jet.denote base) : selection.Carrier :=
  add (mul (loss.dual dualInput outcome.1).2 outcome.2.1.val)
    (mul (loss.dual dualInput outcome.1).1 outcome.2.2.val)

theorem primalReadout_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    MeasurableMap
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)) borel
      (loss.primalReadout dualInput) :=
  measurable_mul
    (MeasurableMap.comp (Space.first_measurable _ _)
      (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
    (MeasurableMap.comp (real_inclusion_measurable .all)
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))

theorem tangentReadout_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    MeasurableMap
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)) borel
      (loss.tangentReadout dualInput) :=
  measurable_add
    (measurable_mul
      (MeasurableMap.comp (Space.second_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
      (MeasurableMap.comp (real_inclusion_measurable .all)
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))))
    (measurable_mul
      (MeasurableMap.comp (Space.first_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first_measurable _ _)))
      (MeasurableMap.comp (real_inclusion_measurable .all)
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))

/-- The weighted primal summed over a count of entries. -/
noncomputable def entriesPrimal (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      (Code.entriesTy (.product (Dual.Core.dualTy ty) Dual.Core.Jet) count).denote base →
      selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.primalReadout dualInput entries.1) (loss.entriesPrimal dualInput count entries.2)

/-- The weighted tangent summed over a count of entries. -/
noncomputable def entriesTangent (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      (Code.entriesTy (.product (Dual.Core.dualTy ty) Dual.Core.Jet) count).denote base →
      selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.tangentReadout dualInput entries.1) (loss.entriesTangent dualInput count entries.2)

theorem entriesPrimal_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      MeasurableMap
        (Code.entries_firstOrder (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)
          count).space
        borel (loss.entriesPrimal dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 =>
      measurable_add
        (MeasurableMap.comp (loss.primalReadout_measurable dualInput) (Space.first_measurable _ _))
        (MeasurableMap.comp (loss.entriesPrimal_measurable dualInput count)
          (Space.second_measurable _ _))

theorem entriesTangent_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      MeasurableMap
        (Code.entries_firstOrder (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)
          count).space
        borel (loss.entriesTangent dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 =>
      measurable_add
        (MeasurableMap.comp (loss.tangentReadout_measurable dualInput) (Space.first_measurable _ _))
        (MeasurableMap.comp (loss.entriesTangent_measurable dualInput count)
          (Space.second_measurable _ _))

/-- The primal reading of what a shape delivers: the weighted primal at a
point, and the sum of the entries' weighted primals at terms. -/
@[reducible] noncomputable def primalReading (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) → (shape.outputTy ty).denote base → selection.Carrier
  | .point => loss.primalReadout dualInput
  | .terms count => loss.entriesPrimal dualInput count

/-- The tangent reading of what a shape delivers: the weighted tangent at a
point, and the sum of the entries' weighted tangents at terms. -/
@[reducible] noncomputable def tangentReading (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) → (shape.outputTy ty).denote base → selection.Carrier
  | .point => loss.tangentReadout dualInput
  | .terms count => loss.entriesTangent dualInput count

theorem primalReading_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) →
      MeasurableMap (shape.output_firstOrder result).space borel
        (loss.primalReading dualInput shape)
  | .point => loss.primalReadout_measurable dualInput
  | .terms count => loss.entriesPrimal_measurable dualInput count

theorem tangentReading_measurable (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) →
      MeasurableMap (shape.output_firstOrder result).space borel
        (loss.tangentReading dualInput shape)
  | .point => loss.tangentReadout_measurable dualInput
  | .terms count => loss.entriesTangent_measurable dualInput count

/-- Loss data read beneath one more binder, which it ignores. -/
@[trust_claim] def weaken (loss : LossData context result) (bound : Ty) :
    LossData (bound :: context) result where
  value input := loss.value input.2
  dual input := loss.dual input.2
  value_measurable input := loss.value_measurable input.2
  dual_measurable input := loss.dual_measurable input.2
  domain input := loss.domain input.2

theorem weaken_entriesPrimal (loss : LossData context result) (bound : Ty)
    (dualInput : Env base (Dual.Core.dualCtx (bound :: context))) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy ty) count).denote base) →
      (loss.weaken bound).entriesPrimal dualInput count entries =
        loss.entriesPrimal dualInput.2 count entries
  | 0, _ => rfl
  | count + 1, entries =>
      congrArg (add _) (weaken_entriesPrimal loss bound dualInput count entries.2)

theorem weaken_entriesTangent (loss : LossData context result) (bound : Ty)
    (dualInput : Env base (Dual.Core.dualCtx (bound :: context))) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy ty) count).denote base) →
      (loss.weaken bound).entriesTangent dualInput count entries =
        loss.entriesTangent dualInput.2 count entries
  | 0, _ => rfl
  | count + 1, entries =>
      congrArg (add _) (weaken_entriesTangent loss bound dualInput count entries.2)

/-- A loss beneath a bound variable reads what a shape delivers as the loss
reads it at the rest of the dual environment. -/
theorem weaken_estimates (loss : LossData context result) (bound : Ty)
    {dualInput : Env base (Dual.Core.dualCtx (bound :: context))} {shape : Code.ReadoutShape}
    {measure : Measure (FirstOrder.space (shape.output_firstOrder result))}
    {value slope : selection.Carrier}
    (estimates : Estimates measure ((loss.weaken bound).primalReading dualInput shape)
      ((loss.weaken bound).tangentReading dualInput shape) value slope) :
    Estimates measure (loss.primalReading dualInput.2 shape) (loss.tangentReading dualInput.2 shape)
      value slope := by
  cases shape with
  | point => exact estimates
  | terms count =>
      exact estimates.congr (weaken_entriesPrimal loss bound dualInput count)
        (weaken_entriesTangent loss bound dualInput count)

end LossData

namespace Loss

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- A loss read beneath one more binder, which it ignores. -/
def weaken (loss : Loss context result side) (bound : Ty) :
    Loss (bound :: context) result side where
  toLossData := loss.toLossData.weaken bound
  related curve dualInput related inside := loss.related (fun step => (curve step).2) dualInput.2
    related.2 inside

/-- The identity loss on a real result, asked about a domain of environments,
every environment by default. Its objective is the result's mean, and its
readouts are the generated result jet scaled by the weight jet. -/
@[trust_claim] def identity (context : Ctx) (domain : Env base context → Prop := fun _ => True)
    (side : Side := .two) : Loss context (.real .all) side where
  value _ outcome := outcome.val
  dual _ dualOutcome := (dualOutcome.1.val, dualOutcome.2.val)
  value_measurable _ := real_inclusion_measurable .all
  dual_measurable _ := Space.pair_measurable
    (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
    (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _))
  domain := domain
  related _ _ _ _ _ _ outcomeRelated := ⟨outcomeRelated.1, outcomeRelated.2⟩

end Loss

/-- A generated program is sound for its source against a loss, on the loss's
domain. At every dual environment related to a curve of source environments
that stays in the domain near zero, the source's expectation of the loss is
certified near zero, it has a derivative at zero on the selected side, and the generated law
estimates the weighted readouts with the expectation's value and derivative at
zero. The domain of every environment asks this along every related curve. -/
def Sound {context : Ctx} {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {shape : Code.ReadoutShape} {code : Code context grade ty}
    (source : FirstOrderInterpretation environment result code)
    (generated : Code.Generated environment result shape) (loss : Loss context result side) :
    Prop :=
  AlongRelated (side := side) context loss.domain fun curve dualInput =>
    ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
      NearZeroOn side (fun step =>
          HasRealIntegral ((source).kernel (curve step)) (loss.value (curve step))
            (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        Estimates ((generated.interpretation).kernel dualInput) (loss.primalReading dualInput shape)
          (loss.tangentReading dualInput shape) (objective zero) slope

/-! ### Kernels of generated programs -/

/-- Binding a program into a returned pure value pushes its law forward. -/
theorem bind_return_apply {context : Ctx} {first ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (firstType : FirstOrder first)
    {result : FirstOrder ty} {code : Code context grade first} (value : (context, first) ⊢ ty)
    (pure : Pure value)
    (reading : FirstOrderInterpretation environment result (.bind code (.ret value)))
    (input : Env base context) :
    reading.kernel input =
      ((reading.source (a := firstType)).kernel input).map
        (fun point => value.eval base pure (point, input))
        (MeasurableMap.comp
          (Evidence.valueMeasurable (FirstOrderContext.cons firstType environment) result value
            pure)
          (Space.pair_measurable (MeasurableMap.identity firstType.space)
            (MeasurableMap.constant firstType.space environment.space input))) :=
  FirstOrderInterpretation.kernel_bind_ret firstType pure reading
    (FirstOrderInterpretation.ret pure) input _

/-! ### Library calls -/

/-! ### The rules -/

namespace Sound

variable {context : Ctx}

/-- The unit weight leaves the loss's value as it is. -/
theorem unit_primal (value : selection.Carrier) : mul value (base.rat 1) = value := by
  have one : base.rat 1 = one := ofRat_one
  rw [one, mul_one]

/-- The unit weight's zero tangent leaves the loss's tangent as it is. -/
theorem unit_tangent (value slope : selection.Carrier) :
    add slope (mul value (base.rat 0)) = slope := by
  have nothing : base.rat 0 = zero := ofRat_zero
  rw [nothing, mul_zero, add_zero]

/-- A point mass estimates an objective whose jet its readouts carry. This is
the interchange theorem's exact case, and every site with a fixed law is an
instance. -/
@[trust_claim] theorem atom_estimates {ty : Ty} {result : FirstOrder ty}
    (loss : LossData context result) (dualInput : Env base (Dual.Core.dualCtx context))
    (atom : (Dual.Core.dualTy ty).denote base × Dual.Core.Jet.denote base)
    {objective : selection.Carrier → selection.Carrier}
    (jet : Probability.Inference.Derivative.Continuous.Jet objective
      (loss.primalReadout dualInput atom) (loss.tangentReadout dualInput atom) side) :
    Estimates
      (Measure.dirac
        (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)) atom)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) (objective zero)
      (loss.tangentReadout dualInput atom) :=
  (Estimates.interchange_dirac atom (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput) jet).1

/-- At the unit weight the readouts are the loss's jet, so a point mass at a
dual outcome estimates the objective the loss relates to that jet. -/
@[trust_claim] theorem unit_estimates {ty : Ty} {result : FirstOrder ty}
    (loss : LossData context result) (dualInput : Env base (Dual.Core.dualCtx context))
    (outcome : (Dual.Core.dualTy ty).denote base)
    {objective : selection.Carrier → selection.Carrier}
    (jet : Probability.Inference.Derivative.Continuous.Jet objective (loss.dual dualInput outcome).1
      (loss.dual dualInput outcome).2 side) :
    Estimates
      (Measure.dirac
        (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder))
        (outcome, Code.unitJetValue))
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) (objective zero)
      (loss.dual dualInput outcome).2 := by
  have slope : loss.tangentReadout dualInput (outcome, Code.unitJetValue) =
      (loss.dual dualInput outcome).2 := by
    show add (mul _ (base.rat 1)) (mul _ (base.rat 0)) = _
    rw [unit_primal, unit_tangent]
  have estimates := atom_estimates loss dualInput (outcome, Code.unitJetValue)
    (objective := objective)
    ⟨by show _ = mul _ (base.rat 1); rw [unit_primal]; exact jet.base,
      by rw [slope]; exact jet.derivative⟩
  rwa [slope] at estimates

/-- A return is sound wherever its value is admissible: the dual value is
related to the value's curve, and the loss carries the relation to the jet the
point mass estimates. -/
@[trust_claim] theorem ret {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty) (pure : Pure value)
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Admissibility.Admissible side value pure (curve zero)) :
    Sound
      (FirstOrderInterpretation.ret (e := environment) (o := result) (value := value)
        pure)
      (Code.Generated.ret (environment := environment) value pure) loss := by
  intro curve dualInput related inside
  have valueRelated := Dual.dualValue_related value pure related
    (admissible curve dualInput related inside)
  have lossRelated := loss.related curve dualInput related inside _ _ valueRelated
  refine ⟨fun step => loss.value (curve step) (value.eval base pure (curve step)),
    (loss.dual dualInput ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) dualInput)).2,
    ⟨one, one_positive, fun step _ => by
      dsimp only
      rw [FirstOrderInterpretation.kernel_ret_eval pure]
      exact Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
        (loss.value_measurable (curve (side.along step)))⟩, lossRelated.2, ?_⟩
  rw [Code.Generated.ret_kernel]
  exact unit_estimates loss.toLossData dualInput _
    (objective := fun step =>
      loss.value (curve step) (value.eval base pure (curve step)))
    ⟨lossRelated.1, lossRelated.2⟩

/-- Grade inclusion keeps the source kernel, so it keeps soundness. -/
@[trust_claim] theorem lift {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : context ⊢ Prob ty}
    {source : FirstOrderInterpretation environment result code} {shape : Code.ReadoutShape}
    {generated : Code.Generated environment result shape} {loss : Loss context result side}
    (sound : Sound source generated loss) :
    Sound (FirstOrderInterpretation.lift source) generated loss := by
  simpa only [Sound, FirstOrderInterpretation.kernel_lift_apply] using sound

/-- A score is sound wherever its weight is admissible. The source weights the
unit by the weight, and the product rule on the weight's jet and the loss's
jet at the unit is the generated readouts' mean. -/
@[trust_claim] theorem score {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
    (pure : Pure weight)
    (loss : Loss context FirstOrder.unit side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Admissibility.Admissible side weight pure (curve zero)) :
    Sound (FirstOrderInterpretation.score (weight := weight) pure)
      (Code.Generated.score (environment := environment) weight pure) loss := by
  intro curve dualInput related inside
  have weightRelated := Dual.dualValue_related weight pure related
    (admissible curve dualInput related inside)
  have unitRelated : Dual.Relation.Related side .unit (fun _ => ()) () :=
    ⟨Dual.Relation.LocallyConstant.const (), rfl⟩
  have lossRelated := loss.related curve dualInput related inside _ _ unitRelated
  let weightJet := (Dual.Core.dualValue weight).eval base (Dual.Core.dualValue_pure pure) dualInput
  let lossJet := loss.dual dualInput ()
  have weightAtZero : (weight.eval base pure (curve zero)).val = weightJet.1.val :=
    weightRelated.1
  have lossAtZero : loss.value (curve zero) () = lossJet.1 := lossRelated.1
  have derivative := hasDerivativeOn_mul weightRelated.2 lossRelated.2
  simp only [] at derivative
  rw [weightAtZero, lossAtZero] at derivative
  refine ⟨fun step =>
      mul (weight.eval base pure (curve step)).val (loss.value (curve step) ()),
    add (mul lossJet.2 weightJet.1.val) (mul lossJet.1 weightJet.2.val),
    ⟨one, one_positive, fun step _ => ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [FirstOrderInterpretation.kernel_score_apply _ pure]
    exact smul_hasRealIntegral _ _ _
      (Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
        (loss.value_measurable (curve (side.along step))))
  · rw [add_comm, mul_comm lossJet.2, mul_comm lossJet.1]
    exact derivative
  · rw [Code.Generated.score_kernel]
    refine atom_estimates (side := side) loss.toLossData dualInput
      ((), Dual.embedJet (Dual.projectJet weightJet))
      (objective := fun step =>
        mul (weight.eval base pure (curve step)).val (loss.value (curve step) ()))
      ⟨?_, ?_⟩
    · show mul (weight.eval base pure (curve zero)).val
          (loss.value (curve zero) ()) = mul lossJet.1 weightJet.1.val
      rw [weightAtZero, lossAtZero, mul_comm]
    · show HasDerivativeOn side _ zero
        (add (mul lossJet.2 weightJet.1.val) (mul lossJet.1 weightJet.2.val))
      rw [add_comm, mul_comm lossJet.2, mul_comm lossJet.1]
      exact derivative

/-- A uniform draw is sound wherever the loss's difference quotients along the
curve are dominated. The draw carries no tangent, so each draw's derivative is
the loss's tangent, which the loss relation supplies, and the interchange
theorem's Leibniz case makes its mean the derivative of the expectation. -/
@[trust_claim] theorem uniform (environment : FirstOrderContext context)
    (loss : Loss context (.real .unitInterval) side)
    (dominated : AlongRelated (side := side) context loss.domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
          HasDominatedDifferenceQuotients family zero side) :
    Sound (FirstOrderInterpretation.uniform (e := environment)) (Code.Generated.uniform environment)
      loss := by
  intro curve dualInput related inside
  obtain ⟨family, integrand, bounded⟩ := dominated curve dualInput related inside
  have drawRelated : ∀ draw,
      family.integrand zero draw = (loss.dual dualInput draw).1 ∧
        HasDerivativeOn side (fun step => family.integrand step draw) zero
          (loss.dual dualInput draw).2 := by
    intro draw
    have same : (fun step => family.integrand step draw) =
        fun step => loss.value (curve step) draw := funext fun step => integrand step draw
    rw [integrand zero draw, same]
    exact loss.related curve dualInput related inside (fun _ => draw) draw
      ⟨Dual.Relation.LocallyConstant.const draw, rfl⟩
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated bounded
    (fun draw => (drawRelated draw).2)
    (MeasurableMap.comp (Space.second_measurable _ _) (loss.dual_measurable dualInput))
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, jet.derivative, ?_⟩
  · dsimp only
    rw [FirstOrderInterpretation.kernel_uniform_apply]
    exact (family.certified (side.along step)).congr (integrand (side.along step))
  · rw [Code.Generated.uniform_kernel]
    simp only [LossData.primalReading, LossData.tangentReading]
    refine (Estimates.map_iff uniform01 (fun draw => (draw, Code.unitJetValue))
        (Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ Code.unitJetValue))
        (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)).mpr
      ?_
    refine ⟨?_, ?_⟩
    · refine (estimates.primalMean.congr fun draw => (drawRelated draw).1).congr fun draw => ?_
      show _ = mul (loss.dual dualInput draw).1 (base.rat 1)
      rw [unit_primal]
    · refine estimates.tangentMean.congr fun draw => ?_
      show _ = add (mul (loss.dual dualInput draw).2 (base.rat 1))
          (mul (loss.dual dualInput draw).1 (base.rat 0))
      rw [unit_primal, unit_tangent]

theorem unary {environment : FirstOrderContext context} {argument result : Ty}
    (op : UnaryOp argument result) (value : context ⊢ argument) (pure : Pure value)
    (loss : Loss context op.result_firstOrder side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Admissibility.Admissible side (.unary op value) pure (curve zero)) :
    Sound
      (FirstOrderInterpretation.ret (e := environment) (value := .unary op value)
        pure)
      (Code.Generated.unary (environment := environment) op value pure) loss :=
  ret (.unary op value) pure loss admissible

theorem nullary (environment : FirstOrderContext context) {result : Ty} (op : NullaryOp result)
    (loss : Loss context op.firstOrder side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Admissibility.Admissible side (.nullary op) rfl (curve zero)) :
    Sound (FirstOrderInterpretation.ret (e := environment) (value := .nullary op) rfl)
      (Code.Generated.nullary environment op) loss := by
  exact ret (.nullary op) rfl loss admissible

/-- A case split is sound wherever its scrutinee is admissible, given sound
branches against the loss beneath the payload. Near zero the scrutinee stays in
the branch its dual names, and both the source and the generated program enter
that branch there. -/
@[trust_claim] theorem sumCases {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty} (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee)
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    {firstSource : FirstOrderInterpretation (FirstOrderContext.cons leftType environment) result
      first}
    {secondSource : FirstOrderInterpretation (FirstOrderContext.cons rightType environment) result
      second}
    {shape : Code.ReadoutShape}
    {firstGenerated : Code.Generated (FirstOrderContext.cons leftType environment) result shape}
    {secondGenerated : Code.Generated (FirstOrderContext.cons rightType environment) result shape}
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Admissibility.Admissible side scrutinee pure (curve zero))
    (firstSound : Sound firstSource firstGenerated (loss.weaken left))
    (secondSound : Sound secondSource secondGenerated (loss.weaken right)) :
    Sound
      (FirstOrderInterpretation.sumCases (e := environment) leftType rightType
        (scrutinee := scrutinee) pure firstSource secondSource)
      (Code.Generated.sumCases (environment := environment) leftType rightType scrutinee
        pure firstGenerated secondGenerated)
      loss := by
  intro curve dualInput related inside
  have scrutineeRelated := Dual.dualValue_related scrutinee pure related
    (admissible curve dualInput related inside)
  have sourceAt : ∀ input,
      (FirstOrderInterpretation.sumCases (e := environment) leftType rightType
            (scrutinee := scrutinee) pure firstSource secondSource).kernel
          input =
        Sum.elim (fun value => (firstSource).kernel (value, input))
          (fun value => (secondSource).kernel (value, input))
          (scrutinee.eval base pure input) := fun input =>
            FirstOrderInterpretation.kernel_sumCases_apply (e := environment) leftType rightType _
              firstSource secondSource pure input
  have generatedAt :
      ((Code.Generated.sumCases (environment := environment) leftType rightType scrutinee
              pure firstGenerated secondGenerated).interpretation).kernel
            dualInput =
          Sum.elim (fun value => (firstGenerated.interpretation).kernel (value, dualInput))
            (fun value => (secondGenerated.interpretation).kernel (value, dualInput))
            ((Dual.Core.dualValue scrutinee).eval base (Dual.Core.dualValue_pure pure) dualInput) :=
    FirstOrderInterpretation.kernel_sumCases_apply
      (e := Dual.Core.dual_firstOrderContext environment) (o := shape.output_firstOrder result)
      (Dual.Core.dual_firstOrder leftType) (Dual.Core.dual_firstOrder rightType) _
      firstGenerated.interpretation secondGenerated.interpretation (Dual.Core.dualValue_pure pure) dualInput
  rw [generatedAt]
  revert scrutineeRelated
  cases (Dual.Core.dualValue scrutinee).eval base (Dual.Core.dualValue_pure pure) dualInput with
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
      have selectedAt : scrutinee.eval base pure (curve (side.along step)) = _ :=
        selected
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
      have selectedAt : scrutinee.eval base pure (curve (side.along step)) = _ :=
        selected
      rw [sourceAt, selectedAt]
      exact integral

end Sound

/-! ### Binds -/

namespace LossData

variable {context : Ctx} {first ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {result : FirstOrder ty} {shape : Code.ReadoutShape}

/-- The loss data a bind hands its source. Its value is the continuation's
expectation of the loss, and its dual is the mean of the continuation's
generated readouts. -/
@[trust_claim] noncomputable def bind (loss : LossData context result)
    {code : Code (first :: context) grade ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      code)
    (generated : Code.Generated (FirstOrderContext.cons firstType environment) result shape) :
    LossData context firstType where
  value input point := signedIntegral ((continuation).kernel (point, input)) (loss.value input)
  dual dualInput point :=
    (signedIntegral ((generated.interpretation).kernel (point, dualInput))
        (loss.primalReading dualInput shape),
      signedIntegral ((generated.interpretation).kernel (point, dualInput))
        (loss.tangentReading dualInput shape))
  domain := loss.domain
  value_measurable input := signedIntegral_measurable
    ((continuation).kernel.precomp (fun point => (point, input))
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input)))
    (loss.value_measurable input)
  dual_measurable dualInput := Space.pair_measurable
    (signedIntegral_measurable
      ((generated.interpretation).kernel.precomp (fun point => (point, dualInput))
        (Space.pair_measurable (MeasurableMap.identity (Dual.Core.dual_firstOrder firstType).space)
          (MeasurableMap.constant (Dual.Core.dual_firstOrder firstType).space
            (Dual.Core.dual_firstOrderContext environment).space dualInput)))
      (loss.primalReading_measurable dualInput shape))
    (signedIntegral_measurable
      ((generated.interpretation).kernel.precomp (fun point => (point, dualInput))
        (Space.pair_measurable (MeasurableMap.identity (Dual.Core.dual_firstOrder firstType).space)
          (MeasurableMap.constant (Dual.Core.dual_firstOrder firstType).space
            (Dual.Core.dual_firstOrderContext environment).space dualInput)))
      (loss.tangentReading_measurable dualInput shape))

/-- The bind's loss data is related when the continuation is sound along every
related curve. -/
@[trust_claim] theorem bind_related (loss : Loss context result side)
    {code : Code (first :: context) grade ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      code)
    (generated : Code.Generated (FirstOrderContext.cons firstType environment) result shape)
    (sound : Sound continuation generated (loss.weaken first)) :
    (loss.toLossData.bind (environment := environment) (firstType := firstType) continuation
        generated).Related
      side := by
  intro curve dualInput related inside outcome dualOutcome outcomeRelated
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound (fun step => (outcome step, curve step)) (dualOutcome, dualInput)
      ⟨outcomeRelated, related⟩ inside
  have agree : Dual.Relation.AgreeNear side
      (fun step =>
        signedIntegral ((continuation).kernel (outcome step, curve step)) (loss.value (curve step)))
      objective := by
    obtain ⟨radius, positive, holds⟩ := near
    exact ⟨radius, positive,
      fun step small => signedIntegral_eq (loss.value_measurable _) (holds step small)⟩
  refine ⟨?_, ?_⟩
  · show signedIntegral ((continuation).kernel (outcome zero, curve zero))
        (loss.value (curve zero)) =
      signedIntegral ((generated.interpretation).kernel (dualOutcome, dualInput))
        (loss.primalReading dualInput shape)
    rw [signedIntegral_eq (loss.primalReading_measurable dualInput shape)
        (LossData.weaken_estimates loss.toLossData first estimates).primalMean]
    exact agree.at_zero
  · show HasDerivativeOn side _ zero
      (signedIntegral ((generated.interpretation).kernel (dualOutcome, dualInput))
        (loss.tangentReading dualInput shape))
    rw [signedIntegral_eq (loss.tangentReading_measurable dualInput shape)
        (LossData.weaken_estimates loss.toLossData first estimates).tangentMean]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)

end LossData

namespace Loss

variable {context : Ctx} {first ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {result : FirstOrder ty} {shape : Code.ReadoutShape}

/-- The loss a bind hands its source: the bind's loss data, related because the
continuation is sound along every related curve. -/
@[trust_claim] noncomputable def bind (loss : Loss context result side)
    {code : Code (first :: context) grade ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      code)
    (generated : Code.Generated (FirstOrderContext.cons firstType environment) result shape)
    (sound : Sound continuation generated (loss.weaken first)) : Loss context firstType side where
  toLossData := loss.toLossData.bind (environment := environment) (firstType := firstType)
    continuation generated
  related := LossData.bind_related loss continuation generated sound

end Loss

/-- Each entry of a row of delivered entries has a dual result with a
property. -/
def _root_.RePPL.Inference.ADEV.Code.ReadoutShape.entriesEach {ty : Ty}
    (holds : (Dual.Core.dualTy ty).denote base → Prop) :
    (count : Nat) → (Code.entriesTy (Code.entryTy ty) count).denote base → Prop
  | 0, _ => True
  | count + 1, entries => holds entries.1.1 ∧ entriesEach holds count entries.2

/-- Every dual result a delivery holds has a property: the one entry's, or each
entry's in a row. -/
def _root_.RePPL.Inference.ADEV.Code.ReadoutShape.EachPoint {ty : Ty}
    (holds : (Dual.Core.dualTy ty).denote base → Prop) :
    (shape : Code.ReadoutShape) → (shape.outputTy ty).denote base → Prop
  | .point, output => holds output.1
  | .terms count, output => Code.ReadoutShape.entriesEach holds count output

/-- Two properties of every entry of a row give a third that follows from
them pointwise. -/
theorem _root_.RePPL.Inference.ADEV.Code.ReadoutShape.entriesEach_zip {ty : Ty}
    {first second third : (Dual.Core.dualTy ty).denote base → Prop}
    (combine : ∀ point, first point → second point → third point) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy ty) count).denote base) →
      Code.ReadoutShape.entriesEach first count entries →
      Code.ReadoutShape.entriesEach second count entries →
      Code.ReadoutShape.entriesEach third count entries
  | 0, _, _, _ => trivial
  | count + 1, entries, ⟨firstHead, firstRest⟩, ⟨secondHead, secondRest⟩ =>
      ⟨combine _ firstHead secondHead, entriesEach_zip combine count entries.2 firstRest secondRest⟩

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
    {sourceShape continuationShape : Code.ReadoutShape}
    (source : FirstOrderInterpretation environment firstType sourceCode)
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode)
    (sourceGenerated : Code.Generated environment firstType sourceShape)
    (continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result
      continuationShape)
    (loss : LossData context result) (curve : selection.Carrier → Env base context)
    (dualInput : Env base (Dual.Core.dualCtx context)) (side : Side := .two) : Prop where
  source_size : NearZeroOn side fun step => ENNReal.Finite
    (lintegral ((FirstOrderInterpretation.bind source continuation).kernel (curve step))
      fun outcome => ENNReal.ofReal (abs (loss.value (curve step) outcome)))
  primal_size : ENNReal.Finite
    (lintegral (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.primalReading dualInput (sourceShape.bind continuationShape) outcome)))
  tangent_size : ENNReal.Finite
    (lintegral (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.tangentReading dualInput (sourceShape.bind continuationShape) outcome)))
  primal_fibers : ((sourceGenerated.interpretation).kernel dualInput).AE
    (sourceShape.EachPoint fun point => ∃ value : selection.Carrier,
      HasRealIntegral ((continuationGenerated.interpretation).kernel (point, dualInput))
        (loss.primalReading dualInput continuationShape) value)
  tangent_fibers : ((sourceGenerated.interpretation).kernel dualInput).AE
    (sourceShape.EachPoint fun point => ∃ value : selection.Carrier,
      HasRealIntegral ((continuationGenerated.interpretation).kernel (point, dualInput))
        (loss.tangentReading dualInput continuationShape) value)

/-- The renaming beneath a generated bind's pair drops the pair. -/
@[trust_claim] theorem skipPair_eval {context : Ctx} {first pair : Ty} (value : first.denote base)
    (pairValue : pair.denote base) (input : Env base (Dual.Core.dualCtx context)) :
    Renaming.eval base (Code.Generated.skipPair (context := context) (first := first) pair)
        (value, pairValue, input) = (value, input) := by
  exact (Renaming.eval_lift base (Renaming.weaken pair) value (pairValue, input)).trans
    (congrArg (Prod.mk value) (Renaming.eval_tail base pairValue input))

/-- Reading the rest of a row beneath the entry it has just run keeps the
rest's input and the dual environment. -/
theorem skipEntry_eval {context : Ctx} {output drawn entries rest : Ty} (value : rest.denote base)
    (outputValue : output.denote base) (drawnValue : drawn.denote base)
    (entriesValue : entries.denote base) (input : Env base (Dual.Core.dualCtx context)) :
    Renaming.eval base
        (Code.Generated.skipEntry (context := context) (output := output) (drawn := drawn)
          (entries := entries) (rest := rest))
        (value, outputValue, drawnValue, entriesValue, input) = (value, input) :=
  (Renaming.eval_lift base
      (Renaming.skip output
        (Renaming.skip drawn (Renaming.weaken (context := Dual.Core.dualCtx context) entries)))
      value (outputValue, drawnValue, entriesValue, input)).trans
    (congrArg (Prod.mk value)
      ((Renaming.eval_skip base
          (Renaming.skip drawn (Renaming.weaken (context := Dual.Core.dualCtx context) entries))
          outputValue (drawnValue, entriesValue, input)).trans
        ((Renaming.eval_skip base (Renaming.weaken (context := Dual.Core.dualCtx context) entries)
            drawnValue (entriesValue, input)).trans
          (Renaming.eval_weaken base entriesValue input))))

/-- Exchange the outer two factors of a triple product. -/
theorem mul_swap (first second third : selection.Carrier) :
    mul first (mul second third) = mul second (mul first third) := by
  rw [← mul_assoc, mul_comm first second, mul_assoc]

/-- Scaling an estimated jet by a weight jet regroups into the product rule
applied inside each readout. -/
@[trust_claim] theorem jet_scale
    (weight weightSlope lossValue lossSlope outcome outcomeSlope : selection.Carrier) :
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
noncomputable def scaleJet (weight jet : Dual.Core.Jet.denote base) : Dual.Core.Jet.denote base :=
  (⟨mul weight.1.val jet.1.val, trivial⟩,
    ⟨add (mul weight.2.val jet.1.val) (mul weight.1.val jet.2.val), trivial⟩)

section EntryValues

variable {ty : Ty}

/-- Every entry of a row of values scaled by one weight jet. -/
noncomputable def scaleEntriesValue (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (Code.entriesTy (Code.entryTy ty) count).denote base →
      (Code.entriesTy (Code.entryTy ty) count).denote base
  | 0, entries => entries
  | count + 1, entries =>
      ((entries.1.1, scaleJet weight entries.1.2), scaleEntriesValue weight count entries.2)

/-- What a shape delivers, scaled by one weight jet. -/
noncomputable def scaleOutputValue (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) → (shape.outputTy ty).denote base → (shape.outputTy ty).denote base
  | .point, output => (output.1, scaleJet weight output.2)
  | .terms count, output => scaleEntriesValue weight count output

/-- What a shape delivers, laid out as a row of entries. -/
def asEntriesValue :
    (shape : Code.ReadoutShape) →
      (shape.outputTy ty).denote base →
      (Code.entriesTy (Code.entryTy ty) shape.width).denote base
  | .point, output => (output, ())
  | .terms _, output => output

/-- A block of entry values followed by a rest. -/
def appendEntriesValue {rest : Nat} :
    (width : Nat) →
      (Code.entriesTy (Code.entryTy ty) width).denote base →
      (Code.entriesTy (Code.entryTy ty) rest).denote base →
      (Code.entriesTy (Code.entryTy ty) (Code.entriesAppendWidth width rest)).denote base
  | 0, _, tail => tail
  | width + 1, block, tail => (block.1, appendEntriesValue width block.2 tail)

end EntryValues

section EntryEval

variable {context : Ctx} {ty : Ty}

/-- A scaled entry evaluates to the entry with its jet scaled. -/
theorem scaleEntry_eval {weight : context ⊢ Dual.Core.Jet} {entry : context ⊢ Code.entryTy ty}
    (weightPure : Pure weight) (entryPure : Pure entry)
    (pure : Pure (Code.scaleEntry weight entry)) (input : Env base context) :
    (Code.scaleEntry weight entry).eval base pure input =
      ((entry.eval base entryPure input).1,
        scaleJet (weight.eval base weightPure input) (entry.eval base entryPure input).2) := by
  simp only [Code.scaleEntry, Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get,
      BinaryOp.eval, Dual.Core.widenValue_eval_val] <;> rfl

theorem scaleEntries_eval {weight : context ⊢ Dual.Core.Jet}
    (total : (Dual.Core.dualTy ty).total = true) (weightPure : Pure weight)
    (input : Env base context) :
    (count : Nat) →
      {entries : context ⊢ Code.entriesTy (Code.entryTy ty) count} →
      (entriesPure : Pure entries) →
      (pure : Pure (Code.scaleEntries weight count entries)) →
      (Code.scaleEntries weight count entries).eval base pure input =
        scaleEntriesValue (weight.eval base weightPure input) count
          (entries.eval base entriesPure input)
  | 0, _, _, _ => rfl
  | count + 1, entries, entriesPure, _ => by
      change Phrase.eval base (Phrase.pair (Code.scaleEntry weight (.projectFirst entries))
        (Code.scaleEntries weight count (.projectSecond entries))) _ input = _
      simp only [phrase_eval]
      refine Prod.ext ?_
        ((scaleEntries_eval total weightPure input count
            (Code.projectSecond_pure (Code.entryTy_total total)
              (Code.entriesTy_total (Code.entryTy_total total) count) entriesPure)
            _).trans
          ?_)
      · simp only [Code.scaleEntry, Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get,
            BinaryOp.eval, Dual.Core.widenValue_eval_val] <;> rfl
      · simp only [phrase_eval] <;> rfl

theorem scaleOutput_eval {weight : context ⊢ Dual.Core.Jet}
    (total : (Dual.Core.dualTy ty).total = true) (weightPure : Pure weight)
    (input : Env base context) :
    (shape : Code.ReadoutShape) →
      {output : context ⊢ shape.outputTy ty} →
      (outputPure : Pure output) →
      (pure : Pure (Code.scaleOutput weight shape output)) →
      (Code.scaleOutput weight shape output).eval base pure input =
        scaleOutputValue (weight.eval base weightPure input) shape
          (output.eval base outputPure input)
  | .point, _, outputPure, pure => scaleEntry_eval weightPure outputPure pure input
  | .terms count, _, outputPure, pure =>
      scaleEntries_eval total weightPure input count outputPure pure

theorem asEntries_eval (input : Env base context) :
    (shape : Code.ReadoutShape) →
      {output : context ⊢ shape.outputTy ty} →
      (outputPure : Pure output) →
      (pure : Pure (Code.asEntries shape output)) →
      (Code.asEntries shape output).eval base pure input =
        asEntriesValue shape (output.eval base outputPure input)
  | .point, output, _, _ => by
      show Phrase.eval base (Phrase.pair output .unit) _ input = _
      simp only [phrase_eval] <;> rfl
  | .terms _, _, _, _ => rfl

theorem appendEntries_eval {rest : Nat} {tail : context ⊢ Code.entriesTy (Code.entryTy ty) rest}
    (total : (Dual.Core.dualTy ty).total = true) (tailPure : Pure tail)
    (input : Env base context) :
    (width : Nat) →
      {block : context ⊢ Code.entriesTy (Code.entryTy ty) width} →
      (blockPure : Pure block) →
      (pure : Pure (Code.appendEntries width block tail)) →
      (Code.appendEntries width block tail).eval base pure input =
        appendEntriesValue width (block.eval base blockPure input) (tail.eval base tailPure input)
  | 0, _, _, _ => rfl
  | width + 1, block, blockPure, _ => by
      change Phrase.eval base (Phrase.pair (.projectFirst block)
        (Code.appendEntries width (.projectSecond block) tail)) _ input = _
      simp only [phrase_eval]
      refine Prod.ext rfl
        ((appendEntries_eval total tailPure input width
            (Code.projectSecond_pure (Code.entryTy_total total)
              (Code.entriesTy_total (Code.entryTy_total total) width) blockPure)
            _).trans
          ?_)
      simp only [phrase_eval] <;> rfl

/-- A row's first entry lays out what the continuation delivered there,
scaled by the entry's weight jet, ahead of the rest of the row. -/
theorem rowValue_eval {first : Ty} (firstTotal : (Dual.Core.dualTy first).total = true)
    (total : (Dual.Core.dualTy ty).total = true) (shape : Code.ReadoutShape) (count : Nat)
    (pure : Pure (Code.rowValue (context := context) (first := first) (ty := ty) shape count))
    (input : Env base (Code.rowCtx context first ty shape count)) :
    (Code.rowValue shape count).eval base pure input =
      appendEntriesValue shape.width
        (asEntriesValue shape (scaleOutputValue input.2.2.2.2.1.1.2 shape input.2.2.1))
        input.1 := by
  have weightPure : Pure (context := Code.rowCtx context first ty shape count)
      (.projectSecond (.projectFirst (.var (.tail (.tail (.tail (.tail .head))))))) :=
    Code.projectSecond_pure firstTotal rfl
      (Code.projectFirst_pure (Code.entryTy_total firstTotal)
        (Code.entriesTy_total (Code.entryTy_total firstTotal) count)
        (Code.var_pure (Code.entriesTy_total (Code.entryTy_total firstTotal) (count + 1)) _))
  have outputPure : Pure (context := Code.rowCtx context first ty shape count)
      (.var (.tail (.tail .head))) :=
    Code.var_pure (Code.ReadoutShape.outputTy_total total shape) _
  have restPure : Pure (context := Code.rowCtx context first ty shape count) (.var .head) :=
    Code.var_pure (Code.entriesTy_total (Code.entryTy_total total) _) _
  have scaled := Code.scaleOutput_pure total weightPure shape outputPure
  have block := Code.asEntries_pure shape scaled
  refine (appendEntries_eval total restPure input shape.width block pure).trans ?_
  rw [asEntries_eval input shape scaled block,
    scaleOutput_eval total weightPure input shape outputPure scaled]
  simp only [phrase_eval, Var.get] <;> rfl

end EntryEval

namespace LossData

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty}

/-- Scaling an entry by a weight jet scales its primal by the weight. -/
theorem primalReadout_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base)
    (entry : (Code.entryTy ty).denote base) :
    loss.primalReadout dualInput (entry.1, scaleJet weight entry.2) =
      mul weight.1.val (loss.primalReadout dualInput entry) :=
  (mul_swap _ _ _).symm

/-- Scaling an entry by a weight jet applies the product rule to its readings. -/
theorem tangentReadout_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base)
    (entry : (Code.entryTy ty).denote base) :
    loss.tangentReadout dualInput (entry.1, scaleJet weight entry.2) =
      add (mul weight.2.val (loss.primalReadout dualInput entry))
        (mul weight.1.val (loss.tangentReadout dualInput entry)) :=
  (jet_scale _ _ _ _ _ _).symm

theorem entriesPrimal_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy ty) count).denote base) →
      loss.entriesPrimal dualInput count (scaleEntriesValue weight count entries) =
        mul weight.1.val (loss.entriesPrimal dualInput count entries)
  | 0, _ => (mul_zero _).symm
  | count + 1, entries => by
      show add (loss.primalReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
          (loss.entriesPrimal dualInput count (scaleEntriesValue weight count entries.2)) = _
      rw [loss.primalReadout_scale, loss.entriesPrimal_scale dualInput weight count entries.2]
      exact (mul_add _ _ _).symm

theorem entriesTangent_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy ty) count).denote base) →
      loss.entriesTangent dualInput count (scaleEntriesValue weight count entries) =
        add (mul weight.2.val (loss.entriesPrimal dualInput count entries))
          (mul weight.1.val (loss.entriesTangent dualInput count entries))
  | 0, _ => by
      show zero = add (mul weight.2.val zero) (mul weight.1.val zero)
      rw [mul_zero, mul_zero, add_zero]
  | count + 1, entries => by
      show add (loss.tangentReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
          (loss.entriesTangent dualInput count (scaleEntriesValue weight count entries.2)) =
        add (mul weight.2.val (add _ _)) (mul weight.1.val (add _ _))
      rw [loss.tangentReadout_scale, loss.entriesTangent_scale dualInput weight count entries.2,
        mul_add, mul_add]
      ac_rfl

theorem primalReading_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) →
      (output : (shape.outputTy ty).denote base) →
      loss.primalReading dualInput shape (scaleOutputValue weight shape output) =
        mul weight.1.val (loss.primalReading dualInput shape output)
  | .point, output => loss.primalReadout_scale dualInput weight output
  | .terms count, output => loss.entriesPrimal_scale dualInput weight count output

theorem tangentReading_scale (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) →
      (output : (shape.outputTy ty).denote base) →
      loss.tangentReading dualInput shape (scaleOutputValue weight shape output) =
        add (mul weight.2.val (loss.primalReading dualInput shape output))
          (mul weight.1.val (loss.tangentReading dualInput shape output))
  | .point, output => loss.tangentReadout_scale dualInput weight output
  | .terms count, output => loss.entriesTangent_scale dualInput weight count output

/-- Laid out as entries, a shape's result reads as it did. -/
theorem entriesPrimal_asEntries (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) →
      (output : (shape.outputTy ty).denote base) →
      loss.entriesPrimal dualInput shape.width (asEntriesValue shape output) =
        loss.primalReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

theorem entriesTangent_asEntries (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) →
      (output : (shape.outputTy ty).denote base) →
      loss.entriesTangent dualInput shape.width (asEntriesValue shape output) =
        loss.tangentReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

/-- A row read after a block reads as the block's reading plus the rest's. -/
theorem entriesPrimal_append (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) {rest : Nat}
    (tail : (Code.entriesTy (Code.entryTy ty) rest).denote base) :
    (width : Nat) →
      (block : (Code.entriesTy (Code.entryTy ty) width).denote base) →
      loss.entriesPrimal dualInput (Code.entriesAppendWidth width rest)
          (appendEntriesValue width block tail) =
        add (loss.entriesPrimal dualInput width block) (loss.entriesPrimal dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _
          (loss.entriesPrimal dualInput (Code.entriesAppendWidth width rest)
            (appendEntriesValue width block.2 tail)) = _
      rw [loss.entriesPrimal_append dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

theorem entriesTangent_append (loss : LossData context result)
    (dualInput : Env base (Dual.Core.dualCtx context)) {rest : Nat}
    (tail : (Code.entriesTy (Code.entryTy ty) rest).denote base) :
    (width : Nat) →
      (block : (Code.entriesTy (Code.entryTy ty) width).denote base) →
      loss.entriesTangent dualInput (Code.entriesAppendWidth width rest)
          (appendEntriesValue width block tail) =
        add (loss.entriesTangent dualInput width block) (loss.entriesTangent dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _
          (loss.entriesTangent dualInput (Code.entriesAppendWidth width rest)
            (appendEntriesValue width block.2 tail)) = _
      rw [loss.entriesTangent_append dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

end LossData

namespace Sound

variable {context : Ctx}

/-- The mean readings of a continuation's generated law at one point: the
dual the bind's loss data reads there. -/
theorem fiber_estimates {first ty : Ty} {grade : Grade} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : Code.ReadoutShape}
    {code : Code (first :: context) grade ty} (loss : LossData context result)
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      code)
    (generated : Code.Generated (FirstOrderContext.cons firstType environment) result shape)
    (dualInput : Env base (Dual.Core.dualCtx context))
    (point : (Dual.Core.dualTy first).denote base)
    (primalFiber : ∃ value : selection.Carrier,
      HasRealIntegral ((generated.interpretation).kernel (point, dualInput))
        (loss.primalReading dualInput shape) value)
    (tangentFiber : ∃ value : selection.Carrier,
      HasRealIntegral ((generated.interpretation).kernel (point, dualInput))
        (loss.tangentReading dualInput shape) value) :
    Estimates ((generated.interpretation).kernel (point, dualInput))
      (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
      ((LossData.bind (environment := environment) (firstType := firstType) loss continuation
          generated).dual
        dualInput point).1
      ((LossData.bind (environment := environment) (firstType := firstType) loss continuation
          generated).dual
        dualInput point).2 := by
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
theorem runEntries_estimates {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : Code.ReadoutShape}
    (loss : LossData context result) (bound : LossData context firstType)
    (generated : Code.Generated (FirstOrderContext.cons firstType environment) result shape)
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      (entries : (Code.entriesTy (Code.entryTy first) count).denote base) →
      Code.ReadoutShape.entriesEach
        (fun point =>
          Estimates ((generated.interpretation).kernel (point, dualInput))
            (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
            (bound.dual dualInput point).1 (bound.dual dualInput point).2)
        count entries →
      Estimates
        (((Code.Generated.runEntries (environment := environment) (firstType := firstType) generated
            count).interpretation).kernel
          (entries, dualInput))
        (loss.entriesPrimal dualInput (Code.entriesBlocksWidth shape.width count))
        (loss.entriesTangent dualInput (Code.entriesBlocksWidth shape.width count))
        (bound.entriesPrimal dualInput count entries) (bound.entriesTangent dualInput count entries)
  | 0, entries, _ => by
      rw [Code.Generated.runEntries_zero_kernel]
      exact Estimates.dirac _ (loss.entriesPrimal_measurable dualInput 0)
        (loss.entriesTangent_measurable dualInput 0)
  | count + 1, entries, each => by
      have rest := runEntries_estimates (environment := environment) (firstType := firstType) loss
        bound generated dualInput count entries.2 each.2
      have first := each.1.linear entries.1.2.1.val entries.1.2.2.val
      let outer := (entries.2, entries.1.1, entries, dualInput)
      have valueEqual : bound.entriesPrimal dualInput (count + 1) entries =
          add (mul entries.1.2.1.val (bound.dual dualInput entries.1.1).1)
            (bound.entriesPrimal dualInput count entries.2) :=
        congrArg (fun value => add value _) (mul_comm _ _)
      have slopeEqual : bound.entriesTangent dualInput (count + 1) entries =
          add
            (add (mul entries.1.2.2.val (bound.dual dualInput entries.1.1).1)
              (mul entries.1.2.1.val (bound.dual dualInput entries.1.1).2))
            (bound.entriesTangent dualInput count entries.2) := by
        show add (add (mul _ entries.1.2.1.val) (mul _ entries.1.2.2.val)) _ = _
        rw [mul_comm _ entries.1.2.1.val, mul_comm _ entries.1.2.2.val,
          add_comm (mul entries.1.2.1.val _)]
      rw [valueEqual, slopeEqual]
      let rest_fiber := Code.Generated.runEntries (environment := environment)
        (firstType := firstType) generated count
      dsimp only [Code.Generated.runEntries]
      erw [FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
        (Code.Generated.rowDual_pure (Dual.Core.dual_firstOrder firstType).total count) _
        (Code.Generated.Fiber.rowRun (firstType := firstType) (result := result) (shape := shape)
          rest_fiber generated),
        FirstOrderInterpretation.kernel_bind_apply (shape.output_firstOrder result) _
          (Code.Generated.Fiber.rowRest (firstType := firstType) (result := result) (shape := shape)
            rest_fiber),
        FirstOrderInterpretation.kernel_rename_apply _ generated.interpretation, skipPair_eval]
      simp only [phrase_eval, Var.get]
      refine Readout.Estimates.independent _
        (((Code.Generated.runEntries (environment := environment) (firstType := firstType) generated
            count).interpretation).kernel
          (entries.2, dualInput))
        _
        (fun output rest =>
          (Code.rowValue shape count).eval base
            (Code.rowValue_pure (Dual.Core.dual_firstOrder firstType).total
              (Dual.Core.dual_firstOrder result).total shape count)
            (rest, entries.2, output, entries.1.1, entries, dualInput))
        (fun output =>
          MeasurableMap.comp
            (Evidence.valueMeasurable (Code.rowEnvironment environment firstType result shape count)
              _ (Code.rowValue shape count) (Code.rowValue_pure (Dual.Core.dual_firstOrder firstType).total (Dual.Core.dual_firstOrder result).total shape count))
            (Space.pair_measurable (MeasurableMap.identity _)
              (MeasurableMap.constant _ _ (entries.2, output, entries.1.1, entries, dualInput))))
        (fun output => ?_) (FirstOrderInterpretation.kernel_isProbability _ _)
        (FirstOrderInterpretation.kernel_isProbability _ _)
        (loss.entriesPrimal_measurable dualInput _) (loss.entriesTangent_measurable dualInput _)
        (fun output rest => ?_) (fun output rest => ?_) first rest
      · dsimp only [Kernel.precomp]
        rw [FirstOrderInterpretation.kernel_ret_bind
            (Code.entries_firstOrder (Code.entry_firstOrder firstType) count)
            (Code.Generated.rowRemaining_pure (Dual.Core.dual_firstOrder firstType).total
              (Dual.Core.dual_firstOrder result).total shape count) _
            ((rest_fiber.interpretation.rename Code.Generated.skipEntry
                (FirstOrderContext.cons
                  (Code.entries_firstOrder (Code.entry_firstOrder firstType) count)
                  (FirstOrderContext.cons (shape.output_firstOrder result)
                    (Code.Generated.rowDrawn environment firstType count)))).bind
              (FirstOrderInterpretation.ret
                (e := Code.rowEnvironment environment firstType result shape count)
                (Code.rowValue_pure (Dual.Core.dual_firstOrder firstType).total
              (Dual.Core.dual_firstOrder result).total shape count))),
          bind_return_apply _ _ (Code.rowValue_pure (Dual.Core.dual_firstOrder firstType).total
              (Dual.Core.dual_firstOrder result).total shape count),
          FirstOrderInterpretation.kernel_rename_apply _
            (Code.Generated.runEntries (environment := environment) (firstType := firstType)
              generated count).interpretation,
          skipEntry_eval]
        simp only [phrase_eval, Var.get] <;> rfl
        exact Code.entries_firstOrder (Code.entry_firstOrder result) _
      · rw [rowValue_eval (Dual.Core.dual_firstOrder firstType).total (Dual.Core.dual_firstOrder result).total shape count]
        refine (loss.entriesPrimal_append dualInput rest shape.width _).trans ?_
        rw [loss.entriesPrimal_asEntries, loss.primalReading_scale]
      · rw [rowValue_eval (Dual.Core.dual_firstOrder firstType).total (Dual.Core.dual_firstOrder result).total shape count]
        refine (loss.entriesTangent_append dualInput rest shape.width _).trans ?_
        rw [loss.entriesTangent_asEntries, loss.tangentReading_scale]

/-- The generated side of a bind at points, read from its fibers. The
continuation's generated law estimates a value and a slope at almost every
point the source delivers, and the source's generated law estimates them
weighted by its weight jet, as a loss on the source's result reads a jet. Both
readouts need finite size under the bind. -/
theorem bind_point_point_fibers {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {sourceGenerated : Code.Generated environment firstType}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result}
    (loss : LossData context result) {dualInput : Env base (Dual.Core.dualCtx context)}
    (primalSize : ENNReal.Finite (lintegral
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      fun outcome => ENNReal.ofReal (abs (loss.primalReadout dualInput outcome))))
    (tangentSize : ENNReal.Finite (lintegral
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      fun outcome => ENNReal.ofReal (abs (loss.tangentReadout dualInput outcome))))
    {fiberValue fiberSlope : (Dual.Core.dualTy first).denote base → selection.Carrier}
    (fibers : ((sourceGenerated.interpretation).kernel dualInput).AE fun point =>
      Estimates ((continuationGenerated.interpretation).kernel (point.1, dualInput))
        (loss.primalReadout dualInput) (loss.tangentReadout dualInput) (fiberValue point.1)
        (fiberSlope point.1))
    {value slope : selection.Carrier}
    (outer : Estimates ((sourceGenerated.interpretation).kernel dualInput)
      (fun point => mul (fiberValue point.1) point.2.1.val)
      (fun point =>
        add (mul (fiberSlope point.1) point.2.1.val) (mul (fiberValue point.1) point.2.2.val))
      value slope) :
    Estimates
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) value slope := by
  dsimp only [Code.Generated.bind] at primalSize tangentSize ⊢
  erw [FirstOrderInterpretation.kernel_bind_apply (Code.entry_firstOrder firstType)] at primalSize tangentSize ⊢
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.primalReadout_measurable dualInput)] at primalSize
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.tangentReadout_measurable dualInput)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput) primalSize tangentSize
    (fibers.mono fun point fiber => ?_) outer
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
      (by simp [Core.Pure, Phrase.admitted, Ty.total, (Dual.Core.dual_firstOrder firstType).total]),
    bind_return_apply _ _
      (by
        simp [Core.Pure, Phrase.admitted, Dual.Core.Body.mul, Ty.total,
          (Dual.Core.dual_firstOrder firstType).total, (Dual.Core.dual_firstOrder result).total]),
    Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
      (loss.tangentReadout_measurable dualInput),
    FirstOrderInterpretation.kernel_rename_apply _ continuationGenerated.interpretation,
    skipPair_eval, mul_comm (fiberValue point.1) point.2.1.val,
    mul_comm (fiberSlope point.1) point.2.1.val, mul_comm (fiberValue point.1) point.2.2.val,
    add_comm (mul point.2.1.val (fiberSlope point.1))]
  simp only [Dual.Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval, Dual.Core.widenValue_eval_val]
  refine (fiber.linear point.2.1.val point.2.2.val).congr (fun outcome => ?_) (fun outcome => ?_)
  · exact mul_swap _ _ _
  · exact jet_scale _ _ _ _ _ _
  all_goals first
    | exact Code.Generated.pointRun (environment := environment) (firstType := firstType)
        continuationGenerated
    | exact (FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
        (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind
        (Code.Generated.pointRun (environment := environment) (firstType := firstType)
          continuationGenerated)

/-- The generated side of a bind whose source delivers a point and whose
continuation delivers a point: today's product rule on one fiber. -/
theorem bind_point_point_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceGenerated : Code.Generated environment firstType}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates ((sourceGenerated.interpretation).kernel dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).primalReading
        dualInput .point)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).tangentReading
        dualInput .point)
      value slope) :
    Estimates
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.primalReading dualInput (Code.ReadoutShape.point.bind .point))
      (loss.tangentReading dualInput (Code.ReadoutShape.point.bind .point)) value slope :=
  bind_point_point_fibers loss.toLossData premises.primal_size premises.tangent_size
    (fiberValue := fun point =>
      ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
          continuation continuationGenerated).dual
        dualInput point).1)
    (fiberSlope := fun point =>
      ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
          continuation continuationGenerated).dual
        dualInput point).2)
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun point fibers =>
      fiber_estimates (environment := environment) (firstType := firstType) loss.toLossData
        continuation continuationGenerated dualInput point.1 fibers.1 fibers.2)
    estimates

/-- The generated side of a bind whose source delivers a point and whose
continuation delivers entries: every entry's jet is scaled by the source's. -/
theorem bind_point_terms_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {count : Nat} {sourceGenerated : Code.Generated environment firstType}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result
      (.terms count)}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates ((sourceGenerated.interpretation).kernel dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).primalReading
        dualInput .point)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).tangentReading
        dualInput .point)
      value slope) :
    Estimates
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.primalReading dualInput (Code.ReadoutShape.point.bind (.terms count)))
      (loss.tangentReading dualInput (Code.ReadoutShape.point.bind (.terms count))) value
      slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  have weightPure : Pure (Phrase.projectSecond (Phrase.var (.tail (.tail .head)) :
      Val (Code.entriesTy (Code.entryTy ty) count :: Dual.Core.dualTy first :: Code.entryTy first ::
        Dual.Core.dualCtx context) (Code.entryTy first))) :=
    Code.projectSecond_pure (Dual.Core.dual_firstOrder firstType).total rfl (Code.var_pure (Code.entryTy_total (Dual.Core.dual_firstOrder firstType).total) _)
  have entriesPure : Pure (Phrase.var .head :
      Val (Code.entriesTy (Code.entryTy ty) count :: Dual.Core.dualTy first :: Code.entryTy first ::
        Dual.Core.dualCtx context) (Code.entriesTy (Code.entryTy ty) count)) :=
    Code.var_pure (Code.entriesTy_total (Code.entryTy_total (Dual.Core.dual_firstOrder result).total) count) _
  dsimp only [Code.Generated.bind] at primalSize tangentSize ⊢
  erw [FirstOrderInterpretation.kernel_bind_apply (Code.entry_firstOrder firstType)] at primalSize tangentSize ⊢
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.primalReading_measurable dualInput _)] at primalSize
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.tangentReading_measurable dualInput _)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReading_measurable dualInput _)
    (loss.tangentReading_measurable dualInput _) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun point fibers => ?_) estimates
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
      (by simp [Core.Pure, Phrase.admitted, Ty.total, (Dual.Core.dual_firstOrder firstType).total]),
    bind_return_apply (Code.entries_firstOrder (Code.entry_firstOrder result) count) _
      (Code.scaleEntries_pure (Dual.Core.dual_firstOrder result).total weightPure count entriesPure),
    Estimates.map_iff _ _ _ (loss.primalReading_measurable dualInput (.terms count))
      (loss.tangentReading_measurable dualInput (.terms count)),
    FirstOrderInterpretation.kernel_rename_apply _ continuationGenerated.interpretation,
    skipPair_eval]
  have fiber := fiber_estimates (environment := environment) (firstType := firstType)
    loss.toLossData continuation continuationGenerated dualInput point.1 fibers.1 fibers.2
  have primalEqual :
      (Loss.bind (environment := environment) (firstType := firstType) loss continuation
              continuationGenerated continuationSound).primalReading
            dualInput .point point =
          mul point.2.1.val
            ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
                continuation continuationGenerated).dual
              dualInput point.1).1 := mul_comm _ _
  have tangentEqual :
      (Loss.bind (environment := environment) (firstType := firstType) loss continuation
              continuationGenerated continuationSound).tangentReading
            dualInput .point point =
          add
            (mul point.2.2.val
              ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
                  continuation continuationGenerated).dual
                dualInput point.1).1)
            (mul point.2.1.val
              ((LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
                  continuation continuationGenerated).dual
                dualInput point.1).2) := by
    show add (mul _ point.2.1.val) (mul _ point.2.2.val) = _
    rw [add_comm, mul_comm _ point.2.1.val, mul_comm _ point.2.2.val]
    rfl
  rw [primalEqual, tangentEqual]
  simp only [phrase_eval, Var.get]
  refine (fiber.linear point.2.1.val point.2.2.val).congr (fun outcome => ?_) (fun outcome => ?_)
  · exact (loss.entriesPrimal_scale dualInput point.2 count outcome).symm.trans (congrArg
      (loss.entriesPrimal dualInput count)
      ((scaleEntries_eval (Dual.Core.dual_firstOrder result).total weightPure (outcome, point.1, point, dualInput)
          count entriesPure _).trans
        (by simp only [phrase_eval, Var.get])).symm)
  · exact (loss.entriesTangent_scale dualInput point.2 count outcome).symm.trans (congrArg
      (loss.entriesTangent dualInput count)
      ((scaleEntries_eval (Dual.Core.dual_firstOrder result).total weightPure (outcome, point.1, point, dualInput)
          count entriesPure _).trans
        (by simp only [phrase_eval, Var.get])).symm)
  all_goals first
    | exact Code.Generated.termsRun (environment := environment) (firstType := firstType)
        continuationGenerated
    | exact (FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
        (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind
        (Code.Generated.termsRun (environment := environment) (firstType := firstType)
          continuationGenerated)

/-- The generated side of a bind whose source delivers entries: the row of
continuation runs, one at each entry. -/
theorem bind_terms_estimates {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {count : Nat} {continuationShape : Code.ReadoutShape}
    {sourceGenerated : Code.Generated environment firstType (.terms count)}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result
      continuationShape}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (premises : BindIntegrable source continuation sourceGenerated continuationGenerated
      loss.toLossData curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates ((sourceGenerated.interpretation).kernel dualInput)
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).primalReading
        dualInput (.terms count))
      ((Loss.bind (environment := environment) (firstType := firstType) loss continuation
          continuationGenerated continuationSound).tangentReading
        dualInput (.terms count))
      value slope) :
    Estimates
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.primalReading dualInput ((Code.ReadoutShape.terms count).bind continuationShape))
      (loss.tangentReading dualInput ((Code.ReadoutShape.terms count).bind continuationShape)) value
      slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  dsimp only [Code.Generated.bind] at primalSize tangentSize ⊢
  erw [FirstOrderInterpretation.kernel_bind_apply
    (Code.entries_firstOrder (Code.entry_firstOrder firstType) count)] at primalSize tangentSize ⊢
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.primalReading_measurable dualInput _)] at primalSize
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.tangentReading_measurable dualInput _)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReading_measurable dualInput _)
    (loss.tangentReading_measurable dualInput _) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun entries fibers => ?_) estimates
  rw [Kernel.precomp_apply]
  exact runEntries_estimates (environment := environment) (firstType := firstType) loss.toLossData
    (LossData.bind (environment := environment) (firstType := firstType) loss.toLossData
      continuation continuationGenerated)
    continuationGenerated dualInput count entries
    (Code.ReadoutShape.entriesEach_zip
      (fun point primal tangent =>
        fiber_estimates (environment := environment) (firstType := firstType) loss.toLossData
          continuation continuationGenerated dualInput point primal tangent)
      count entries fibers.1 fibers.2)
  all_goals exact (Code.Generated.runEntries (environment := environment) (firstType := firstType)
    continuationGenerated count).interpretation

/-- A bind is sound given a sound continuation, a source sound against the
loss the bind hands it, and the integrability of both binds at every related
curve in the loss's domain. Fubini moves the loss through the source bind. On
the generated side, a point source scales the continuation's readout means by
its weight jet, which is the product rule the generated code applies, and a
source of entries runs the continuation independently at each entry and adds
the scaled means. -/
@[trust_claim] theorem bind {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceShape continuationShape : Code.ReadoutShape}
    {sourceGenerated : Code.Generated environment firstType sourceShape}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result
      continuationShape}
    (loss : Loss context result side)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first))
    (sourceSound : Sound source sourceGenerated
      (Loss.bind (environment := environment) (firstType := firstType) loss continuation
        continuationGenerated continuationSound))
    (integrable : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      BindIntegrable source continuation sourceGenerated continuationGenerated loss.toLossData curve
        dualInput side) :
    Sound (FirstOrderInterpretation.bind source continuation)
      (Code.Generated.bind sourceGenerated continuationGenerated) loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ := sourceSound curve dualInput related inside
  have premises := integrable curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near premises.source_size
    refine ⟨radius, positive, fun step small => ?_⟩
    obtain ⟨outer, size⟩ := holds step small
    have kernelAt :=
      FirstOrderInterpretation.kernel_bind source continuation (curve (side.along step))
    rw [kernelAt] at size ⊢
    refine Probability.Inference.Derivative.Continuous.hasRealIntegral_bind _ _
      (loss.value_measurable (curve (side.along step)))
      ((Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
          (loss.value_measurable (curve (side.along step)))).mp
        size)
      ((Probability.Inference.Derivative.Continuous.ae_hasRealIntegral_of_sizeFinite_bind _ _
          (loss.value_measurable (curve (side.along step))) size).mono
        fun point fiber => ?_)
      outer
    obtain ⟨value, integral⟩ := fiber
    replace integral : HasRealIntegral ((continuation).kernel (point, curve (side.along step)))
        (loss.value (curve (side.along step))) value := integral
    show HasRealIntegral _ _
      (signedIntegral ((continuation).kernel (point, curve (side.along step)))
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
      (point, input)).trans
    (congrArg (value.eval base pure) (Renaming.eval_tail base point input))

/-- The reciprocal of the mass scales a primal readout as the generated
division does. -/
theorem quotient_primal (mass lossValue weight : selection.Carrier) :
    mul (inverse mass) (mul lossValue weight) = mul lossValue (div weight mass) := by
  rw [div_eq_mul_inverse]
  ac_rfl

/-- Dividing a weight jet by an exact mass jet regroups into the quotient rule's
coefficients acting on the readouts. -/
@[trust_claim] theorem quotient_scale
    {mass massSlope lossValue lossSlope weight weightSlope : selection.Carrier}
    (nonzero : mass ≠ zero) :
    add (mul (neg (div massSlope (mul mass mass))) (mul lossValue weight))
        (mul (inverse mass) (add (mul lossSlope weight) (mul lossValue weightSlope))) =
      add (mul lossSlope (div weight mass))
        (mul lossValue
          (div (sub (mul weightSlope mass) (mul weight massSlope)) (mul mass mass))) := by
  have reduce : mul (mul weightSlope mass) (mul (inverse mass) (inverse mass)) =
      mul weightSlope (inverse mass) := by
    calc
      mul (mul weightSlope mass) (mul (inverse mass) (inverse mass)) =
        mul weightSlope (mul (inverse mass) (mul (inverse mass) mass)) := by ac_rfl
      _ = mul weightSlope (inverse mass) := by rw [inverse_mul_cancel nonzero, mul_one]
  simp only [div_eq_mul_inverse, sub_eq_add_neg, inverse_mul nonzero nonzero, add_mul, reduce,
    mul_add, neg_mul, mul_neg]
  ac_rfl

/-- The generated normalization's output: the draw, and the weight's jet over
the mass's jet by the quotient rule, at a zero mass as at a nonzero one. -/
theorem normalizeOutput_apply {context : Ctx} {ty : Ty} {result : FirstOrder ty}
    {mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet} (massPure : Pure mass)
    (output : (Code.entryTy ty).denote base) (input : Env base (Dual.Core.dualCtx context)) :
    (Phrase.pair (.projectFirst (.var .head))
          (Dual.Core.binary Dual.Core.Body.divClassified (.projectSecond (.var .head))
            (mass.weaken (Code.entryTy ty)))).eval
        base (Code.Generated.normalizeOutput_pure (Dual.Core.dual_firstOrder result).total massPure)
        (output, input) =
      (output.1,
        Dual.embedJet (div output.2.1.val (mass.eval base massPure input).1.val,
          div
            (sub (mul output.2.2.val (mass.eval base massPure input).1.val)
              (mul output.2.1.val (mass.eval base massPure input).2.val))
            (mul (mass.eval base massPure input).1.val
              (mass.eval base massPure input).1.val))) := by
  simp only [phrase_eval, Var.get, weaken_eval mass massPure]
  refine Prod.ext rfl ?_
  exact (Dual.divClassified_eval _ _ _ _).trans
    (congrArg Dual.embedJet (Dual.divClassifiedJet_eq _ _))

namespace Sound

variable {context : Ctx}

/-- A promoted normalization is sound given a sound source and a mass jet that
is exact along every related curve in the loss's domain: its value is the
source's positive mass and its tangent the mass's derivative. The normalized
objective is the source's objective over the mass, and the quotient rule gives
its derivative. -/
@[trust_claim] theorem promoteNormalizeOk {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : context ⊢ Measure ty}
    {source : FirstOrderInterpretation environment result code}
    {generated : Code.Generated environment result} (loss : Loss context result side)
    (sound : Sound source generated loss) (weights : Exact.Mass.UnnormalizedMass source.kernel)
    (mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet)
    (massPure : Pure mass)
    (massRelated : AlongRelated (side := side) context loss.domain fun curve dualInput =>
      Dual.Relation.Related side (ty% ℝ) (fun step => ⟨(weights.mass (curve step)).toReal, trivial⟩)
        (mass.eval base massPure dualInput)) :
    Sound (source.promoteNormalizeOk weights.normalizable) (generated.normalize mass massPure)
      loss := by
  intro curve dualInput related inside
  obtain ⟨numerator, slope, near, derivative, estimates⟩ := sound curve dualInput related inside
  have massJet : Probability.Inference.Derivative.Continuous.Jet
      (fun step => (weights.mass (curve step)).toReal)
      (mass.eval base massPure dualInput).1.val
      (mass.eval base massPure dualInput).2.val side :=
    ⟨(massRelated curve dualInput related inside).1, (massRelated curve dualInput related inside).2⟩
  have nonzero : (mass.eval base massPure dualInput).1.val ≠ zero := by
    rw [← massJet.base]
    exact NNReal.toReal_ne_zero (weights.positive (curve zero))
  obtain ⟨quotientEstimates, quotientJet⟩ :=
    Estimates.quotient (numerator := numerator) estimates ⟨rfl, derivative⟩ massJet nonzero
  have quotientBase : div (numerator zero) (weights.mass (curve zero)).toReal =
      mul (inverse (mass.eval base massPure dualInput).1.val) (numerator zero) :=
    quotientJet.base
  refine ⟨fun step => div (numerator step) (weights.mass (curve step)).toReal, _, ?_,
    quotientJet.derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := near
    refine ⟨radius, positive, fun step small => ?_⟩
    dsimp only
    rw [FirstOrderInterpretation.kernel_promoteNormalizeOk_apply _ source _
        (weights.normalizable _)]
    exact Probability.Measure.normalize_hasRealIntegral _ _ _
      (weights.total (curve (side.along step))) (holds step small)
  · show Estimates _ _ _ (div (numerator zero) (weights.mass (curve zero)).toReal) _
    rw [quotientBase]
    dsimp only [Code.Generated.normalize]
    erw [bind_return_apply (Code.entry_firstOrder result) _
      (Code.Generated.normalizeOutput_pure (Dual.Core.dual_firstOrder result).total
        massPure),
      Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
      (loss.tangentReadout_measurable dualInput)]
    refine quotientEstimates.congr (fun point => ?_) (fun point => ?_)
    · simp only [LossData.primalReadout]
      erw [normalizeOutput_apply (result := result) massPure point
        dualInput]
      exact quotient_primal _ _ _
    · simp only [LossData.primalReadout, LossData.tangentReadout]
      erw [normalizeOutput_apply (result := result) massPure point
        dualInput]
      exact quotient_scale nonzero

end Sound

end RePPL.Inference.ADEV.Rules
