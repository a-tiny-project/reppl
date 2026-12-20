module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Rules
public import Probability.Analysis.Real.Dominated
public import Probability.Measure.AlmostEverywhere.Transport
public import Probability.Measure.Real.Order
meta import Trust.Claim

@[expose] public section

/-! Integrability evidence for the ADEV bind rule, from envelopes.

The bind rule consumes `BindIntegrable`: the loss has finite size under the
source bind near zero, and the generated readouts have finite size under the
generated bind and certified means under the generated continuation at almost
every point the generated source delivers. Each of the five fields is a
statement that one integrand is integrable under one measure, or under almost
every fiber of one.

An envelope says why. `IntegrableEnvelope μ f` holds a measurable `f`, a bound
`g` with a certified integral, and `|f| ≤ g` almost everywhere under `μ`.
Probability's `hasRealIntegral_of_ae_dominated` turns that into a finite size and a
certified integral, so `BindIntegrable.ofEnvelopes` builds the five fields from
five envelopes. The structure of `BindIntegrable` is unchanged: an envelope is
sufficient evidence, and a bind whose fields hold for another reason still
states them directly.

`IntegrableEnvelope.const` is the bounded case: under a probability, a
constant bound integrates to itself. `IntegrableEnvelope.map` reads that bound
through a pushforward, and `IntegrableEnvelope.dirac` encloses any measurable
integrand under a point mass. `Generated.bind_ret_ae` and `Generated.uniform_ae`
carry an almost-sure bound through the generated program, so the generated
fields take constant envelopes too. The fiber fields hold almost everywhere
under the generated source, so a fiber the source never delivers needs no
envelope.

A law of finitely many point masses needs no envelope. `PointMasses` builds
such a law from the zero measure, point masses, finite scalings and sums, and
every measurable integrand has finite size under it: each point contributes its
mass times the integrand's size there. A bind through fibers that are all such
laws is one too. Returns and scores are point masses, so a program that draws
only from finitely many lanes, scores and returns has such laws at every input,
and so does its generated program. `BindIntegrable.ofPointMasses` builds the
five fields from those laws.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Integrability

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {space : Space α} {side : Side}

/-- The set where an integrand's size lies below a constant is measurable. -/
theorem measurable_abs_le {β : Type} {target : Space β} {integrand : β → selection.Carrier}
    (measurable : MeasurableMap target borel integrand) (bound : selection.Carrier) :
    target.Measurable fun x => le (abs (integrand x)) bound := by
  have equal : (fun x => le (abs (integrand x)) bound) =
      Set.inter (fun x => le (neg bound) (integrand x)) (fun x => le (integrand x) bound) :=
    Set.ext fun _ => abs_le
  rw [equal]
  exact target.inter (measurable_le (MeasurableMap.constant _ _ (neg bound)) measurable)
    (measurable_le measurable (MeasurableMap.constant _ _ bound))

/-- A measurable property of a point holds almost surely under its point mass. -/
theorem ae_dirac {β : Type} {target : Space β} {point : β} {holds : β → Prop}
    (measurable : target.Measurable holds) (atPoint : holds point) :
    (Measure.dirac target point).AE holds :=
  Measure.dirac_apply_of_not_mem target point (target.complement measurable) fun outside =>
    outside atPoint

/-- A measurable integrand whose size lies almost everywhere below a bound
with a certified integral. -/
structure IntegrableEnvelope (measure : Measure space) (integrand : α → selection.Carrier) :
    Type where
  measurable : MeasurableMap space borel integrand
  bound : α → selection.Carrier
  boundIntegral : selection.Carrier
  bound_integral : HasRealIntegral measure bound boundIntegral
  bounded : measure.AE fun x => le (abs (integrand x)) (bound x)

namespace IntegrableEnvelope

variable {measure : Measure space} {integrand : α → selection.Carrier}

/-- An enveloped integrand has finite size. -/
@[trust_claim] theorem size_finite (envelope : IntegrableEnvelope measure integrand) :
    ENNReal.Finite (lintegral measure fun x => ENNReal.ofReal (abs (integrand x))) :=
  (hasRealIntegral_of_ae_dominated envelope.measurable envelope.bounded envelope.bound_integral).1

/-- An enveloped integrand has a certified integral. -/
@[trust_claim] theorem integral (envelope : IntegrableEnvelope measure integrand) :
    ∃ value, HasRealIntegral measure integrand value :=
  (hasRealIntegral_of_ae_dominated envelope.measurable envelope.bounded envelope.bound_integral).2

/-- Under a probability, a constant almost-sure bound on the size is an
envelope. -/
noncomputable def const (probability : Measure.IsProbability measure)
    (measurable : MeasurableMap space borel integrand) (bound : selection.Carrier)
    (bounded : measure.AE fun x => le (abs (integrand x)) bound) :
    IntegrableEnvelope measure integrand where
  measurable := measurable
  bound := fun _ => bound
  boundIntegral := bound
  bound_integral := HasRealIntegral.const probability bound
  bounded := bounded

/-- Under the pushforward of a probability, a constant bound on the integrand
read through the map, almost surely under the source, is an envelope. -/
noncomputable def map {β : Type} {target : Space β} {source : Measure space}
    (probability : Measure.IsProbability source) (function : α → β)
    (functionMeasurable : MeasurableMap space target function) {integrand : β → selection.Carrier}
    (measurable : MeasurableMap target borel integrand) (bound : selection.Carrier)
    (bounded : source.AE fun x => le (abs (integrand (function x))) bound) :
    IntegrableEnvelope (source.map function functionMeasurable) integrand :=
  const (probability.map function functionMeasurable) measurable bound
    ((Measure.ae_map_iff function functionMeasurable (measurable_abs_le measurable bound)).mpr
      bounded)

/-- Under a point mass, a measurable integrand is enclosed by its size at the
point. -/
noncomputable def dirac (point : α) (measurable : MeasurableMap space borel integrand) :
    IntegrableEnvelope (Measure.dirac space point) integrand :=
  const (Measure.IsProbability.dirac space point) measurable (abs (integrand point))
    (ae_dirac (measurable_abs_le measurable _) (le_refl _))

end IntegrableEnvelope

/-- A law of finitely many point masses, built from the zero measure and point
masses by finite scalings and sums. -/
inductive PointMasses : Measure space → Prop
  | zero : PointMasses (Measure.zero space)
  | dirac (point : α) : PointMasses (Measure.dirac space point)
  | smul (factor : NNReal) {measure : Measure space} :
      PointMasses measure → PointMasses (Measure.smul (ENNReal.finite factor) measure)
  | add {left right : Measure space} :
      PointMasses left → PointMasses right → PointMasses (Measure.add left right)

namespace PointMasses

variable {measure : Measure space}

/-- Every measurable integrand has finite size under finitely many point masses:
each point contributes its finite mass times the integrand's size there. -/
@[trust_claim] theorem size_finite (atoms : PointMasses measure) {integrand : α → selection.Carrier}
    (measurable : MeasurableMap space borel integrand) :
    ENNReal.Finite (lintegral measure fun x => ENNReal.ofReal (abs (integrand x))) := by
  induction atoms with
  | zero =>
      rw [lintegral_zero_measure]
      exact True.intro
  | dirac point =>
      rw [lintegral_dirac space point (abs_measurable measurable)]
      exact ENNReal.ofReal_finite _
  | smul factor _ finite =>
      rw [lintegral_smul_measure]
      exact ENNReal.mul_finite True.intro finite
  | add _ _ leftFinite rightFinite =>
      rw [lintegral_add_measure]
      exact ENNReal.add_finite leftFinite rightFinite

/-- Every measurable integrand has a certified integral under finitely many
point masses. -/
@[trust_claim] theorem integral (atoms : PointMasses measure) {integrand : α → selection.Carrier}
    (measurable : MeasurableMap space borel integrand) :
    ∃ value, HasRealIntegral measure integrand value :=
  ⟨_, IntegralParts.ofSizeFinite measurable (atoms.size_finite measurable), rfl⟩

/-- A finite sum of laws of finitely many point masses is one. -/
theorem listSum :
    (measures : List (Measure space)) →
      (∀ measure ∈ measures, PointMasses measure) →
      PointMasses (Measure.listSum measures)
  | [], _ => .zero
  | measure :: measures, each =>
      .add (each measure (List.mem_cons.mpr (.inl rfl)))
        (listSum measures fun other member => each other (List.mem_cons.mpr (.inr member)))

/-- Binding finitely many point masses through fibers that are each finitely
many point masses gives finitely many point masses. -/
theorem bind {β : Type} {target : Space β} (atoms : PointMasses measure)
    {kernel : Kernel space target} (fibers : ∀ x, PointMasses (kernel x)) :
    PointMasses (measure.bind kernel) := by
  induction atoms with
  | zero =>
      rw [Measure.zero_bind]
      exact .zero
  | dirac point =>
      rw [Measure.dirac_bind]
      exact fibers point
  | smul factor _ inner =>
      rw [Measure.smul_bind]
      exact .smul factor inner
  | add _ _ left right =>
      rw [Measure.add_bind]
      exact .add left right

end PointMasses

section Generated

variable {context : Ctx} {first ty : Ty} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {result : FirstOrder ty}

/-- Almost surely under a generated bind whose continuation returns a value.
The bind draws the source's pair, returns the value's dual at the source's
dual result, and multiplies the source's weight jet by the unit jet by the
product rule. A measurable property of that joined pair holds almost surely
when almost every source pair meets a condition under which it holds. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.bind_ret_ae
    (source : Code.Generated environment firstType) (value : (context, first) ⊢ ty)
    (pure : Pure value)
    (dualInput : Env base (Dual.Core.dualCtx context))
    {holds : (Dual.Core.dualTy ty).denote base × Dual.Core.Jet.denote base → Prop}
    (measurable :
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder)).Measurable
        holds)
    {good : (Dual.Core.dualTy first).denote base × Dual.Core.Jet.denote base → Prop}
    (almost : ((source.interpretation).kernel dualInput).AE good)
    (each : ∀ point,
      good point →
        holds ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (point.1, dualInput),
          Dual.embedJet
            (mul point.2.1.val one, add (mul point.2.2.val one) (mul point.2.1.val zero)))) :
    (((Code.Generated.bind source
          (Code.Generated.ret (result := result) value pure)).interpretation).kernel
        dualInput).AE
      holds := by
  let run := Code.Generated.pointRun (environment := environment) (firstType := firstType)
    (Code.Generated.ret (environment := FirstOrderContext.cons firstType environment)
      (result := result) value pure)
  dsimp only [Code.Generated.bind]
  erw [FirstOrderInterpretation.kernel_bind_apply (Code.entry_firstOrder firstType) _
    ((FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
      (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind run)]
  refine Measure.ae_bind ((FirstOrder.space _).complement measurable) almost fun point within => ?_
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
      (by simp [Core.Pure, Phrase.admitted, Ty.total, (Dual.Core.dual_firstOrder firstType).total])
      _ run,
    bind_return_apply (Code.entry_firstOrder result) _
      (by
        simp [Core.Pure, Phrase.admitted, Dual.Core.Body.mul, Ty.total,
          (Dual.Core.dual_firstOrder firstType).total, (Dual.Core.dual_firstOrder result).total]),
    FirstOrderInterpretation.kernel_rename_apply _
      (Code.Generated.ret (environment := FirstOrderContext.cons firstType environment) value
        pure).interpretation,
    skipPair_eval, Code.Generated.ret_kernel, Measure.map_dirac]
  have joined := each point within
  rw [← ofRat_one, ← ofRat_zero] at joined
  simp only [Dual.Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval, Dual.Core.widenValue_eval_val]
  exact ae_dirac measurable joined

/-- Almost surely under a generated uniform draw: the draw carries the unit
weight jet, so a measurable property holding at every draw with the unit weight
holds almost surely. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.uniform_ae (environment : FirstOrderContext context)
    (dualInput : Env base (Dual.Core.dualCtx context))
    {good : (Dual.Core.dualTy (ty% 𝕀)).denote base × Dual.Core.Jet.denote base → Prop}
    (measurable :
      (FirstOrder.space (.product (Dual.Core.dual_firstOrder (.real .unitInterval))
          Code.jetFirstOrder)).Measurable
        good)
    (holds : ∀ draw, good (draw, Dual.embedJet (one, zero))) :
    (((Code.Generated.uniform environment).interpretation).kernel dualInput).AE good := by
  rw [Code.Generated.uniform_kernel]
  refine (Measure.ae_map_iff _ _ measurable).mpr (Measure.ae_of_forall fun draw => ?_)
  have unit := holds draw
  rw [← ofRat_one, ← ofRat_zero] at unit
  exact unit

/-- A return is a point mass at every environment. -/
theorem pointMasses_ret {value : context ⊢ ty}
    (interpretation : FirstOrderInterpretation environment result (.ret value))
    (input : Env base context) : PointMasses (interpretation.kernel input) := by
  rw [FirstOrderInterpretation.kernel_ret_apply]
  exact .dirac _

/-- A score is a point mass scaled by its weight at every environment. -/
theorem pointMasses_score {weight : context ⊢ ℝ≥0}
    (interpretation : FirstOrderInterpretation environment .unit (.score weight))
    (pure : Pure weight) (input : Env base context) :
    PointMasses (interpretation.kernel input) := by
  rw [FirstOrderInterpretation.kernel_score_apply interpretation pure]
  exact .smul _ (.dirac _)

/-- A bind is finitely many point masses where its source is and its body is
at every point the source draws. -/
theorem pointMasses_bind {left right : Grade} (firstType : FirstOrder first)
    {source : Code context left first} {body : Code (first :: context) right ty}
    (interpretation : FirstOrderInterpretation environment result (.bind source body))
    (bodyReading : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      body)
    {input : Env base context}
    (sourceAtoms : PointMasses ((interpretation.source (a := firstType)).kernel input))
    (bodyAtoms : ∀ value, PointMasses (bodyReading.kernel (value, input))) :
    PointMasses (interpretation.kernel input) := by
  rw [FirstOrderInterpretation.kernel_bind_apply firstType interpretation bodyReading input]
  refine sourceAtoms.bind fun value => ?_
  rw [Kernel.precomp_apply]
  exact bodyAtoms value

/-- A generated bind is finitely many point masses where its source is and its
continuation is at every input. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.bind_pointMasses
    (source : Code.Generated environment firstType)
    (continuation : Code.Generated (FirstOrderContext.cons firstType environment) result)
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (sourceAtoms : PointMasses ((source.interpretation).kernel dualInput))
    (continuationAtoms : ∀ input, PointMasses ((continuation.interpretation).kernel input)) :
    PointMasses (((Code.Generated.bind source continuation).interpretation).kernel dualInput) := by
  let run :=
    Code.Generated.pointRun (environment := environment) (firstType := firstType) continuation
  dsimp only [Code.Generated.bind]
  refine pointMasses_bind (Code.entry_firstOrder firstType) _
    ((FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
        (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind
      run)
    sourceAtoms fun _ => ?_
  refine pointMasses_bind (Dual.Core.dual_firstOrder firstType) _ run (pointMasses_ret _ _) fun _ =>
    ?_
  refine pointMasses_bind (Code.entry_firstOrder result) _
    (FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons (Code.entry_firstOrder result)
        (Code.Generated.entryDrawn environment firstType))
      (Code.Generated.productEntry_pure (Dual.Core.dual_firstOrder firstType).total (Dual.Core.dual_firstOrder result).total))
    ?_ fun _ => pointMasses_ret _ _
  rw [FirstOrderInterpretation.kernel_rename_apply _ continuation.interpretation]
  exact continuationAtoms _

end Generated

section Bind

variable {context : Ctx} {first ty : Ty} {left right : Grade}
  {environment : FirstOrderContext context} {firstType : FirstOrder first} {result : FirstOrder ty}
  {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}

/-- The five fields of `BindIntegrable` from envelopes: the loss under the
source bind near zero, and each generated readout under the generated bind and
under the generated continuation at almost every point the generated source
delivers. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.BindIntegrable.ofEnvelopes
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceGenerated : Code.Generated environment firstType}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result}
    {loss : LossData context result} {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (sourceSize : NearZeroOn side fun step =>
      Nonempty (IntegrableEnvelope
        ((FirstOrderInterpretation.bind source continuation).kernel (curve step))
        (loss.value (curve step))))
    (primalSize : Nonempty (IntegrableEnvelope
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.primalReadout dualInput)))
    (tangentSize : Nonempty (IntegrableEnvelope
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput)
      (loss.tangentReadout dualInput)))
    (primalFibers : ((sourceGenerated.interpretation).kernel dualInput).AE fun output =>
      Nonempty (IntegrableEnvelope
        ((continuationGenerated.interpretation).kernel (output.1, dualInput))
        (loss.primalReadout dualInput)))
    (tangentFibers : ((sourceGenerated.interpretation).kernel dualInput).AE fun output =>
      Nonempty (IntegrableEnvelope
        ((continuationGenerated.interpretation).kernel (output.1, dualInput))
        (loss.tangentReadout dualInput))) :
    BindIntegrable source continuation sourceGenerated continuationGenerated loss curve dualInput
      side where
  source_size := sourceSize.mono fun _ ⟨envelope⟩ => envelope.size_finite
  primal_size := let ⟨envelope⟩ := primalSize; envelope.size_finite
  tangent_size := let ⟨envelope⟩ := tangentSize; envelope.size_finite
  primal_fibers := primalFibers.mono fun _ ⟨envelope⟩ => envelope.integral
  tangent_fibers := tangentFibers.mono fun _ ⟨envelope⟩ => envelope.integral

/-- The five fields of `BindIntegrable` where every law is finitely many point
masses: the source bind near zero, the generated bind, and the generated
continuation at every input. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.BindIntegrable.ofPointMasses
    {source : FirstOrderInterpretation environment firstType sourceCode}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceGenerated : Code.Generated environment firstType}
    {continuationGenerated : Code.Generated (FirstOrderContext.cons firstType environment) result}
    {loss : LossData context result} {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (sourceAtoms : NearZeroOn side fun step =>
      PointMasses ((FirstOrderInterpretation.bind source continuation).kernel (curve step)))
    (generatedAtoms : PointMasses
      (((Code.Generated.bind sourceGenerated continuationGenerated).interpretation).kernel
        dualInput))
    (fiberAtoms : ∀ input, PointMasses ((continuationGenerated.interpretation).kernel input)) :
    BindIntegrable source continuation sourceGenerated continuationGenerated loss curve dualInput
      side where
  source_size := sourceAtoms.mono fun step atoms =>
    atoms.size_finite (loss.value_measurable (curve step))
  primal_size := generatedAtoms.size_finite (loss.primalReadout_measurable dualInput)
  tangent_size := generatedAtoms.size_finite (loss.tangentReadout_measurable dualInput)
  primal_fibers := Measure.ae_of_forall fun output =>
    (fiberAtoms (output.1, dualInput)).integral (loss.primalReadout_measurable dualInput)
  tangent_fibers := Measure.ae_of_forall fun output =>
    (fiberAtoms (output.1, dualInput)).integral (loss.tangentReadout_measurable dualInput)

end Bind

end RePPL.Inference.ADEV.Rules.Integrability
