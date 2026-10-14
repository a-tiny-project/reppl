import RePPL.Ag.Continuous.ADEV.Rules
import RePPL.Ch.Semantics.Conditioning
import Problib.Analysis.Real.Dominated
import Problib.Measure.AlmostEverywhere.Transport
import Problib.Measure.Real.Order
import Trust.Claim

/-! Integrability evidence for the ADEV bind rule, from envelopes.

The bind rule consumes `BindIntegrable`: the loss has finite size under the
source bind near zero, and the generated readouts have finite size under the
generated bind and certified means under the generated continuation at almost
every point the generated source delivers. Each of the five fields is a
statement that one integrand is integrable under one measure, or under almost
every fiber of one.

An envelope says why. `IntegrableEnvelope μ f` holds a measurable `f`, a bound
`g` with a certified integral, and `|f| ≤ g` almost everywhere under `μ`.
Problib's `hasRealIntegral_of_ae_dominated` turns that into a finite size and a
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
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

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
  Measure.dirac_apply_of_not_mem target point (target.complement measurable)
    fun outside => outside atPoint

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
  (hasRealIntegral_of_ae_dominated envelope.measurable envelope.bounded
    envelope.bound_integral).1

/-- An enveloped integrand has a certified integral. -/
@[trust_claim] theorem integral (envelope : IntegrableEnvelope measure integrand) :
    ∃ value, HasRealIntegral measure integrand value :=
  (hasRealIntegral_of_ae_dominated envelope.measurable envelope.bounded
    envelope.bound_integral).2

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
    (functionMeasurable : MeasurableMap space target function)
    {integrand : β → selection.Carrier} (measurable : MeasurableMap target borel integrand)
    (bound : selection.Carrier)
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

section Generated

variable {context : Ctx} {first ty : Ty} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {result : FirstOrder ty}

/-- Almost surely under a generated bind whose continuation returns a value.
The bind draws the source's pair, returns the value's dual at the source's
dual result, and multiplies the source's weight jet by the unit jet by the
product rule. A measurable property of that joined pair holds almost surely
when almost every source pair meets a condition under which it holds. -/
theorem Generated.bind_ret_ae (source : Generated environment firstType)
    (value : (context, first) ⊢ ty)
    (evidence : ValueEvidence
      (dual_firstOrderContext (FirstOrderContext.cons firstType environment))
      (dual_firstOrder result) (dualValue value))
    (dualInput : Env base (dualCtx context))
    {holds : (dualTy ty).denote base × (selection.Carrier × selection.Carrier) → Prop}
    (measurable :
      (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder)).Measurable holds)
    {good : (dualTy first).denote base × (selection.Carrier × selection.Carrier) → Prop}
    (almost : (⟦source.interpretation⟧ dualInput).AE good)
    (each : ∀ point, good point →
      holds ((dualValue value).eval base evidence.pure (point.1, dualInput),
        (mul point.2.1 one, add (mul point.2.2 one) (mul point.2.1 zero)))) :
    (⟦(Generated.bind source (Generated.ret (result := result) value evidence)).interpretation⟧
      dualInput).AE holds := by
  simp only [Interpretation.kernel, Generated.bind, Interpretation.bind, Interpretation.ret]
  rw [Meaning.bind_apply]
  refine Measure.ae_bind ((FirstOrder.space _).complement measurable) almost
    fun point within => ?_
  rw [Kernel.precomp_apply, Meaning.ret_bind_apply, bind_return_apply,
    Interpretation.rename_apply, skipPair_eval, Generated.ret_kernel, Measure.map_dirac]
  have joined := each point within
  rw [← ofRat_one, ← ofRat_zero] at joined
  exact ae_dirac measurable joined

/-- Almost surely under a generated uniform draw: the draw carries the unit
weight jet, so a measurable property holding at every draw with the unit weight
holds almost surely. -/
theorem Generated.uniform_ae (environment : FirstOrderContext context)
    (dualInput : Env base (dualCtx context))
    {good : (dualTy (ty% 𝕀)).denote base × (selection.Carrier × selection.Carrier) → Prop}
    (measurable :
      (FirstOrder.space (.product (dual_firstOrder .unitInterval) jetFirstOrder)).Measurable good)
    (holds : ∀ draw, good (draw, (one, zero))) :
    (⟦(Generated.uniform environment).interpretation⟧ dualInput).AE good := by
  simp only [Interpretation.kernel, Generated.uniform]
  rw [Interpretation.bind_ret_apply (measurable :=
    ValueMeasurable.pair (ValueMeasurable.var _ .head) (unitJet_measurable _))]
  refine (Measure.ae_map_iff _ _ measurable).mpr (Measure.ae_of_forall fun draw => ?_)
  have unit := holds draw
  rw [← ofRat_one, ← ofRat_zero] at unit
  exact unit

end Generated

section Bind

variable {context : Ctx} {first ty : Ty} {left right : Grade}
  {environment : FirstOrderContext context} {firstType : FirstOrder first}
  {result : FirstOrder ty} {sourceCode : Code context left first}
  {continuationCode : Code (first :: context) right ty}

/-- The five fields of `BindIntegrable` from envelopes: the loss under the
source bind near zero, and each generated readout under the generated bind and
under the generated continuation at almost every point the generated source
delivers. -/
@[trust_claim] theorem BindIntegrable.ofEnvelopes
    {source : Interpretation environment firstType sourceCode}
    {continuation : Interpretation (FirstOrderContext.cons firstType environment) result
      continuationCode}
    {sourceGenerated : Generated environment firstType}
    {continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result}
    {loss : LossData context result} {curve : selection.Carrier → Env base context}
    {dualInput : Env base (dualCtx context)}
    (sourceSize : NearZeroOn side fun step => Nonempty (IntegrableEnvelope
      (⟦Interpretation.bind source continuation⟧ (curve step)) (loss.value (curve step))))
    (primalSize : Nonempty (IntegrableEnvelope
      (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      (loss.primalReadout dualInput)))
    (tangentSize : Nonempty (IntegrableEnvelope
      (⟦(Generated.bind sourceGenerated continuationGenerated).interpretation⟧ dualInput)
      (loss.tangentReadout dualInput)))
    (primalFibers : (⟦sourceGenerated.interpretation⟧ dualInput).AE fun output =>
      Nonempty (IntegrableEnvelope
        (⟦continuationGenerated.interpretation⟧ (output.1, dualInput))
        (loss.primalReadout dualInput)))
    (tangentFibers : (⟦sourceGenerated.interpretation⟧ dualInput).AE fun output =>
      Nonempty (IntegrableEnvelope
        (⟦continuationGenerated.interpretation⟧ (output.1, dualInput))
        (loss.tangentReadout dualInput))) :
    BindIntegrable source continuation sourceGenerated continuationGenerated loss curve
      dualInput side where
  source_size := sourceSize.mono fun _ ⟨envelope⟩ => envelope.size_finite
  primal_size := let ⟨envelope⟩ := primalSize; envelope.size_finite
  tangent_size := let ⟨envelope⟩ := tangentSize; envelope.size_finite
  primal_fibers := primalFibers.mono fun _ ⟨envelope⟩ => envelope.integral
  tangent_fibers := tangentFibers.mono fun _ ⟨envelope⟩ => envelope.integral

end Bind

end RePPL.Ag.Continuous.ADEV
