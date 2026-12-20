module

public import RePPL.Inference.ADEV.Code.At
public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.ADEV.Rules.Integrability
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Substitution
public import Probability.Inference.Derivative.Continuous.Integral
import RePPL.Inference.Core.RequestMetadata
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Inference.Derivative.Continuous (Estimates)
open RePPL.Inference.ADEV.Code (kernelAt continuationKernelAt GeneratedAt)

variable {side : Side}

/-- A curve of law environments and a law dual environment are related when
raw counterparts of both, related to them pointwise, are dual-related. -/
@[trust_claim] def CurveRelated (side : Side) (context : Ctx)
    (curve : selection.Carrier → (environment context).Carrier)
    (dual : (environment (Dual.Core.dualCtx context)).Carrier) : Prop :=
  ∃ (raw : selection.Carrier → Env base context) (dualRaw : Env base (Dual.Core.dualCtx context)),
    (∀ step, Space.Relation.EnvironmentsRelated context (curve step) (raw step)) ∧
      Space.Relation.EnvironmentsRelated (Dual.Core.dualCtx context) dual dualRaw ∧
      Dual.Relation.EnvRelated side context raw dualRaw

/-- A curve of law results and a law dual result are related when raw
counterparts of both, related to them pointwise, are dual-related. -/
@[trust_claim] def OutcomeRelated (side : Side) (ty : Ty)
    (outcome : selection.Carrier → (space ty).Carrier)
    (dual : (space (Dual.Core.dualTy ty)).Carrier) : Prop :=
  ∃ (raw : selection.Carrier → ty.denote base) (dualRaw : (Dual.Core.dualTy ty).denote base),
    (∀ step, Space.Relation.Related ty (outcome step) (raw step)) ∧
      Space.Relation.Related (Dual.Core.dualTy ty) dual dualRaw ∧
      Dual.Relation.Related side ty raw dualRaw

/-- Extending a related curve by a related outcome yields a related extended
curve. -/
@[trust_claim] theorem CurveRelated.cons {context : Ctx} {ty : Ty}
    {outcome : selection.Carrier → (space ty).Carrier}
    {dualOutcome : (space (Dual.Core.dualTy ty)).Carrier}
    {curve : selection.Carrier → (environment context).Carrier}
    {dual : (environment (Dual.Core.dualCtx context)).Carrier}
    (head : OutcomeRelated side ty outcome dualOutcome)
    (tail : CurveRelated side context curve dual) :
    CurveRelated side (ty :: context) (fun step => (outcome step, curve step))
      (dualOutcome, dual) := by
  obtain ⟨rawHead, dualRawHead, hHead, hDualHead, hRelHead⟩ := head
  obtain ⟨rawTail, dualRawTail, hTail, hDualTail, hRelTail⟩ := tail
  exact ⟨fun step => (rawHead step, rawTail step), (dualRawHead, dualRawTail),
    fun step => ⟨hHead step, hTail step⟩, ⟨hDualHead, hDualTail⟩, ⟨hRelHead, hRelTail⟩⟩

/-- Dropping the head of a related curve keeps the tail related. -/
@[trust_claim] theorem CurveRelated.tail {context : Ctx} {ty : Ty}
    {curve : selection.Carrier → (environment (ty :: context)).Carrier}
    {dual : (environment (Dual.Core.dualCtx (ty :: context))).Carrier}
    (related : CurveRelated side (ty :: context) curve dual) :
    CurveRelated side context (fun step => (curve step).2) dual.2 := by
  obtain ⟨raw, dualRaw, hEnv, hDualEnv, hRel⟩ := related
  exact ⟨fun step => (raw step).2, dualRaw.2, fun step => (hEnv step).2, hDualEnv.2, hRel.2⟩

/-- First-order `EnvRelated` lifts to `CurveRelated` via `ofAtomicEnvironmentHom`. -/
@[trust_claim] theorem CurveRelated.ofEnvRelated {context : Ctx}
    (env : FirstOrderContext context)
    {curve : selection.Carrier → Env base context}
    {dual : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dual) :
    CurveRelated side context (fun step => FirstOrder.Values.ofAtomicEnvironmentHom env (curve step))
      (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dual) :=
  ⟨curve, dual,
    fun step =>
      (FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment env _ _).mpr
        (FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment env (curve step)),
    (FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment
        (Dual.Core.dual_firstOrderContext env) _ _).mpr
      (FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment
        (Dual.Core.dual_firstOrderContext env) dual),
    related⟩

/-- On a first-order context, `CurveRelated` reads back to `EnvRelated` via
`toAtomicEnvironment`. -/
@[trust_claim] theorem CurveRelated.toEnvRelated {context : Ctx}
    (env : FirstOrderContext context)
    {curve : selection.Carrier → (environment context).Carrier}
    {dual : (environment (Dual.Core.dualCtx context)).Carrier}
    (related : CurveRelated side context curve dual) :
    Dual.Relation.EnvRelated side context
      (fun step => FirstOrder.Values.toAtomicEnvironment env (curve step))
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dual) := by
  obtain ⟨raw, dualRaw, hEnv, hDualEnv, hRel⟩ := related
  have rawEq : (fun step => FirstOrder.Values.toAtomicEnvironment env (curve step)) = raw :=
    funext fun step =>
      (FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment env _ _).mp (hEnv step)
  have dualEq :
      FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dual = dualRaw :=
    (FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment
      (Dual.Core.dual_firstOrderContext env) _ _).mp hDualEnv
  rw [rawEq, dualEq]
  exact hRel

/-- First-order `Dual.Relation.Related` lifts to `OutcomeRelated` via `ofAtomic`. -/
@[trust_claim] theorem OutcomeRelated.ofRelated {ty : Ty} (result : FirstOrder ty)
    {outcome : selection.Carrier → ty.denote base} {dual : (Dual.Core.dualTy ty).denote base}
    (related : Dual.Relation.Related side ty outcome dual) :
    OutcomeRelated side ty (fun step => Space.Comparison.ofAtomic result (outcome step))
      (Space.Comparison.ofAtomic (Dual.Core.dual_firstOrder result) dual) :=
  ⟨outcome, dual,
    fun step =>
      (FirstOrder.Values.related_iff_toAtomic result _ _).mpr
        (Space.Comparison.toAtomic_ofAtomic result (outcome step)),
    (FirstOrder.Values.related_iff_toAtomic (Dual.Core.dual_firstOrder result) _ _).mpr
      (Space.Comparison.toAtomic_ofAtomic (Dual.Core.dual_firstOrder result) dual),
    related⟩

/-- On a first-order type, `OutcomeRelated` reads back to `Dual.Relation.Related`
via `toAtomic`. -/
@[trust_claim] theorem OutcomeRelated.toRelated {ty : Ty} (result : FirstOrder ty)
    {outcome : selection.Carrier → (space ty).Carrier}
    {dual : (space (Dual.Core.dualTy ty)).Carrier}
    (related : OutcomeRelated side ty outcome dual) :
    Dual.Relation.Related side ty (fun step => Space.Comparison.toAtomic result (outcome step))
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) dual) := by
  obtain ⟨raw, dualRaw, hOut, hDualOut, hRel⟩ := related
  have rawEq : (fun step => Space.Comparison.toAtomic result (outcome step)) = raw :=
    funext fun step => (FirstOrder.Values.related_iff_toAtomic result _ _).mp (hOut step)
  have dualEq : Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) dual = dualRaw :=
    (FirstOrder.Values.related_iff_toAtomic (Dual.Core.dual_firstOrder result) _ _).mp hDualOut
  rw [rawEq, dualEq]
  exact hRel

/-- A premise that holds at every law dual environment related to a curve of
law environments that stays in the domain near zero. -/
@[trust_claim] def AlongRelatedAt (context : Ctx)
    (domain : (environment context).Carrier → Prop)
    (property : (selection.Carrier → (environment context).Carrier) →
      (environment (Dual.Core.dualCtx context)).Carrier → Prop)
    (side : Side := .two) : Prop :=
  ∀ curve dual, CurveRelated side context curve dual →
    NearZeroOn side (fun step => domain (curve step)) → property curve dual

/-- Admissibility at a law environment: the phrase is admissible at every raw
environment related to it. -/
@[trust_claim] def AdmissibleAt (side : Side) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (pure : Pure phrase)
    (input : (environment context).Carrier) : Prop :=
  ∀ raw : Env base context, Space.Relation.EnvironmentsRelated context input raw →
    Dual.Admissibility.Admissible side phrase pure raw

/-- A pure value's QBS meaning along a related curve relates to its dual's QBS
meaning at the dual environment whenever the value is admissible at the origin. -/
@[trust_claim] theorem meaning_outcomeRelated {context : Ctx} {ty : Ty}
    (value : context ⊢ ty) (pure : Pure value)
    {curve : selection.Carrier → (environment context).Carrier}
    {dualInput : (environment (Dual.Core.dualCtx context)).Carrier}
    (related : CurveRelated side context curve dualInput)
    (admissible : AdmissibleAt side value pure (curve zero)) :
    OutcomeRelated side ty
      (fun step => Safe.Meaning.meaning value (Safe.of_pure pure Measure.Set.univ) (curve step))
      (Safe.Meaning.meaning (Dual.Core.dualValue value)
        (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) dualInput) := by
  obtain ⟨raw, dualRaw, hEnv, hDualEnv, hDualRel⟩ := related
  have hAdm := admissible (raw zero) (hEnv zero)
  refine ⟨fun step => value.eval base pure (raw step),
    (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) dualRaw,
    fun step => Safe.Relation.meaning_related value pure _ (curve step) (raw step) (hEnv step),
    Safe.Relation.meaning_related (Dual.Core.dualValue value) (Dual.Core.dualValue_pure pure) _
      dualInput dualRaw hDualEnv,
    Dual.dualValue_related value pure hDualRel hAdm⟩

/-- The data of a loss on the results of code at a law context, with no
first-order carrier premise on the context or result type. -/
@[trust_claim] structure LossDataAt (context : Ctx) (ty : Ty) : Type where
  value : (environment context).Carrier → (space ty).Carrier → selection.Carrier
  dual : (environment (Dual.Core.dualCtx context)).Carrier →
    (space (Dual.Core.dualTy ty)).Carrier → selection.Carrier × selection.Carrier
  value_measurable : ∀ input, MeasurableMap (space ty).toMeasurable borel (value input)
  dual_measurable : ∀ input,
    MeasurableMap (space (Dual.Core.dualTy ty)).toMeasurable (Measure.Space.product borel borel)
      (dual input)
  domain : (environment context).Carrier → Prop

/-- The dual reads the value's jets along related law curves staying in the
domain near zero. -/
@[trust_claim] def LossDataAt.Related {context : Ctx} {ty : Ty}
    (data : LossDataAt context ty) (side : Side := .two) : Prop :=
  AlongRelatedAt (side := side) context data.domain fun curve dualInput =>
    ∀ outcome dualOutcome, OutcomeRelated side ty outcome dualOutcome →
      data.value (curve zero) (outcome zero) = (data.dual dualInput dualOutcome).1 ∧
        HasDerivativeOn side (fun step => data.value (curve step) (outcome step)) zero
          (data.dual dualInput dualOutcome).2

/-- A loss on the results of code at a law context. -/
@[trust_claim] structure LossAt (context : Ctx) (ty : Ty) (side : Side := .two) : Type
    extends LossDataAt context ty where
  related : AlongRelatedAt (side := side) context domain fun curve dualInput =>
    ∀ outcome dualOutcome, OutcomeRelated side ty outcome dualOutcome →
      value (curve zero) (outcome zero) = (dual dualInput dualOutcome).1 ∧
        HasDerivativeOn side (fun step => value (curve step) (outcome step)) zero
          (dual dualInput dualOutcome).2

namespace LossDataAt

variable {context : Ctx} {ty : Ty}

theorem realVal_measurable {domain : Domain} :
    MeasurableMap (space (.real domain)).toMeasurable borel
      (fun x : (space (.real domain)).Carrier => x.val) :=
  MeasurableMap.comp (Ch.Carrier.Scalar.real_inclusion_measurable domain)
    (FirstOrder.Values.read_measurable (.real domain))

theorem jetFirst_measurable :
    MeasurableMap (space Dual.Core.Jet).toMeasurable borel
      (fun jet : (space Dual.Core.Jet).Carrier => jet.1.val) :=
  MeasurableMap.comp realVal_measurable (Space.first _ _).toMeasurable

theorem jetSecond_measurable :
    MeasurableMap (space Dual.Core.Jet).toMeasurable borel
      (fun jet : (space Dual.Core.Jet).Carrier => jet.2.val) :=
  MeasurableMap.comp realVal_measurable (Space.second _ _).toMeasurable

/-- The weighted primal of a point entry at the law. -/
noncomputable def primalReadout (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (entry : (space (Code.entryTy ty)).Carrier) : selection.Carrier :=
  mul (loss.dual dualInput entry.1).1 entry.2.1.val

/-- The weighted tangent of a point entry at the law. -/
noncomputable def tangentReadout (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (entry : (space (Code.entryTy ty)).Carrier) : selection.Carrier :=
  add (mul (loss.dual dualInput entry.1).2 entry.2.1.val)
    (mul (loss.dual dualInput entry.1).1 entry.2.2.val)

theorem primalReadout_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    MeasurableMap (space (Code.entryTy ty)).toMeasurable borel (loss.primalReadout dualInput) :=
  measurable_mul
    (MeasurableMap.comp (Measure.Space.first_measurable _ _)
      (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first _ _).toMeasurable))
    (MeasurableMap.comp jetFirst_measurable (Space.second _ _).toMeasurable)

theorem tangentReadout_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    MeasurableMap (space (Code.entryTy ty)).toMeasurable borel (loss.tangentReadout dualInput) :=
  measurable_add
    (measurable_mul
      (MeasurableMap.comp (Measure.Space.second_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first _ _).toMeasurable))
      (MeasurableMap.comp jetFirst_measurable (Space.second _ _).toMeasurable))
    (measurable_mul
      (MeasurableMap.comp (Measure.Space.first_measurable _ _)
        (MeasurableMap.comp (loss.dual_measurable dualInput) (Space.first _ _).toMeasurable))
      (MeasurableMap.comp jetSecond_measurable (Space.second _ _).toMeasurable))

/-- The weighted primal summed over a count of entries at the law. -/
noncomputable def entriesPrimal (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (count : Nat) → (space (Code.entriesTy (Code.entryTy ty) count)).Carrier → selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.primalReadout dualInput entries.1) (loss.entriesPrimal dualInput count entries.2)

/-- The weighted tangent summed over a count of entries at the law. -/
noncomputable def entriesTangent (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (count : Nat) → (space (Code.entriesTy (Code.entryTy ty) count)).Carrier → selection.Carrier
  | 0, _ => zero
  | count + 1, entries =>
      add (loss.tangentReadout dualInput entries.1) (loss.entriesTangent dualInput count entries.2)

theorem entriesPrimal_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (count : Nat) →
      MeasurableMap (space (Code.entriesTy (Code.entryTy ty) count)).toMeasurable borel
        (loss.entriesPrimal dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 =>
      measurable_add
        (MeasurableMap.comp (loss.primalReadout_measurable dualInput) (Space.first _ _).toMeasurable)
        (MeasurableMap.comp (loss.entriesPrimal_measurable dualInput count)
          (Space.second _ _).toMeasurable)

theorem entriesTangent_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (count : Nat) →
      MeasurableMap (space (Code.entriesTy (Code.entryTy ty) count)).toMeasurable borel
        (loss.entriesTangent dualInput count)
  | 0 => MeasurableMap.constant _ borel zero
  | count + 1 =>
      measurable_add
        (MeasurableMap.comp (loss.tangentReadout_measurable dualInput)
          (Space.first _ _).toMeasurable)
        (MeasurableMap.comp (loss.entriesTangent_measurable dualInput count)
          (Space.second _ _).toMeasurable)

/-- The primal readout of a shape's delivered output at the law. -/
noncomputable def primalReading (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) → (space (shape.outputTy ty)).Carrier → selection.Carrier
  | .point => loss.primalReadout dualInput
  | .terms count => loss.entriesPrimal dualInput count

/-- The tangent readout of a shape's delivered output at the law. -/
noncomputable def tangentReading (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) → (space (shape.outputTy ty)).Carrier → selection.Carrier
  | .point => loss.tangentReadout dualInput
  | .terms count => loss.entriesTangent dualInput count

theorem primalReading_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      MeasurableMap (space (shape.outputTy ty)).toMeasurable borel
        (loss.primalReading dualInput shape)
  | .point => loss.primalReadout_measurable dualInput
  | .terms count => loss.entriesPrimal_measurable dualInput count

theorem tangentReading_measurable (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      MeasurableMap (space (shape.outputTy ty)).toMeasurable borel
        (loss.tangentReading dualInput shape)
  | .point => loss.tangentReadout_measurable dualInput
  | .terms count => loss.entriesTangent_measurable dualInput count

/-- Weakening a law loss beneath a new binder of arbitrary type `bound`. -/
@[trust_claim] def weaken (loss : LossDataAt context ty) (bound : Ty) :
    LossDataAt (bound :: context) ty where
  value input outcome := loss.value input.2 outcome
  dual dualInput dualOutcome := loss.dual dualInput.2 dualOutcome
  value_measurable input := loss.value_measurable input.2
  dual_measurable dualInput := loss.dual_measurable dualInput.2
  domain input := loss.domain input.2

theorem weaken_primalReading (loss : LossDataAt context ty) (bound : Ty)
    (dualHead : (space (Dual.Core.dualTy bound)).Carrier)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      (loss.weaken bound).primalReading (dualHead, dualInput) shape =
        loss.primalReading dualInput shape
  | .point => rfl
  | .terms count => by
      funext entries
      induction count with
      | zero => rfl
      | succ count ih =>
          show add (loss.primalReadout dualInput entries.1)
              ((loss.weaken bound).entriesPrimal (dualHead, dualInput) count entries.2) = _
          exact congrArg (add (loss.primalReadout dualInput entries.1)) (ih entries.2)

theorem weaken_tangentReading (loss : LossDataAt context ty) (bound : Ty)
    (dualHead : (space (Dual.Core.dualTy bound)).Carrier)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      (loss.weaken bound).tangentReading (dualHead, dualInput) shape =
        loss.tangentReading dualInput shape
  | .point => rfl
  | .terms count => by
      funext entries
      induction count with
      | zero => rfl
      | succ count ih =>
          show add (loss.tangentReadout dualInput entries.1)
              ((loss.weaken bound).entriesTangent (dualHead, dualInput) count entries.2) = _
          exact congrArg (add (loss.tangentReadout dualInput entries.1)) (ih entries.2)

theorem weaken_estimates (loss : LossDataAt context ty) (bound : Ty)
    {shape : Code.ReadoutShape} {measure : Measure (space (shape.outputTy ty)).toMeasurable}
    {dualHead : (space (Dual.Core.dualTy bound)).Carrier}
    {dualInput : (environment (Dual.Core.dualCtx context)).Carrier} {value slope : selection.Carrier}
    (estimates : Estimates measure ((loss.weaken bound).primalReading (dualHead, dualInput) shape)
      ((loss.weaken bound).tangentReading (dualHead, dualInput) shape) value slope) :
    Estimates measure (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
      value slope := by
  rw [loss.weaken_primalReading bound dualHead dualInput shape,
    loss.weaken_tangentReading bound dualHead dualInput shape] at estimates
  exact estimates

/-- Lift a first-order `LossData` to a law-level `LossDataAt`. -/
@[trust_claim] noncomputable def ofLossData {env : FirstOrderContext context}
    {result : FirstOrder ty} (loss : LossData context result) : LossDataAt context ty where
  value input outcome :=
    loss.value (FirstOrder.Values.toAtomicEnvironment env input)
      (Space.Comparison.toAtomic result outcome)
  dual dualInput dualOutcome :=
    loss.dual (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) dualOutcome)
  value_measurable _ :=
    MeasurableMap.comp (loss.value_measurable _) (FirstOrder.Values.toAtomic_measurable result)
  dual_measurable _ :=
    MeasurableMap.comp (loss.dual_measurable _)
      (FirstOrder.Values.toAtomic_measurable (Dual.Core.dual_firstOrder result))
  domain input := loss.domain (FirstOrder.Values.toAtomicEnvironment env input)

/-- Read a law-level `LossDataAt` at first-order carriers. -/
@[trust_claim] noncomputable def toLossData {env : FirstOrderContext context}
    {result : FirstOrder ty} (loss : LossDataAt context ty) : LossData context result where
  value input outcome :=
    loss.value (FirstOrder.Values.ofAtomicEnvironmentHom env input)
      (Space.Comparison.ofAtomic result outcome)
  dual dualInput dualOutcome :=
    loss.dual (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env)
      dualInput) (Space.Comparison.ofAtomic (Dual.Core.dual_firstOrder result) dualOutcome)
  value_measurable input :=
    MeasurableMap.comp
      (loss.value_measurable (FirstOrder.Values.ofAtomicEnvironmentHom env input))
      (FirstOrder.Values.ofAtomic_measurable result)
  dual_measurable dualInput :=
    MeasurableMap.comp
      (loss.dual_measurable
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput))
      (FirstOrder.Values.ofAtomic_measurable (Dual.Core.dual_firstOrder result))
  domain input := loss.domain (FirstOrder.Values.ofAtomicEnvironmentHom env input)

/-- The identity loss on real results at any QBS context. -/
@[trust_claim] noncomputable def identity (context : Ctx)
    (domain : (environment context).Carrier → Prop := fun _ => True) :
    LossDataAt context (ty% ℝ) where
  value _ outcome := outcome.val
  dual _ dualOutcome := (dualOutcome.1.val, dualOutcome.2.val)
  value_measurable _ := realVal_measurable
  dual_measurable _ := Measure.Space.pair_measurable jetFirst_measurable jetSecond_measurable
  domain := domain

/-- The loss data a bind hands its source at any QBS context and arbitrary bound
type `first`. -/
@[trust_claim] noncomputable def bind {first : Ty} {grade : Grade} {shape : Code.ReadoutShape}
    (loss : LossDataAt context ty) {code : Code (first :: context) grade ty}
    (continuationSafe : Safe code Measure.Set.univ)
    (generated : GeneratedAt (first :: context) ty shape) : LossDataAt context first where
  value input point := signedIntegral (kernelAt code continuationSafe (point, input))
    (loss.value input)
  dual dualInput point :=
    (signedIntegral (generated.kernel (point, dualInput)) (loss.primalReading dualInput shape),
      signedIntegral (generated.kernel (point, dualInput)) (loss.tangentReading dualInput shape))
  value_measurable input :=
    signedIntegral_measurable (continuationKernelAt code continuationSafe input)
      (loss.value_measurable input)
  dual_measurable dualInput :=
    Measure.Space.pair_measurable
      (signedIntegral_measurable (continuationKernelAt generated.program generated.safe dualInput)
        (loss.primalReading_measurable dualInput shape))
      (signedIntegral_measurable (continuationKernelAt generated.program generated.safe dualInput)
        (loss.tangentReading_measurable dualInput shape))
  domain := loss.domain

theorem primalReadout_scale (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) (entry : (space (Code.entryTy ty)).Carrier) :
    loss.primalReadout dualInput (entry.1, scaleJet weight entry.2) =
      mul weight.1.val (loss.primalReadout dualInput entry) :=
  (mul_swap _ _ _).symm

theorem tangentReadout_scale (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) (entry : (space (Code.entryTy ty)).Carrier) :
    loss.tangentReadout dualInput (entry.1, scaleJet weight entry.2) =
      add (mul weight.2.val (loss.primalReadout dualInput entry))
        (mul weight.1.val (loss.tangentReadout dualInput entry)) :=
  (jet_scale _ _ _ _ _ _).symm

end LossDataAt

namespace LossAt

variable {context : Ctx} {ty : Ty}

/-- Weakening a law loss beneath a new binder of arbitrary type `bound`. -/
@[trust_claim] def weaken (loss : LossAt context ty side) (bound : Ty) :
    LossAt (bound :: context) ty side where
  toLossDataAt := loss.toLossDataAt.weaken bound
  related curve dualInput related inside outcome dualOutcome outcomeRelated :=
    loss.related (fun step => (curve step).2) dualInput.2 related.tail inside outcome dualOutcome
      outcomeRelated

/-- Lift a first-order `Loss` to a law-level `LossAt`. -/
@[trust_claim] noncomputable def ofLoss {env : FirstOrderContext context} {result : FirstOrder ty}
    (loss : Loss context result side) : LossAt context ty side where
  toLossDataAt := LossDataAt.ofLossData (env := env) loss.toLossData
  related curve dualInput related inside outcome dualOutcome outcomeRelated :=
    loss.related
      (fun step => FirstOrder.Values.toAtomicEnvironment env (curve step))
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
      (related.toEnvRelated env) inside
      (fun step => Space.Comparison.toAtomic result (outcome step))
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) dualOutcome)
      (outcomeRelated.toRelated result)

/-- Read a law-level `LossAt` at first-order carriers. -/
@[trust_claim] noncomputable def toLoss {env : FirstOrderContext context} {result : FirstOrder ty}
    (loss : LossAt context ty side) : Loss context result side where
  toLossData := LossDataAt.toLossData (env := env) (result := result) loss.toLossDataAt
  related curve dualInput related inside outcome dualOutcome outcomeRelated :=
    loss.related
      (fun step => FirstOrder.Values.ofAtomicEnvironmentHom env (curve step))
      (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput)
      (CurveRelated.ofEnvRelated env related) inside
      (fun step => Space.Comparison.ofAtomic result (outcome step))
      (Space.Comparison.ofAtomic (Dual.Core.dual_firstOrder result) dualOutcome)
      (OutcomeRelated.ofRelated result outcomeRelated)

/-- The identity loss on real results at any QBS context. -/
@[trust_claim] noncomputable def identity (context : Ctx)
    (domain : (environment context).Carrier → Prop := fun _ => True) (side : Side := .two) :
    LossAt context (ty% ℝ) side where
  toLossDataAt := LossDataAt.identity context domain
  related _ _ _ _ outcome dualOutcome outcomeRelated := by
    obtain ⟨raw, dualRaw, hOut, hDualOut, hRel⟩ := outcomeRelated
    have eqOut : outcome = raw := funext hOut
    have eqDual : dualOutcome = dualRaw := Prod.ext hDualOut.1 hDualOut.2
    rw [eqOut, eqDual]
    exact ⟨hRel.1, hRel.2⟩

end LossAt

/-- A generated program is sound at the law for its source against a loss, at
any QBS context, any result type, and any readout shape. -/
@[trust_claim] def SoundAt {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    (safe : Safe code Measure.Set.univ) {shape : Code.ReadoutShape}
    (generated : GeneratedAt context ty shape) (loss : LossAt context ty side) : Prop :=
  AlongRelatedAt (side := side) context loss.domain fun curve dualInput =>
    ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
      NearZeroOn side (fun step =>
          HasRealIntegral (kernelAt code safe (curve step)) (loss.value (curve step))
            (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        Estimates (generated.kernel dualInput) (loss.primalReading dualInput shape)
          (loss.tangentReading dualInput shape) (objective zero) slope

/-! ### First-order reading of law soundness -/

section FirstOrderBridge

variable {context : Ctx} {grade : Grade} {ty : Ty} {env : FirstOrderContext context}
  {result : FirstOrder ty} {code : Code context grade ty}

private theorem toAtomic_entry_primal {loss : LossData context result}
    (dualInput : Env base (Dual.Core.dualCtx context))
    (entry : (space (Code.entryTy ty)).Carrier) :
    (LossDataAt.ofLossData (env := env) loss).primalReadout
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput)
        entry =
      loss.primalReadout dualInput
        (Space.Comparison.toAtomic (Code.entry_firstOrder result) entry) := by
  change mul (loss.dual
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env)
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput))
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) entry.1)).1 entry.2.1.val = _
  rw [FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment]
  rfl

private theorem toAtomic_entry_tangent {loss : LossData context result}
    (dualInput : Env base (Dual.Core.dualCtx context))
    (entry : (space (Code.entryTy ty)).Carrier) :
    (LossDataAt.ofLossData (env := env) loss).tangentReadout
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput)
        entry =
      loss.tangentReadout dualInput
        (Space.Comparison.toAtomic (Code.entry_firstOrder result) entry) := by
  change add (mul (loss.dual
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env)
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput))
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) entry.1)).2 entry.2.1.val)
    (mul (loss.dual
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env)
        (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput))
      (Space.Comparison.toAtomic (Dual.Core.dual_firstOrder result) entry.1)).1 entry.2.2.val) = _
  rw [FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment]
  rfl

private theorem toAtomic_entries_primal {loss : LossData context result}
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy ty) count)).Carrier) →
      (LossDataAt.ofLossData (env := env) loss).entriesPrimal
          (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env)
            dualInput) count entries =
        loss.entriesPrimal dualInput count
          (Space.Comparison.toAtomic
            (Code.entries_firstOrder (Code.entry_firstOrder result) count) entries)
  | 0, _ => rfl
  | count + 1, entries => by
      show add _ _ = add _ _
      rw [toAtomic_entry_primal (env := env) dualInput entries.1,
        toAtomic_entries_primal dualInput count entries.2]
      rfl

private theorem toAtomic_entries_tangent {loss : LossData context result}
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy ty) count)).Carrier) →
      (LossDataAt.ofLossData (env := env) loss).entriesTangent
          (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env)
            dualInput) count entries =
        loss.entriesTangent dualInput count
          (Space.Comparison.toAtomic
            (Code.entries_firstOrder (Code.entry_firstOrder result) count) entries)
  | 0, _ => rfl
  | count + 1, entries => by
      show add _ _ = add _ _
      rw [toAtomic_entry_tangent (env := env) dualInput entries.1,
        toAtomic_entries_tangent dualInput count entries.2]
      rfl

private theorem toAtomic_reading {loss : LossData context result}
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (shape : Code.ReadoutShape) →
      (output : (space (shape.outputTy ty)).Carrier) →
      (LossDataAt.ofLossData (env := env) loss).primalReading
          (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env)
            dualInput) shape output =
        loss.primalReading dualInput shape
          (Space.Comparison.toAtomic (shape.output_firstOrder result) output) ∧
      (LossDataAt.ofLossData (env := env) loss).tangentReading
          (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env)
            dualInput) shape output =
        loss.tangentReading dualInput shape
          (Space.Comparison.toAtomic (shape.output_firstOrder result) output)
  | .point, output =>
      ⟨toAtomic_entry_primal (env := env) dualInput output,
        toAtomic_entry_tangent (env := env) dualInput output⟩
  | .terms count, output =>
      ⟨toAtomic_entries_primal (env := env) dualInput count output,
        toAtomic_entries_tangent (env := env) dualInput count output⟩

private theorem firstOrderKernel_eq_map {context : Ctx} {grade : Grade} {ty : Ty}
    (env : FirstOrderContext context) (result : FirstOrder ty)
    (code : Code context grade ty) (safe : Safe code Measure.Set.univ)
    (input : Env base context) :
    (⟨safe⟩ : FirstOrderInterpretation env result code).kernel input =
      (kernelAt code safe (FirstOrder.Values.ofAtomicEnvironmentHom env input)).map
        (Space.Comparison.toAtomic result) (FirstOrder.Values.toAtomic_measurable result) := by
  unfold FirstOrderInterpretation.kernel
  rw [FirstOrder.Values.firstOrderKernel_apply, FirstOrder.Values.lawMeasure_eq]
  rfl

/-- Law-level soundness reads as first-order soundness at any first-order
context and result carrier. -/
@[trust_claim] theorem SoundAt.toSound {safe : Safe code Measure.Set.univ}
    {shape : Code.ReadoutShape} {generated : GeneratedAt context ty shape}
    {loss : Loss context result side}
    (sound : SoundAt safe generated (LossAt.ofLoss (env := env) loss)) :
    Sound (⟨safe⟩ : FirstOrderInterpretation env result code)
      (generated.toGenerated (environment := env) (result := result)) loss := by
  intro curve dualInput related inside
  have insideAt : NearZeroOn side fun step =>
      (LossAt.ofLoss (env := env) loss).domain
        (FirstOrder.Values.ofAtomicEnvironmentHom env (curve step)) :=
    inside.mono fun step holds => by
      change loss.domain (FirstOrder.Values.toAtomicEnvironment env
        (FirstOrder.Values.ofAtomicEnvironmentHom env (curve step)))
      rw [FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment]
      exact holds
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound (fun step => FirstOrder.Values.ofAtomicEnvironmentHom env (curve step))
      (FirstOrder.Values.ofAtomicEnvironmentHom (Dual.Core.dual_firstOrderContext env) dualInput)
      (CurveRelated.ofEnvRelated env related) insideAt
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · refine near.mono fun step holds => ?_
    rw [firstOrderKernel_eq_map env result code safe (curve step)]
    refine (Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
        (loss.value_measurable (curve step)) ?_)
    refine holds.congr fun outcome => ?_
    change loss.value (FirstOrder.Values.toAtomicEnvironment env
        (FirstOrder.Values.ofAtomicEnvironmentHom env (curve step)))
      (Space.Comparison.toAtomic result outcome) = _
    rw [FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment]
  · change Estimates ((⟨generated.safe⟩ : FirstOrderInterpretation
        (Dual.Core.dual_firstOrderContext env) (shape.output_firstOrder result)
        generated.program).kernel dualInput) _ _ _ _
    rw [firstOrderKernel_eq_map (Dual.Core.dual_firstOrderContext env)
        (shape.output_firstOrder result) generated.program generated.safe dualInput]
    erw [Estimates.map_iff _ _ _ (loss.primalReading_measurable dualInput shape)
        (loss.tangentReading_measurable dualInput shape)]
    exact estimates.congr (fun output => (toAtomic_reading (env := env) dualInput shape output).1)
      (fun output => (toAtomic_reading (env := env) dualInput shape output).2)

/-- First-order soundness lifts to law-level soundness when context and result
are first-order. -/
@[trust_claim] theorem Sound.toSoundAt {source : FirstOrderInterpretation env result code}
    {shape : Code.ReadoutShape} {generated : Code.Generated env result shape}
    {loss : Loss context result side} (sound : Sound source generated loss) :
    SoundAt source.safe (GeneratedAt.ofGenerated generated) (LossAt.ofLoss (env := env) loss) := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound (fun step => FirstOrder.Values.toAtomicEnvironment env (curve step))
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
      (related.toEnvRelated env) inside
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · refine near.mono fun step holds => ?_
    have kEq := firstOrderKernel_eq_map env result code source.safe
      (FirstOrder.Values.toAtomicEnvironment env (curve step))
    rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at kEq
    change HasRealIntegral (source.kernel (FirstOrder.Values.toAtomicEnvironment env (curve step)))
      _ _ at holds
    rw [kEq] at holds
    exact (Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _
        (loss.value_measurable _)).mp holds
  · have kEq := firstOrderKernel_eq_map (Dual.Core.dual_firstOrderContext env)
      (shape.output_firstOrder result) generated.program generated.interpretation.safe
      (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
    rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at kEq
    change Estimates (generated.interpretation.kernel _) _ _ _ _ at estimates
    rw [kEq] at estimates
    erw [Estimates.map_iff _ _ _
        (loss.primalReading_measurable
          (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
          shape)
        (loss.tangentReading_measurable
          (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
          shape)] at estimates
    have hBack := FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment
      (Dual.Core.dual_firstOrderContext env) dualInput
    refine estimates.congr (fun output => ?_) (fun output => ?_)
    · have h := (toAtomic_reading (env := env) (loss := loss.toLossData)
        (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
        shape output).1
      rw [hBack] at h
      exact h.symm
    · have h := (toAtomic_reading (env := env) (loss := loss.toLossData)
        (FirstOrder.Values.toAtomicEnvironment (Dual.Core.dual_firstOrderContext env) dualInput)
        shape output).2
      rw [hBack] at h
      exact h.symm

end FirstOrderBridge

/-! ### Transport and base rules at the law -/

namespace SoundAt

variable {context : Ctx}

@[trust_claim] theorem transport_near {grade grade' : Grade} {ty : Ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {safe : Safe code Measure.Set.univ} {safe' : Safe code' Measure.Set.univ}
    {shape : Code.ReadoutShape} {generated : GeneratedAt context ty shape}
    {loss : LossAt context ty side}
    (agree : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      Dual.Relation.AgreeNear side (fun step => kernelAt code safe (curve step))
        (fun step => kernelAt code' safe' (curve step)))
    (sound : SoundAt safe generated loss) : SoundAt safe' generated loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ := sound curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, estimates⟩
  obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near (agree curve dualInput related inside)
  refine ⟨radius, positive, fun step small => ?_⟩
  have equal := (holds step small).2
  dsimp only at equal
  show HasRealIntegral (kernelAt code' safe' (curve (side.along step))) _ _
  rw [← equal]
  exact (holds step small).1

@[trust_claim] theorem transport_on {grade grade' : Grade} {ty : Ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {safe : Safe code Measure.Set.univ} {safe' : Safe code' Measure.Set.univ}
    {shape : Code.ReadoutShape} {generated : GeneratedAt context ty shape}
    {loss : LossAt context ty side}
    {domain : (environment context).Carrier → Prop}
    (within : ∀ input, loss.domain input → domain input)
    (same : ∀ input, domain input → kernelAt code safe input = kernelAt code' safe' input)
    (sound : SoundAt safe generated loss) : SoundAt safe' generated loss :=
  transport_near
    (fun _ _ _ inside =>
      let ⟨radius, positive, holds⟩ := inside
      ⟨radius, positive, fun step small => same _ (within _ (holds step small))⟩)
    sound

@[trust_claim] theorem transport {grade grade' : Grade} {ty : Ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {safe : Safe code Measure.Set.univ} {safe' : Safe code' Measure.Set.univ}
    {shape : Code.ReadoutShape} {generated : GeneratedAt context ty shape}
    {loss : LossAt context ty side}
    (same : ∀ input, kernelAt code safe input = kernelAt code' safe' input)
    (sound : SoundAt safe generated loss) : SoundAt safe' generated loss :=
  transport_on (domain := fun _ => True) (fun _ _ => trivial) (fun input _ => same input) sound

/-- Step 1: Return rule at the law, for any QBS context and arbitrary result
type `ty` (including higher-order closures). -/
@[trust_claim] theorem ret {ty : Ty} (value : context ⊢ ty) (pure : Pure value)
    (loss : LossAt context ty side)
    (admissible : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      AdmissibleAt side value pure (curve zero)) :
    SoundAt (Safe.ret (Safe.of_pure pure Measure.Set.univ)) (GeneratedAt.ret value pure) loss := by
  intro curve dualInput related inside
  have valueSafe := Safe.of_pure pure Measure.Set.univ
  have dualSafe := Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ
  have outcomeRel := meaning_outcomeRelated value pure related
    (admissible curve dualInput related inside)
  have lossRel := loss.related curve dualInput related inside _ _ outcomeRel
  refine ⟨fun step => loss.value (curve step) (Safe.Meaning.meaning value valueSafe (curve step)),
    (loss.dual dualInput (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput)).2,
    ⟨one, one_positive, fun step _ => by
      dsimp only
      rw [Code.kernelAt_ret value _ valueSafe]
      exact Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
        (loss.value_measurable (curve (side.along step)))⟩,
    lossRel.2, ?_⟩
  rw [GeneratedAt.ret_kernel]
  have est := Estimates.dirac
    (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue)
    (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)
  have primalEq : loss.primalReadout dualInput
        (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue) =
      loss.value (curve zero) (Safe.Meaning.meaning value valueSafe (curve zero)) := by
    rw [lossRel.1]
    show mul _ (base.rat 1) = _
    rw [show base.rat 1 = one from ofRat_one, mul_one]
  have tangentEq : loss.tangentReadout dualInput
        (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue) =
      (loss.dual dualInput
        (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput)).2 := by
    show add (mul _ (base.rat 1)) (mul _ (base.rat 0)) = _
    rw [show base.rat 1 = one from ofRat_one, show base.rat 0 = zero from ofRat_zero, mul_one,
      mul_zero, add_zero]
  rw [primalEq, tangentEq] at est
  exact est

@[trust_claim] theorem unary {argument result : Ty} (op : UnaryOp argument result)
    (value : context ⊢ argument) (pure : Pure value) (loss : LossAt context result side)
    (admissible : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      AdmissibleAt side (.unary op value) pure (curve zero)) :
    SoundAt (Safe.ret (Safe.of_pure (phrase := .unary op value) pure Measure.Set.univ))
      (GeneratedAt.unary op value pure) loss :=
  SoundAt.ret (.unary op value) pure loss admissible

@[trust_claim] theorem nullary {result : Ty} (op : NullaryOp result)
    (loss : LossAt context result side) :
    SoundAt (Safe.ret (Safe.of_pure (phrase := .nullary op) rfl Measure.Set.univ))
      (GeneratedAt.nullary context op) loss :=
  SoundAt.ret (.nullary op) rfl loss fun _ _ _ _ _ _ => trivial

/-- Step 1: Score rule at the law, for any QBS context. -/
@[trust_claim] theorem score (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (loss : LossAt context .unit side)
    (admissible : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      AdmissibleAt side weight pure (curve zero)) :
    SoundAt (Safe.score (Safe.of_pure pure Measure.Set.univ)) (GeneratedAt.score weight pure)
      loss := by
  intro curve dualInput related inside
  have weightSafe := Safe.of_pure pure Measure.Set.univ
  have dualSafe := Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ
  have weightRel := meaning_outcomeRelated weight pure related
    (admissible curve dualInput related inside)
  obtain ⟨wRaw, dwRaw, hW, hDW, hWRel⟩ := weightRel
  have unitRel : OutcomeRelated side .unit (fun _ => ()) () :=
    ⟨fun _ => (), (), fun _ => rfl, rfl, ⟨NearZeroOn.of_forall fun _ => rfl, rfl⟩⟩
  have lossRel := loss.related curve dualInput related inside _ _ unitRel
  have wValEq : ∀ step, (Safe.Meaning.meaning weight weightSafe (curve step)).val = (wRaw step).val :=
    fun step => congrArg Subtype.val (hW step)
  have dwValEq :
      Dual.embedJet (Dual.projectJet (Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput)) =
        Dual.embedJet (Dual.projectJet dwRaw) := by
    rw [show Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput = dwRaw from
      Prod.ext hDW.1 hDW.2]
  have weightBase : (Safe.Meaning.meaning weight weightSafe (curve zero)).val =
      (Dual.projectJet (Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput)).1 := by
    rw [wValEq zero]
    rw [show Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput = dwRaw from
      Prod.ext hDW.1 hDW.2]
    exact hWRel.1
  have weightDeriv : HasDerivativeOn side
      (fun step => (Safe.Meaning.meaning weight weightSafe (curve step)).val) zero
      (Dual.projectJet (Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput)).2 := by
    have funEq : (fun step => (Safe.Meaning.meaning weight weightSafe (curve step)).val) =
        fun step => (wRaw step).val := funext wValEq
    rw [funEq, show Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput = dwRaw from
      Prod.ext hDW.1 hDW.2]
    exact hWRel.2
  have prodDeriv := hasDerivativeOn_mul lossRel.2 weightDeriv
  rw [lossRel.1, weightBase] at prodDeriv
  refine ⟨fun step => mul (loss.value (curve step) ())
      (Safe.Meaning.meaning weight weightSafe (curve step)).val,
    _,
    ⟨one, one_positive, fun step _ => by
      dsimp only
      rw [Code.kernelAt_score weight _ weightSafe, mul_comm]
      exact Probability.Measure.smul_hasRealIntegral _ _ _
        (Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
          (loss.value_measurable (curve (side.along step))))⟩,
    prodDeriv, ?_⟩
  rw [GeneratedAt.score_kernel]
  have est := Estimates.dirac
    ((), Dual.embedJet (Dual.projectJet
      (Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput)))
    (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)
  have primalEq : loss.primalReadout dualInput
        ((), Dual.embedJet (Dual.projectJet
          (Safe.Meaning.meaning (Dual.Core.dualValue weight) dualSafe dualInput))) =
      mul (loss.value (curve zero) ())
        (Safe.Meaning.meaning weight weightSafe (curve zero)).val := by
    rw [lossRel.1, weightBase]
    rfl
  rw [primalEq] at est
  exact est

/-- Step 2: Uniform rule at the law, for any QBS context. -/
@[trust_claim] theorem uniform (loss : LossAt context (.real .unitInterval) side)
    (dominated : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
          HasDominatedDifferenceQuotients family zero side) :
    SoundAt (Safe.prim .uniform Safe.argsNil) (GeneratedAt.uniform context) loss := by
  intro curve dualInput related inside
  obtain ⟨family, agrees, dom⟩ := dominated curve dualInput related inside
  have drawRelated : ∀ draw : UnitInterval,
      loss.value (curve zero) draw = (loss.dual dualInput draw).1 ∧
        HasDerivativeOn side (fun step => loss.value (curve step) draw) zero
          (loss.dual dualInput draw).2 := fun draw =>
    loss.related curve dualInput related inside (fun _ => draw) draw
      ⟨fun _ => draw, draw, fun _ => rfl, rfl, ⟨NearZeroOn.of_forall fun _ => rfl, rfl⟩⟩
  have differentiable : HasPointwiseDerivative family zero
      (fun draw => (loss.dual dualInput draw).2) side := by
    intro draw
    have same : (fun step => family.integrand step draw) = fun step => loss.value (curve step) draw :=
      funext fun step => agrees step draw
    rw [same]
    exact (drawRelated draw).2
  have dualMeas : MeasurableMap unitBorel borel fun draw => (loss.dual dualInput draw).2 :=
    MeasurableMap.comp (Measure.Space.second_measurable _ _)
      (MeasurableMap.comp (loss.dual_measurable dualInput)
        (FirstOrder.Values.ofAtomic_measurable (.real .unitInterval)))
  obtain ⟨slope, estimates, jet⟩ := Estimates.interchange_dominated dom differentiable dualMeas
  have mapUniform : ∀ (ctx : Ctx) (s : Safe (.prim .uniform .argsNil :
        Code ctx .prob (.real .unitInterval)) Measure.Set.univ)
      (input : (environment ctx).Carrier) (f : UnitInterval → selection.Carrier)
      (fMeas : MeasurableMap (space (.real .unitInterval)).toMeasurable borel f)
      (val : selection.Carrier),
      HasRealIntegral uniform01 f val →
        HasRealIntegral (kernelAt (.prim .uniform .argsNil) s input) f val := by
    intro ctx s input f fMeas val int
    have uEq := Code.kernelAt_uniform s input
    rw [← uEq] at int
    exact (Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _
      (MeasurableMap.comp fMeas (FirstOrder.Values.ofAtomic_measurable (.real .unitInterval)))).mp
      int
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, jet.derivative, ?_⟩
  · exact mapUniform context (Safe.prim .uniform Safe.argsNil) (curve (side.along step))
      (loss.value (curve (side.along step))) (loss.value_measurable _) (family.value (side.along step))
      ((family.certified (side.along step)).congr fun draw => agrees (side.along step) draw)
  · change Estimates _ (loss.primalReadout dualInput) (loss.tangentReadout dualInput) _ _
    rw [GeneratedAt.uniform_kernel]
    erw [Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
        (loss.tangentReadout_measurable dualInput)]
    refine ⟨mapUniform (Dual.Core.dualCtx context) _ dualInput _
        (MeasurableMap.comp (loss.primalReadout_measurable dualInput)
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval)) (space Dual.Core.Jet)
              Code.unitJetValue)).toMeasurable) _
        (estimates.primalMean.congr fun draw => ?_),
      mapUniform (Dual.Core.dualCtx context) _ dualInput _
        (MeasurableMap.comp (loss.tangentReadout_measurable dualInput)
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval)) (space Dual.Core.Jet)
              Code.unitJetValue)).toMeasurable) _
        (estimates.tangentMean.congr fun draw => ?_)⟩
    · rw [agrees zero draw, (drawRelated draw).1]
      show (loss.dual dualInput draw).1 = mul (loss.dual dualInput draw).1 (base.rat 1)
      rw [show base.rat 1 = one from ofRat_one, mul_one]
    · show (loss.dual dualInput draw).2 =
        add (mul (loss.dual dualInput draw).2 (base.rat 1))
          (mul (loss.dual dualInput draw).1 (base.rat 0))
      rw [show base.rat 1 = one from ofRat_one, show base.rat 0 = zero from ofRat_zero,
        mul_one, mul_zero, add_zero]

/-- Step 2: Lift rule at the law. -/
@[trust_claim] theorem lift {ty : Ty} {code : Code context .prob ty}
    {safe : Safe code Measure.Set.univ} {shape : Code.ReadoutShape}
    {generated : GeneratedAt context ty shape} {loss : LossAt context ty side}
    (sound : SoundAt safe generated loss) :
    SoundAt (Safe.lift safe) generated loss :=
  transport (fun input => (Code.kernelAt_lift code (Safe.lift safe) safe input).symm) sound

/-- Step 2: Sum case split at the law, for arbitrary (including higher-order)
branch payload types `left` and `right`. -/
@[trust_claim] theorem sumCases {left right ty : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) (pure : Pure scrutinee)
    {firstCode : Code (left :: context) grade ty}
    {secondCode : Code (right :: context) grade ty}
    {firstSafe : Safe firstCode Measure.Set.univ}
    {secondSafe : Safe secondCode Measure.Set.univ}
    {shape : Code.ReadoutShape}
    {firstGenerated : GeneratedAt (left :: context) ty shape}
    {secondGenerated : GeneratedAt (right :: context) ty shape}
    (loss : LossAt context ty side)
    (admissible : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      AdmissibleAt side scrutinee pure (curve zero))
    (firstSound : SoundAt firstSafe firstGenerated (loss.weaken left))
    (secondSound : SoundAt secondSafe secondGenerated (loss.weaken right)) :
    SoundAt
      (Safe.sumCases (Safe.of_pure pure Measure.Set.univ)
        (Safe.safe_restrict _ (fun _ _ => trivial) firstSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) secondSafe))
      (GeneratedAt.sumCases scrutinee pure firstGenerated secondGenerated) loss := by
  intro curve dualInput related inside
  have scrutineeSafe := Safe.of_pure pure Measure.Set.univ
  have dualScrutineeSafe := Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ
  obtain ⟨raw, dualRaw, hEnv, hDualEnv, hDualRel⟩ := related
  have hAdm := admissible curve dualInput ⟨raw, dualRaw, hEnv, hDualEnv, hDualRel⟩ inside
    (raw zero) (hEnv zero)
  have hScrutRel := Dual.dualValue_related scrutinee pure hDualRel hAdm
  have hScrutSem : ∀ step, Space.Relation.Related (.sum left right)
      (Safe.Meaning.meaning scrutinee scrutineeSafe (curve step))
      (scrutinee.eval base pure (raw step)) := fun step =>
    Safe.Relation.meaning_related scrutinee pure scrutineeSafe (curve step) (raw step) (hEnv step)
  have hDualScrutSem : Space.Relation.Related (.sum (Dual.Core.dualTy left) (Dual.Core.dualTy right))
      (Safe.Meaning.meaning (Dual.Core.dualValue scrutinee) dualScrutineeSafe dualInput)
      ((Dual.Core.dualValue scrutinee).eval base (Dual.Core.dualValue_pure pure) dualRaw) :=
    Safe.Relation.meaning_related (Dual.Core.dualValue scrutinee) (Dual.Core.dualValue_pure pure)
      dualScrutineeSafe dualInput dualRaw hDualEnv
  cases hDualVal : Safe.Meaning.meaning (Dual.Core.dualValue scrutinee) dualScrutineeSafe dualInput with
  | inl dualPayload =>
      rw [hDualVal] at hDualScrutSem
      cases hDualRaw : (Dual.Core.dualValue scrutinee).eval base (Dual.Core.dualValue_pure pure) dualRaw with
      | inr _ => rw [hDualRaw] at hDualScrutSem; exact False.elim hDualScrutSem
      | inl dualRawPayload =>
          rw [hDualRaw] at hDualScrutSem hScrutRel
          obtain ⟨branchRaw, nearRaw, branchRel⟩ := hScrutRel
          have atZero := NearZeroOn.at_zero nearRaw
          dsimp only at atZero
          have zeroInl := hScrutSem zero
          rw [atZero] at zeroInl
          cases hZeroSem : Safe.Meaning.meaning scrutinee scrutineeSafe (curve zero) with
          | inr _ => rw [hZeroSem] at zeroInl; exact False.elim zeroInl
          | inl defaultPayload =>
              let branchSem : selection.Carrier → (space left).Carrier := fun step =>
                match Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                | .inl payload => payload
                | .inr _ => defaultPayload
              have nearSem : NearZeroOn side fun step =>
                  Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) =
                    Sum.inl (branchSem step) :=
                nearRaw.mono fun step eqRaw => by
                  dsimp only at eqRaw
                  have r := hScrutSem step
                  rw [eqRaw] at r
                  dsimp only [branchSem]
                  cases hS : Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                  | inl payload => rfl
                  | inr _ => rw [hS] at r; exact False.elim r
              let branchRawTotal : selection.Carrier → left.denote base := fun step =>
                match scrutinee.eval base pure (raw step) with
                | .inl p => p
                | .inr _ => branchRaw zero
              have branchCurveRel : CurveRelated side (left :: context)
                  (fun step => (branchSem step, curve step)) (dualPayload, dualInput) := by
                have rawAgree : Dual.Relation.AgreeNear side branchRawTotal branchRaw :=
                  nearRaw.mono fun step eqRaw => by
                    dsimp only at eqRaw
                    dsimp only [branchRawTotal]
                    rw [eqRaw]
                have relTotal : Dual.Relation.Related side left branchRawTotal dualRawPayload :=
                  Dual.Relation.Related.congr_near left (rawAgree.mono fun _ h => h.symm) branchRel
                have hPoint : ∀ step, Space.Relation.Related left (branchSem step) (branchRawTotal step) := by
                  intro step
                  have r := hScrutSem step
                  dsimp only [branchSem, branchRawTotal]
                  cases hS : Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                  | inl p =>
                      rw [hS] at r
                      cases hR : scrutinee.eval base pure (raw step) with
                      | inl q => rw [hR] at r; exact r
                      | inr _ => rw [hR] at r; exact False.elim r
                  | inr _ =>
                      rw [hS] at r
                      cases hR : scrutinee.eval base pure (raw step) with
                      | inl _ => rw [hR] at r; exact False.elim r
                      | inr _ =>
                          rw [hZeroSem] at zeroInl
                          exact zeroInl
                exact ⟨fun step => (branchRawTotal step, raw step), (dualRawPayload, dualRaw),
                  fun step => ⟨hPoint step, hEnv step⟩, ⟨hDualScrutSem, hDualEnv⟩,
                  ⟨relTotal, hDualRel⟩⟩
              obtain ⟨objective, slope, near, derivative, estimates⟩ :=
                firstSound (fun step => (branchSem step, curve step)) (dualPayload, dualInput)
                  branchCurveRel inside
              refine ⟨objective, slope, ?_, derivative, ?_⟩
              · refine (NearZeroOn.and near nearSem).mono fun step both => ?_
                rw [Code.kernelAt_sumCases scrutinee firstCode secondCode _ scrutineeSafe firstSafe
                    secondSafe (curve step), both.2]
                exact both.1
              · rw [show (GeneratedAt.sumCases scrutinee pure firstGenerated secondGenerated).kernel
                      dualInput = firstGenerated.kernel (dualPayload, dualInput) from by
                    change kernelAt (.sumCases (Dual.Core.dualValue scrutinee)
                      firstGenerated.program secondGenerated.program) _ dualInput = _
                    erw [Code.kernelAt_sumCases _ _ _ _ dualScrutineeSafe firstGenerated.safe
                        secondGenerated.safe dualInput, hDualVal]]
                exact LossDataAt.weaken_estimates loss.toLossDataAt left estimates
  | inr dualPayload =>
      rw [hDualVal] at hDualScrutSem
      cases hDualRaw : (Dual.Core.dualValue scrutinee).eval base (Dual.Core.dualValue_pure pure) dualRaw with
      | inl _ => rw [hDualRaw] at hDualScrutSem; exact False.elim hDualScrutSem
      | inr dualRawPayload =>
          rw [hDualRaw] at hDualScrutSem hScrutRel
          obtain ⟨branchRaw, nearRaw, branchRel⟩ := hScrutRel
          have atZero := NearZeroOn.at_zero nearRaw
          dsimp only at atZero
          have zeroInr := hScrutSem zero
          rw [atZero] at zeroInr
          cases hZeroSem : Safe.Meaning.meaning scrutinee scrutineeSafe (curve zero) with
          | inl _ => rw [hZeroSem] at zeroInr; exact False.elim zeroInr
          | inr defaultPayload =>
              let branchSem : selection.Carrier → (space right).Carrier := fun step =>
                match Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                | .inl _ => defaultPayload
                | .inr payload => payload
              have nearSem : NearZeroOn side fun step =>
                  Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) =
                    Sum.inr (branchSem step) :=
                nearRaw.mono fun step eqRaw => by
                  dsimp only at eqRaw
                  have r := hScrutSem step
                  rw [eqRaw] at r
                  dsimp only [branchSem]
                  cases hS : Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                  | inr payload => rfl
                  | inl _ => rw [hS] at r; exact False.elim r
              let branchRawTotal : selection.Carrier → right.denote base := fun step =>
                match scrutinee.eval base pure (raw step) with
                | .inl _ => branchRaw zero
                | .inr p => p
              have branchCurveRel : CurveRelated side (right :: context)
                  (fun step => (branchSem step, curve step)) (dualPayload, dualInput) := by
                have rawAgree : Dual.Relation.AgreeNear side branchRawTotal branchRaw :=
                  nearRaw.mono fun step eqRaw => by
                    dsimp only at eqRaw
                    dsimp only [branchRawTotal]
                    rw [eqRaw]
                have relTotal : Dual.Relation.Related side right branchRawTotal dualRawPayload :=
                  Dual.Relation.Related.congr_near right (rawAgree.mono fun _ h => h.symm) branchRel
                have hPoint : ∀ step, Space.Relation.Related right (branchSem step) (branchRawTotal step) := by
                  intro step
                  have r := hScrutSem step
                  dsimp only [branchSem, branchRawTotal]
                  cases hS : Safe.Meaning.meaning scrutinee scrutineeSafe (curve step) with
                  | inr p =>
                      rw [hS] at r
                      cases hR : scrutinee.eval base pure (raw step) with
                      | inr q => rw [hR] at r; exact r
                      | inl _ => rw [hR] at r; exact False.elim r
                  | inl _ =>
                      rw [hS] at r
                      cases hR : scrutinee.eval base pure (raw step) with
                      | inr _ => rw [hR] at r; exact False.elim r
                      | inl _ =>
                          rw [hZeroSem] at zeroInr
                          exact zeroInr
                exact ⟨fun step => (branchRawTotal step, raw step), (dualRawPayload, dualRaw),
                  fun step => ⟨hPoint step, hEnv step⟩, ⟨hDualScrutSem, hDualEnv⟩,
                  ⟨relTotal, hDualRel⟩⟩
              obtain ⟨objective, slope, near, derivative, estimates⟩ :=
                secondSound (fun step => (branchSem step, curve step)) (dualPayload, dualInput)
                  branchCurveRel inside
              refine ⟨objective, slope, ?_, derivative, ?_⟩
              · refine (NearZeroOn.and near nearSem).mono fun step both => ?_
                rw [Code.kernelAt_sumCases scrutinee firstCode secondCode _ scrutineeSafe firstSafe
                    secondSafe (curve step), both.2]
                exact both.1
              · rw [show (GeneratedAt.sumCases scrutinee pure firstGenerated secondGenerated).kernel
                      dualInput = secondGenerated.kernel (dualPayload, dualInput) from by
                    change kernelAt (.sumCases (Dual.Core.dualValue scrutinee)
                      firstGenerated.program secondGenerated.program) _ dualInput = _
                    erw [Code.kernelAt_sumCases _ _ _ _ dualScrutineeSafe firstGenerated.safe
                        secondGenerated.safe dualInput, hDualVal]]
                exact LossDataAt.weaken_estimates loss.toLossDataAt right estimates

end SoundAt

/-! ### Step 3: Bind at the law -/

namespace LossDataAt

variable {context : Ctx} {first ty : Ty} {grade : Grade} {shape : Code.ReadoutShape}

theorem bind_related (loss : LossAt context ty side) {code : Code (first :: context) grade ty}
    (continuationSafe : Safe code Measure.Set.univ)
    (generated : GeneratedAt (first :: context) ty shape)
    (sound : SoundAt continuationSafe generated (loss.weaken first)) :
    (loss.toLossDataAt.bind continuationSafe generated).Related side := by
  intro curve dualInput related inside outcome dualOutcome outcomeRelated
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound (fun step => (outcome step, curve step)) (dualOutcome, dualInput)
      (CurveRelated.cons outcomeRelated related) inside
  have agree : Dual.Relation.AgreeNear side
      (fun step => signedIntegral (kernelAt code continuationSafe (outcome step, curve step))
        (loss.value (curve step)))
      objective := by
    obtain ⟨radius, positive, holds⟩ := near
    exact ⟨radius, positive, fun step small =>
      signedIntegral_eq (loss.value_measurable _) (holds step small)⟩
  refine ⟨?_, ?_⟩
  · show signedIntegral (kernelAt code continuationSafe (outcome zero, curve zero))
        (loss.value (curve zero)) =
      signedIntegral (generated.kernel (dualOutcome, dualInput))
        (loss.primalReading dualInput shape)
    rw [signedIntegral_eq (loss.primalReading_measurable dualInput shape)
        (LossDataAt.weaken_estimates loss.toLossDataAt first estimates).primalMean]
    exact agree.at_zero
  · show HasDerivativeOn side _ zero
      (signedIntegral (generated.kernel (dualOutcome, dualInput))
        (loss.tangentReading dualInput shape))
    rw [signedIntegral_eq (loss.tangentReading_measurable dualInput shape)
        (LossDataAt.weaken_estimates loss.toLossDataAt first estimates).tangentMean]
    exact derivative.congr_near_zero (agree.mono fun _ equal => equal.symm)

end LossDataAt

namespace LossAt

variable {context : Ctx} {first ty : Ty} {grade : Grade} {shape : Code.ReadoutShape}

/-- The loss a bind hands its source at the law, for arbitrary bound type
`first` (including higher-order closures). -/
@[trust_claim] noncomputable def bind (loss : LossAt context ty side)
    {code : Code (first :: context) grade ty} (continuationSafe : Safe code Measure.Set.univ)
    (generated : GeneratedAt (first :: context) ty shape)
    (sound : SoundAt continuationSafe generated (loss.weaken first)) :
    LossAt context first side where
  toLossDataAt := loss.toLossDataAt.bind continuationSafe generated
  related := LossDataAt.bind_related loss continuationSafe generated sound

end LossAt

/-- Each entry of a law row has a dual result with a property. -/
def entriesEachAt {ty : Ty} (holds : (space (Dual.Core.dualTy ty)).Carrier → Prop) :
    (count : Nat) → (space (Code.entriesTy (Code.entryTy ty) count)).Carrier → Prop
  | 0, _ => True
  | count + 1, entries => holds entries.1.1 ∧ entriesEachAt holds count entries.2

/-- Every dual result a law delivery holds has a property. -/
def eachPointAt {ty : Ty} (holds : (space (Dual.Core.dualTy ty)).Carrier → Prop) :
    (shape : Code.ReadoutShape) → (space (shape.outputTy ty)).Carrier → Prop
  | .point, output => holds output.1
  | .terms count, output => entriesEachAt holds count output

theorem entriesEachAt_zip {ty : Ty}
    {first second third : (space (Dual.Core.dualTy ty)).Carrier → Prop}
    (combine : ∀ point, first point → second point → third point) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy ty) count)).Carrier) →
      entriesEachAt first count entries →
      entriesEachAt second count entries →
      entriesEachAt third count entries
  | 0, _, _, _ => trivial
  | count + 1, entries, ⟨firstHead, firstRest⟩, ⟨secondHead, secondRest⟩ =>
      ⟨combine _ firstHead secondHead, entriesEachAt_zip combine count entries.2 firstRest secondRest⟩

/-- Law-level bind integrability at one related law curve, supporting arbitrary
bound types `first` and arbitrary readout shapes. -/
@[trust_claim] structure BindIntegrableAt {context : Ctx} {first ty : Ty} {left right : Grade}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {sourceShape continuationShape : Code.ReadoutShape}
    (sourceSafe : Safe sourceCode Measure.Set.univ)
    (continuationSafe : Safe continuationCode Measure.Set.univ)
    (sourceGenerated : GeneratedAt context first sourceShape)
    (continuationGenerated : GeneratedAt (first :: context) ty continuationShape)
    (loss : LossDataAt context ty)
    (curve : selection.Carrier → (environment context).Carrier)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (side : Side := .two) : Prop where
  source_size : NearZeroOn side fun step => ENNReal.Finite
    (lintegral (kernelAt (.bind sourceCode continuationCode)
        (Safe.Meaning.bind_safe _ _ sourceSafe continuationSafe) (curve step))
      fun outcome => ENNReal.ofReal (abs (loss.value (curve step) outcome)))
  primal_size : ENNReal.Finite
    (lintegral ((GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.primalReading dualInput (sourceShape.bind continuationShape) outcome)))
  tangent_size : ENNReal.Finite
    (lintegral ((GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput)
      fun outcome => ENNReal.ofReal
        (abs (loss.tangentReading dualInput (sourceShape.bind continuationShape) outcome)))
  primal_fibers : (sourceGenerated.kernel dualInput).AE
    (eachPointAt (fun point => ∃ value : selection.Carrier,
      HasRealIntegral (continuationGenerated.kernel (point, dualInput))
        (loss.primalReading dualInput continuationShape) value) sourceShape)
  tangent_fibers : (sourceGenerated.kernel dualInput).AE
    (eachPointAt (fun point => ∃ value : selection.Carrier,
      HasRealIntegral (continuationGenerated.kernel (point, dualInput))
        (loss.tangentReading dualInput continuationShape) value) sourceShape)

section BindSemantics

variable {context : Ctx} {first ty : Ty}

private noncomputable def scaleEntriesValAt (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (space (Code.entriesTy (Code.entryTy ty) count)).Carrier →
      (space (Code.entriesTy (Code.entryTy ty) count)).Carrier
  | 0, entries => entries
  | count + 1, entries =>
      ((entries.1.1, scaleJet weight entries.1.2), scaleEntriesValAt weight count entries.2)

private noncomputable def scaleOutputValAt (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) →
      (space (shape.outputTy ty)).Carrier → (space (shape.outputTy ty)).Carrier
  | .point, entry => (entry.1, scaleJet weight entry.2)
  | .terms count, entries => scaleEntriesValAt weight count entries

private noncomputable def asEntriesValAt :
    (shape : Code.ReadoutShape) →
      (space (shape.outputTy ty)).Carrier →
      (space (Code.entriesTy (Code.entryTy ty) shape.width)).Carrier
  | .point, entry => (entry, ())
  | .terms _, entries => entries

private noncomputable def appendEntriesValAt {rest : Nat} :
    (width : Nat) →
      (space (Code.entriesTy (Code.entryTy ty) width)).Carrier →
      (space (Code.entriesTy (Code.entryTy ty) rest)).Carrier →
      (space (Code.entriesTy (Code.entryTy ty) (Code.entriesAppendWidth width rest))).Carrier
  | 0, _, tail => tail
  | width + 1, block, tail => (block.1, appendEntriesValAt width block.2 tail)

private theorem entriesPrimal_scaleAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy ty) count)).Carrier) →
      loss.entriesPrimal dualInput count (scaleEntriesValAt weight count entries) =
        mul weight.1.val (loss.entriesPrimal dualInput count entries)
  | 0, _ => (mul_zero _).symm
  | count + 1, entries => by
      show add (loss.primalReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
          (loss.entriesPrimal dualInput count (scaleEntriesValAt weight count entries.2)) = _
      rw [loss.primalReadout_scale, entriesPrimal_scaleAt loss dualInput weight count entries.2]
      exact (mul_add _ _ _).symm

private theorem entriesTangent_scaleAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy ty) count)).Carrier) →
      loss.entriesTangent dualInput count (scaleEntriesValAt weight count entries) =
        add (mul weight.2.val (loss.entriesPrimal dualInput count entries))
          (mul weight.1.val (loss.entriesTangent dualInput count entries))
  | 0, _ => by
      show zero = add (mul weight.2.val zero) (mul weight.1.val zero)
      rw [mul_zero, mul_zero, add_zero]
  | count + 1, entries => by
      show add (loss.tangentReadout dualInput (entries.1.1, scaleJet weight entries.1.2))
          (loss.entriesTangent dualInput count (scaleEntriesValAt weight count entries.2)) =
        add (mul weight.2.val (add _ _)) (mul weight.1.val (add _ _))
      rw [loss.tangentReadout_scale, entriesTangent_scaleAt loss dualInput weight count entries.2,
        mul_add, mul_add]
      ac_rfl

private theorem primalReading_scaleAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) →
      (output : (space (shape.outputTy ty)).Carrier) →
      loss.primalReading dualInput shape (scaleOutputValAt weight shape output) =
        mul weight.1.val (loss.primalReading dualInput shape output)
  | .point, output => loss.primalReadout_scale dualInput weight output
  | .terms count, output => entriesPrimal_scaleAt loss dualInput weight count output

private theorem tangentReading_scaleAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (weight : Dual.Core.Jet.denote base) :
    (shape : Code.ReadoutShape) →
      (output : (space (shape.outputTy ty)).Carrier) →
      loss.tangentReading dualInput shape (scaleOutputValAt weight shape output) =
        add (mul weight.2.val (loss.primalReading dualInput shape output))
          (mul weight.1.val (loss.tangentReading dualInput shape output))
  | .point, output => loss.tangentReadout_scale dualInput weight output
  | .terms count, output => entriesTangent_scaleAt loss dualInput weight count output

private theorem entriesPrimal_asEntriesAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      (output : (space (shape.outputTy ty)).Carrier) →
      loss.entriesPrimal dualInput shape.width (asEntriesValAt shape output) =
        loss.primalReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

private theorem entriesTangent_asEntriesAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (shape : Code.ReadoutShape) →
      (output : (space (shape.outputTy ty)).Carrier) →
      loss.entriesTangent dualInput shape.width (asEntriesValAt shape output) =
        loss.tangentReading dualInput shape output
  | .point, _ => add_zero _
  | .terms _, _ => rfl

private theorem entriesPrimal_appendAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) {rest : Nat}
    (tail : (space (Code.entriesTy (Code.entryTy ty) rest)).Carrier) :
    (width : Nat) →
      (block : (space (Code.entriesTy (Code.entryTy ty) width)).Carrier) →
      loss.entriesPrimal dualInput (Code.entriesAppendWidth width rest)
          (appendEntriesValAt width block tail) =
        add (loss.entriesPrimal dualInput width block) (loss.entriesPrimal dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _
          (loss.entriesPrimal dualInput (Code.entriesAppendWidth width rest)
            (appendEntriesValAt width block.2 tail)) = _
      rw [entriesPrimal_appendAt loss dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

private theorem entriesTangent_appendAt (loss : LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) {rest : Nat}
    (tail : (space (Code.entriesTy (Code.entryTy ty) rest)).Carrier) :
    (width : Nat) →
      (block : (space (Code.entriesTy (Code.entryTy ty) width)).Carrier) →
      loss.entriesTangent dualInput (Code.entriesAppendWidth width rest)
          (appendEntriesValAt width block tail) =
        add (loss.entriesTangent dualInput width block) (loss.entriesTangent dualInput rest tail)
  | 0, _ => (zero_add _).symm
  | width + 1, block => by
      show add _
          (loss.entriesTangent dualInput (Code.entriesAppendWidth width rest)
            (appendEntriesValAt width block.2 tail)) = _
      rw [entriesTangent_appendAt loss dualInput tail width block.2]
      exact (add_assoc _ _ _).symm

private theorem measurableMap_congr {α β : Type} {M : Measure.Space α} {N : Measure.Space β}
    {f g : α → β} (hf : MeasurableMap M N f) (eq : ∀ x, f x = g x) : MeasurableMap M N g :=
  (funext eq) ▸ hf

private theorem scaleEntry_meaning {ctx : Ctx} {ty : Ty} (weight : ctx ⊢ Dual.Core.Jet)
    (entry : ctx ⊢ Code.entryTy ty) (weightSafe : Safe weight Measure.Set.univ)
    (entrySafe : Safe entry Measure.Set.univ) (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (Code.scaleEntry weight entry)
        (GeneratedAt.scaleEntry_safe weightSafe entrySafe) input =
      ((Safe.Meaning.meaning entry entrySafe input).1,
        scaleJet (Safe.Meaning.meaning weight weightSafe input)
          (Safe.Meaning.meaning entry entrySafe input).2) := by
  refine (Safe.Rules.pair_apply (.projectFirst entry)
      (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
        weight (.projectSecond entry))
      (GeneratedAt.scaleEntry_safe weightSafe entrySafe)
      (Safe.projectFirst entrySafe)
      (GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
        weightSafe (Safe.projectSecond entrySafe)) input).trans ?_
  rw [Safe.Rules.projectFirst_apply entry (Safe.projectFirst entrySafe) entrySafe input,
    GeneratedAt.mulJet_meaning weight (.projectSecond entry) _ weightSafe
      (Safe.projectSecond entrySafe) input,
    Safe.Rules.projectSecond_apply entry (Safe.projectSecond entrySafe) entrySafe input]
  rfl

private theorem scaleEntries_meaning {ctx : Ctx} {ty : Ty} (weight : ctx ⊢ Dual.Core.Jet)
    (weightSafe : Safe weight Measure.Set.univ) (input : (environment ctx).Carrier) :
    (count : Nat) →
      (entries : ctx ⊢ Code.entriesTy (Code.entryTy ty) count) →
      (entriesSafe : Safe entries Measure.Set.univ) →
      Safe.Meaning.meaning (Code.scaleEntries weight count entries)
          (GeneratedAt.scaleEntries_safe weightSafe count entriesSafe) input =
        scaleEntriesValAt (Safe.Meaning.meaning weight weightSafe input) count
          (Safe.Meaning.meaning entries entriesSafe input)
  | 0, _, _ => rfl
  | count + 1, entries, entriesSafe => by
      refine (Safe.Rules.pair_apply (Code.scaleEntry weight (.projectFirst entries))
          (Code.scaleEntries weight count (.projectSecond entries))
          (GeneratedAt.scaleEntries_safe weightSafe (count + 1) entriesSafe)
          (GeneratedAt.scaleEntry_safe weightSafe (Safe.projectFirst entriesSafe))
          (GeneratedAt.scaleEntries_safe weightSafe count (Safe.projectSecond entriesSafe))
          input).trans ?_
      rw [scaleEntry_meaning weight (.projectFirst entries) weightSafe
          (Safe.projectFirst entriesSafe) input,
        scaleEntries_meaning weight weightSafe input count (.projectSecond entries)
          (Safe.projectSecond entriesSafe),
        Safe.Rules.projectFirst_apply entries _ entriesSafe input,
        Safe.Rules.projectSecond_apply entries _ entriesSafe input]
      rfl

private theorem scaleOutput_meaning {ctx : Ctx} {ty : Ty} (weight : ctx ⊢ Dual.Core.Jet)
    (weightSafe : Safe weight Measure.Set.univ) (input : (environment ctx).Carrier) :
    (shape : Code.ReadoutShape) →
      (output : ctx ⊢ shape.outputTy ty) →
      (outputSafe : Safe output Measure.Set.univ) →
      Safe.Meaning.meaning (Code.scaleOutput weight shape output)
          (GeneratedAt.scaleOutput_safe weightSafe shape outputSafe) input =
        scaleOutputValAt (Safe.Meaning.meaning weight weightSafe input) shape
          (Safe.Meaning.meaning output outputSafe input)
  | .point, output, outputSafe => scaleEntry_meaning weight output weightSafe outputSafe input
  | .terms count, output, outputSafe =>
      scaleEntries_meaning weight weightSafe input count output outputSafe

private theorem asEntries_meaning {ctx : Ctx} {ty : Ty} (input : (environment ctx).Carrier) :
    (shape : Code.ReadoutShape) →
      (output : ctx ⊢ shape.outputTy ty) →
      (outputSafe : Safe output Measure.Set.univ) →
      Safe.Meaning.meaning (Code.asEntries shape output)
          (GeneratedAt.asEntries_safe shape outputSafe) input =
        asEntriesValAt shape (Safe.Meaning.meaning output outputSafe input)
  | .point, output, outputSafe => by
      refine (Safe.Rules.pair_apply output .unit
          (GeneratedAt.asEntries_safe .point outputSafe) outputSafe Safe.unit input).trans ?_
      rw [Safe.Rules.unit_apply]
      rfl
  | .terms _, _, _ => rfl

private theorem appendEntries_meaning {ctx : Ctx} {ty : Ty} {rest : Nat}
    (tail : ctx ⊢ Code.entriesTy (Code.entryTy ty) rest) (tailSafe : Safe tail Measure.Set.univ)
    (input : (environment ctx).Carrier) :
    (width : Nat) →
      (block : ctx ⊢ Code.entriesTy (Code.entryTy ty) width) →
      (blockSafe : Safe block Measure.Set.univ) →
      Safe.Meaning.meaning (Code.appendEntries width block tail)
          (GeneratedAt.appendEntries_safe tailSafe width blockSafe) input =
        appendEntriesValAt width (Safe.Meaning.meaning block blockSafe input)
          (Safe.Meaning.meaning tail tailSafe input)
  | 0, _, _ => rfl
  | width + 1, block, blockSafe => by
      refine (Safe.Rules.pair_apply (.projectFirst block)
          (Code.appendEntries width (.projectSecond block) tail)
          (GeneratedAt.appendEntries_safe tailSafe (width + 1) blockSafe)
          (Safe.projectFirst blockSafe)
          (GeneratedAt.appendEntries_safe tailSafe width (Safe.projectSecond blockSafe))
          input).trans ?_
      rw [Safe.Rules.projectFirst_apply block _ blockSafe input,
        appendEntries_meaning tail tailSafe input width (.projectSecond block)
          (Safe.projectSecond blockSafe),
        Safe.Rules.projectSecond_apply block _ blockSafe input]
      rfl

private theorem rowValue_meaning (shape : Code.ReadoutShape) (count : Nat)
    (input : (environment (Code.rowCtx context first ty shape count)).Carrier) :
    Safe.Meaning.meaning (Code.rowValue (context := context) (first := first) (ty := ty) shape count)
        (GeneratedAt.rowValue_safe shape count) input =
      appendEntriesValAt shape.width
        (asEntriesValAt shape (scaleOutputValAt input.2.2.2.2.1.1.2 shape input.2.2.1))
        input.1 := by
  let wVal : Val (Code.rowCtx context first ty shape count) Dual.Core.Jet :=
    .projectSecond (.projectFirst (.var (.tail (.tail (.tail (.tail .head))))))
  let outVal : Val (Code.rowCtx context first ty shape count) (shape.outputTy ty) :=
    .var (.tail (.tail .head))
  have wSafe : Safe wVal Measure.Set.univ :=
    Safe.projectSecond (Safe.projectFirst (Safe.var _))
  have outSafe : Safe outVal Measure.Set.univ := Safe.var _
  have scaledSafe : Safe (Code.scaleOutput wVal shape outVal) Measure.Set.univ :=
    GeneratedAt.scaleOutput_safe wSafe shape outSafe
  have blockSafe : Safe (Code.asEntries shape (Code.scaleOutput wVal shape outVal)) Measure.Set.univ :=
    GeneratedAt.asEntries_safe shape scaledSafe
  change Safe.Meaning.meaning
      (Code.appendEntries shape.width (Code.asEntries shape (Code.scaleOutput wVal shape outVal))
        (.var .head))
      (GeneratedAt.appendEntries_safe (Safe.var .head) shape.width blockSafe) input = _
  rw [appendEntries_meaning (.var .head) (Safe.var .head) input shape.width _ blockSafe,
    asEntries_meaning input shape _ scaledSafe,
    scaleOutput_meaning wVal wSafe input shape outVal outSafe,
    Safe.Rules.projectSecond_apply _ _ (Safe.projectFirst (Safe.var _)) input,
    Safe.Rules.projectFirst_apply _ _ (Safe.var _) input,
    Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

private theorem fiber_estimatesAt {grade : Grade} {shape : Code.ReadoutShape}
    {code : Code (first :: context) grade ty} (loss : LossDataAt context ty)
    (continuationSafe : Safe code Measure.Set.univ)
    (generated : GeneratedAt (first :: context) ty shape)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (point : (space (Dual.Core.dualTy first)).Carrier)
    (primalFiber : ∃ value : selection.Carrier,
      HasRealIntegral (generated.kernel (point, dualInput))
        (loss.primalReading dualInput shape) value)
    (tangentFiber : ∃ value : selection.Carrier,
      HasRealIntegral (generated.kernel (point, dualInput))
        (loss.tangentReading dualInput shape) value) :
    Estimates (generated.kernel (point, dualInput))
      (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
      ((loss.bind continuationSafe generated).dual dualInput point).1
      ((loss.bind continuationSafe generated).dual dualInput point).2 := by
  obtain ⟨primalValue, primalIntegral⟩ := primalFiber
  obtain ⟨tangentValue, tangentIntegral⟩ := tangentFiber
  show Estimates _ _ _ (signedIntegral _ _) (signedIntegral _ _)
  rw [signedIntegral_eq (loss.primalReading_measurable dualInput shape) primalIntegral,
    signedIntegral_eq (loss.tangentReading_measurable dualInput shape) tangentIntegral]
  exact ⟨primalIntegral, tangentIntegral⟩

private theorem runEntriesAt_estimates {shape : Code.ReadoutShape}
    (loss : LossDataAt context ty) (bound : LossDataAt context first)
    (generated : GeneratedAt (first :: context) ty shape)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (count : Nat) →
      (entries : (space (Code.entriesTy (Code.entryTy first) count)).Carrier) →
      entriesEachAt
        (fun point =>
          Estimates (generated.kernel (point, dualInput))
            (loss.primalReading dualInput shape) (loss.tangentReading dualInput shape)
            (bound.dual dualInput point).1 (bound.dual dualInput point).2)
        count entries →
      Estimates
        (kernelAt (GeneratedAt.runEntriesAt generated count).program
          (GeneratedAt.runEntriesAt generated count).safe (entries, dualInput))
        (loss.entriesPrimal dualInput (Code.entriesBlocksWidth shape.width count))
        (loss.entriesTangent dualInput (Code.entriesBlocksWidth shape.width count))
        (bound.entriesPrimal dualInput count entries)
        (bound.entriesTangent dualInput count entries)
  | 0, entries, _ => by
      rw [GeneratedAt.runEntriesAt_zero_kernel]
      exact Estimates.dirac _ (loss.entriesPrimal_measurable dualInput 0)
        (loss.entriesTangent_measurable dualInput 0)
  | count + 1, entries, each => by
      have rest := runEntriesAt_estimates loss bound generated dualInput count entries.2 each.2
      have firstEst := each.1.linear entries.1.2.1.val entries.1.2.2.val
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
      let restFiber := GeneratedAt.runEntriesAt generated count
      let rowVal := Code.rowValue (context := context) (first := first) (ty := ty) shape count
      have rowSafe : Safe rowVal Measure.Set.univ := GeneratedAt.rowValue_safe shape count
      have step1 : kernelAt (GeneratedAt.runEntriesAt generated (count + 1)).program
            (GeneratedAt.runEntriesAt generated (count + 1)).safe (entries, dualInput) =
          (generated.kernel (entries.1.1, dualInput)).bind
            (continuationKernelAt
              (.bind (.ret (.projectSecond (.var (.tail (.tail .head)))))
                (.bind (restFiber.program.rename Code.Generated.skipEntry) (.ret rowVal)))
              (Safe.Meaning.bind_safe _ _
                (Safe.ret (Safe.projectSecond (Safe.var (.tail (.tail .head)))))
                (Safe.Meaning.bind_safe _ _
                  (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe)
                  (Safe.ret rowSafe)))
              (entries.1.1, entries, dualInput)) := by
        dsimp only [GeneratedAt.runEntriesAt]
        have innerSafe : Safe
            (.bind (generated.program.rename (Code.Generated.skipPair _))
              (.bind (.ret (.projectSecond (.var (.tail (.tail .head)))))
                (.bind (restFiber.program.rename Code.Generated.skipEntry) (.ret rowVal))))
            Measure.Set.univ :=
          Safe.Meaning.bind_safe _ _
            (Safe.rename generated.program (Code.Generated.skipPair _) generated.safe)
            (Safe.Meaning.bind_safe _ _
              (Safe.ret (Safe.projectSecond (Safe.var (.tail (.tail .head)))))
              (Safe.Meaning.bind_safe _ _
                (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe)
                (Safe.ret rowSafe)))
        erw [Code.kernelAt_ret_bind (.projectFirst (.projectFirst (.var .head))) _ _
            (Safe.projectFirst (Safe.projectFirst (Safe.var .head))) innerSafe (entries, dualInput)]
        have drawnEq : Safe.Meaning.meaning
            (.projectFirst (.projectFirst (.var .head)) :
              Val (Code.entriesTy (Code.entryTy first) (count + 1) :: Dual.Core.dualCtx context)
                (Dual.Core.dualTy first))
            (Safe.projectFirst (Safe.projectFirst (Safe.var .head))) (entries, dualInput) =
            entries.1.1 := by
          rw [Safe.Rules.projectFirst_apply _ _ (Safe.projectFirst (Safe.var .head)) _,
            Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _, Safe.Values.var_apply]
          rfl
        rw [drawnEq, Code.kernelAt_bind _ _ _
            (Safe.rename generated.program (Code.Generated.skipPair _) generated.safe)
            (Safe.Meaning.bind_safe _ _
              (Safe.ret (Safe.projectSecond (Safe.var (.tail (.tail .head)))))
              (Safe.Meaning.bind_safe _ _
                (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe)
                (Safe.ret rowSafe))) _]
        rw [Code.kernelAt_rename generated.program (Code.Generated.skipPair _) _ generated.safe
            (entries.1.1, entries, dualInput) (entries.1.1, dualInput)
            (fun boundVar => by cases boundVar <;> rfl)]
      rw [step1]
      refine Readout.Estimates.independent _
        (kernelAt restFiber.program restFiber.safe (entries.2, dualInput)) _
        (fun output restOut =>
          Safe.Meaning.meaning rowVal rowSafe
            (restOut, entries.2, output, entries.1.1, entries, dualInput))
        (fun output =>
          (Hom.comp (Safe.Meaning.meaning rowVal rowSafe)
            (Space.pair (Hom.identity _)
              (Hom.constant _ _ (entries.2, output, entries.1.1, entries, dualInput)))).toMeasurable)
        (fun output => by
          have tailSafe : Safe
              (.bind (restFiber.program.rename Code.Generated.skipEntry) (.ret rowVal))
              Measure.Set.univ :=
            Safe.Meaning.bind_safe _ _
              (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe)
              (Safe.ret rowSafe)
          rw [Code.continuationKernelAt_apply, Code.kernelAt_ret_bind _ _ _
              (Safe.projectSecond (Safe.var (.tail (.tail .head)))) tailSafe _]
          have remEq : Safe.Meaning.meaning
              (.projectSecond (.var (.tail (.tail .head))) :
                Val (shape.outputTy ty :: Dual.Core.dualTy first ::
                    Code.entriesTy (Code.entryTy first) (count + 1) :: Dual.Core.dualCtx context)
                  (Code.entriesTy (Code.entryTy first) count))
              (Safe.projectSecond (Safe.var (.tail (.tail .head))))
              (output, entries.1.1, entries, dualInput) = entries.2 := by
            rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _) _, Safe.Values.var_apply]
            rfl
          rw [remEq]
          refine (Code.kernelAt_bind_ret (restFiber.program.rename Code.Generated.skipEntry) rowVal
              tailSafe (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe) rowSafe
              (entries.2, output, entries.1.1, entries, dualInput) _ (fun _ => rfl)
              (Hom.comp (Safe.Meaning.meaning rowVal rowSafe)
                (Space.pair (Hom.identity _)
                  (Hom.constant _ _
                    (entries.2, output, entries.1.1, entries, dualInput)))).toMeasurable).trans ?_
          have renEq := Code.kernelAt_rename restFiber.program Code.Generated.skipEntry
            (Safe.rename restFiber.program Code.Generated.skipEntry restFiber.safe) restFiber.safe
            (entries.2, output, entries.1.1, entries, dualInput) (entries.2, dualInput)
            (fun boundVar => by cases boundVar <;> rfl)
          rw [renEq])
        (generated.kernel_isProbability _)
        (Code.kernelAt_isProbability restFiber.program restFiber.safe _)
        (loss.entriesPrimal_measurable dualInput _)
        (loss.entriesTangent_measurable dualInput _)
        (fun output restOut => by
          rw [rowValue_meaning, entriesPrimal_appendAt, entriesPrimal_asEntriesAt,
            primalReading_scaleAt])
        (fun output restOut => by
          rw [rowValue_meaning, entriesTangent_appendAt, entriesTangent_asEntriesAt,
            tangentReading_scaleAt])
        firstEst rest

private theorem bind_point_point_estimates {left right : Grade}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {sourceSafe : Safe sourceCode Measure.Set.univ}
    {continuationSafe : Safe continuationCode Measure.Set.univ}
    {sourceGenerated : GeneratedAt context first .point}
    {continuationGenerated : GeneratedAt (first :: context) ty .point}
    (loss : LossAt context ty side)
    {curve : selection.Carrier → (environment context).Carrier}
    {dualInput : (environment (Dual.Core.dualCtx context)).Carrier}
    (premises : BindIntegrableAt sourceSafe continuationSafe sourceGenerated continuationGenerated
      loss.toLossDataAt curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (sourceGenerated.kernel dualInput)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).primalReadout dualInput)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).tangentReadout dualInput)
      value slope) :
    Estimates ((GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  let prodVal :
      Val (Code.entryTy ty :: Dual.Core.dualTy first :: Code.entryTy first ::
          Dual.Core.dualCtx context) (Code.entryTy ty) :=
    .pair (.projectFirst (.var .head))
      (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
        (.projectSecond (.var (.tail (.tail .head)))) (.projectSecond (.var .head)))
  have prodSafe : Safe prodVal Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var .head))
      (GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
        (Safe.projectSecond (Safe.var (.tail (.tail .head))))
        (Safe.projectSecond (Safe.var .head)))
  have bindEq : (GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput =
      (sourceGenerated.kernel dualInput).bind
        (continuationKernelAt
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _))
              (.ret prodVal)))
          (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head)))
            (Safe.Meaning.bind_safe _ _
              (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
                continuationGenerated.safe)
              (Safe.ret prodSafe)))
          dualInput) := by
    exact Code.kernelAt_bind sourceGenerated.program _ _ sourceGenerated.safe _ dualInput
  rw [bindEq] at primalSize tangentSize ⊢
  erw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.primalReadout_measurable dualInput)] at primalSize
  erw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.tangentReadout_measurable dualInput)] at tangentSize
  refine Estimates.bind _ _ (loss.primalReadout_measurable dualInput)
    (loss.tangentReadout_measurable dualInput) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun entry fibers => ?_) estimates
  have prodEq : ∀ output,
      Safe.Meaning.meaning prodVal prodSafe (output, entry.1, entry, dualInput) =
        (output.1, scaleJet entry.2 output.2) := by
    intro output
    refine (Safe.Rules.pair_apply (.projectFirst (.var .head))
        (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
          (.projectSecond (.var (.tail (.tail .head)))) (.projectSecond (.var .head)))
        prodSafe
        (Safe.projectFirst (Safe.var .head))
        (GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
          (Safe.projectSecond (Safe.var (.tail (.tail .head))))
          (Safe.projectSecond (Safe.var .head)))
        (output, entry.1, entry, dualInput)).trans ?_
    rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _,
      GeneratedAt.mulJet_meaning _ _ _
        (Safe.projectSecond (Safe.var (.tail (.tail .head))))
        (Safe.projectSecond (Safe.var .head)) _,
      Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail .head))) _,
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head) _,
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  have innerBindSafe : Safe
      (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret prodVal))
      Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _
      (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
        continuationGenerated.safe)
      (Safe.ret prodSafe)
  have contSafe : Safe
      (.bind (.ret (.projectFirst (.var .head)))
        (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret prodVal)))
      Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head))) innerBindSafe
  have stepInner :
      continuationKernelAt
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _))
              (.ret prodVal))) contSafe dualInput entry =
        (continuationGenerated.kernel (entry.1, dualInput)).map
          (fun output => (output.1, scaleJet entry.2 output.2))
          (measurableMap_congr
            (Hom.comp (Safe.Meaning.meaning prodVal prodSafe)
              (Space.pair (Hom.identity _)
                (Hom.constant _ _ (entry.1, entry, dualInput)))).toMeasurable
            prodEq) := by
    rw [Code.continuationKernelAt_apply,
      Code.kernelAt_ret_bind _ _ _ (Safe.projectFirst (Safe.var .head)) innerBindSafe
        (entry, dualInput)]
    have drawnEq : Safe.Meaning.meaning
        (.projectFirst (.var .head) :
          Val (Code.entryTy first :: Dual.Core.dualCtx context) (Dual.Core.dualTy first))
        (Safe.projectFirst (Safe.var .head)) (entry, dualInput) = entry.1 := by
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _, Safe.Values.var_apply]
      rfl
    rw [drawnEq]
    refine (Code.kernelAt_bind_ret (continuationGenerated.program.rename (Code.Generated.skipPair _))
        prodVal innerBindSafe
        (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
          continuationGenerated.safe)
        prodSafe (entry.1, entry, dualInput)
        (fun output => (output.1, scaleJet entry.2 output.2)) prodEq
        (measurableMap_congr
          (Hom.comp (Safe.Meaning.meaning prodVal prodSafe)
            (Space.pair (Hom.identity _)
              (Hom.constant _ _ (entry.1, entry, dualInput)))).toMeasurable
          prodEq)).trans ?_
    congr 1
    exact Code.kernelAt_rename continuationGenerated.program (Code.Generated.skipPair _) _
      continuationGenerated.safe (entry.1, entry, dualInput) (entry.1, dualInput)
      (fun boundVar => by cases boundVar <;> rfl)
  rw [stepInner]
  erw [Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
      (loss.tangentReadout_measurable dualInput)]
  have fiber := fiber_estimatesAt loss.toLossDataAt continuationSafe continuationGenerated dualInput
    entry.1 fibers.1 fibers.2
  have scaled := fiber.linear entry.2.1.val entry.2.2.val
  have primalEq : mul entry.2.1.val
        ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).1 =
      (loss.toLossDataAt.bind continuationSafe continuationGenerated).primalReadout dualInput entry :=
    mul_comm _ _
  have tangentEq : add
        (mul entry.2.2.val
          ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).1)
        (mul entry.2.1.val
          ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).2) =
      (loss.toLossDataAt.bind continuationSafe continuationGenerated).tangentReadout dualInput entry := by
    show add (mul entry.2.2.val _) (mul entry.2.1.val _) =
      add (mul _ entry.2.1.val) (mul _ entry.2.2.val)
    rw [mul_comm entry.2.2.val _, mul_comm entry.2.1.val _, add_comm]
  rw [primalEq, tangentEq] at scaled
  exact scaled.congr (fun output => (loss.primalReadout_scale dualInput entry.2 output).symm)
    (fun output => (loss.tangentReadout_scale dualInput entry.2 output).symm)

private theorem bind_point_terms_estimates {left right : Grade} {count : Nat}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {sourceSafe : Safe sourceCode Measure.Set.univ}
    {continuationSafe : Safe continuationCode Measure.Set.univ}
    {sourceGenerated : GeneratedAt context first .point}
    {continuationGenerated : GeneratedAt (first :: context) ty (.terms count)}
    (loss : LossAt context ty side)
    {curve : selection.Carrier → (environment context).Carrier}
    {dualInput : (environment (Dual.Core.dualCtx context)).Carrier}
    (premises : BindIntegrableAt sourceSafe continuationSafe sourceGenerated continuationGenerated
      loss.toLossDataAt curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (sourceGenerated.kernel dualInput)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).primalReadout dualInput)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).tangentReadout dualInput)
      value slope) :
    Estimates ((GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput)
      (loss.entriesPrimal dualInput count) (loss.entriesTangent dualInput count) value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  let scaledVal :
      Val (Code.entriesTy (Code.entryTy ty) count :: Dual.Core.dualTy first ::
          Code.entryTy first :: Dual.Core.dualCtx context)
        (Code.entriesTy (Code.entryTy ty) count) :=
    Code.scaleEntries (.projectSecond (.var (.tail (.tail .head)))) count (.var .head)
  have scaledSafe : Safe scaledVal Measure.Set.univ :=
    GeneratedAt.scaleEntries_safe (Safe.projectSecond (Safe.var (.tail (.tail .head)))) count
      (Safe.var .head)
  have bindEq : (GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput =
      (sourceGenerated.kernel dualInput).bind
        (continuationKernelAt
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _))
              (.ret scaledVal)))
          (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head)))
            (Safe.Meaning.bind_safe _ _
              (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
                continuationGenerated.safe)
              (Safe.ret scaledSafe)))
          dualInput) :=
    Code.kernelAt_bind sourceGenerated.program _ _ sourceGenerated.safe _ dualInput
  rw [bindEq] at primalSize tangentSize ⊢
  erw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.entriesPrimal_measurable dualInput count)] at primalSize
  erw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.entriesTangent_measurable dualInput count)] at tangentSize
  refine Estimates.bind _ _ (loss.entriesPrimal_measurable dualInput count)
    (loss.entriesTangent_measurable dualInput count) primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun entry fibers => ?_) estimates
  have scaledEq : ∀ output,
      Safe.Meaning.meaning scaledVal scaledSafe (output, entry.1, entry, dualInput) =
        scaleEntriesValAt entry.2 count output := by
    intro output
    have h := scaleEntries_meaning (.projectSecond (.var (.tail (.tail .head))))
      (Safe.projectSecond (Safe.var (.tail (.tail .head))))
      (output, entry.1, entry, dualInput) count (.var .head) (Safe.var .head)
    rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _) _, Safe.Values.var_apply,
      Safe.Values.var_apply] at h
    exact h
  have innerBindSafe : Safe
      (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret scaledVal))
      Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _
      (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
        continuationGenerated.safe)
      (Safe.ret scaledSafe)
  have contSafe : Safe
      (.bind (.ret (.projectFirst (.var .head)))
        (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret scaledVal)))
      Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head))) innerBindSafe
  have stepInner :
      continuationKernelAt
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _))
              (.ret scaledVal))) contSafe dualInput entry =
        (continuationGenerated.kernel (entry.1, dualInput)).map
          (scaleEntriesValAt entry.2 count)
          (measurableMap_congr
            (Hom.comp (Safe.Meaning.meaning scaledVal scaledSafe)
              (Space.pair (Hom.identity _)
                (Hom.constant _ _ (entry.1, entry, dualInput)))).toMeasurable
            scaledEq) := by
    rw [Code.continuationKernelAt_apply,
      Code.kernelAt_ret_bind _ _ _ (Safe.projectFirst (Safe.var .head)) innerBindSafe
        (entry, dualInput)]
    have drawnEq : Safe.Meaning.meaning
        (.projectFirst (.var .head) :
          Val (Code.entryTy first :: Dual.Core.dualCtx context) (Dual.Core.dualTy first))
        (Safe.projectFirst (Safe.var .head)) (entry, dualInput) = entry.1 := by
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _, Safe.Values.var_apply]
      rfl
    rw [drawnEq]
    refine (Code.kernelAt_bind_ret (continuationGenerated.program.rename (Code.Generated.skipPair _))
        scaledVal innerBindSafe
        (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
          continuationGenerated.safe)
        scaledSafe (entry.1, entry, dualInput)
        (scaleEntriesValAt entry.2 count) scaledEq
        (measurableMap_congr
          (Hom.comp (Safe.Meaning.meaning scaledVal scaledSafe)
            (Space.pair (Hom.identity _)
              (Hom.constant _ _ (entry.1, entry, dualInput)))).toMeasurable
          scaledEq)).trans ?_
    congr 1
    exact Code.kernelAt_rename continuationGenerated.program (Code.Generated.skipPair _) _
      continuationGenerated.safe (entry.1, entry, dualInput) (entry.1, dualInput)
      (fun boundVar => by cases boundVar <;> rfl)
  rw [stepInner, Estimates.map_iff _ _ _ (loss.entriesPrimal_measurable dualInput count)
      (loss.entriesTangent_measurable dualInput count)]
  have fiber := fiber_estimatesAt loss.toLossDataAt continuationSafe continuationGenerated dualInput
    entry.1 fibers.1 fibers.2
  have scaled := fiber.linear entry.2.1.val entry.2.2.val
  have primalEq : mul entry.2.1.val
        ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).1 =
      (loss.toLossDataAt.bind continuationSafe continuationGenerated).primalReadout dualInput entry :=
    mul_comm _ _
  have tangentEq : add
        (mul entry.2.2.val
          ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).1)
        (mul entry.2.1.val
          ((loss.toLossDataAt.bind continuationSafe continuationGenerated).dual dualInput entry.1).2) =
      (loss.toLossDataAt.bind continuationSafe continuationGenerated).tangentReadout dualInput entry := by
    show add (mul entry.2.2.val _) (mul entry.2.1.val _) =
      add (mul _ entry.2.1.val) (mul _ entry.2.2.val)
    rw [mul_comm entry.2.2.val _, mul_comm entry.2.1.val _, add_comm]
  rw [primalEq, tangentEq] at scaled
  exact scaled.congr (fun output => (entriesPrimal_scaleAt loss.toLossDataAt dualInput entry.2 count output).symm)
    (fun output => (entriesTangent_scaleAt loss.toLossDataAt dualInput entry.2 count output).symm)

private theorem bind_terms_estimates {left right : Grade} {count : Nat}
    {continuationShape : Code.ReadoutShape}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {sourceSafe : Safe sourceCode Measure.Set.univ}
    {continuationSafe : Safe continuationCode Measure.Set.univ}
    {sourceGenerated : GeneratedAt context first (.terms count)}
    {continuationGenerated : GeneratedAt (first :: context) ty continuationShape}
    (loss : LossAt context ty side)
    {curve : selection.Carrier → (environment context).Carrier}
    {dualInput : (environment (Dual.Core.dualCtx context)).Carrier}
    (premises : BindIntegrableAt sourceSafe continuationSafe sourceGenerated continuationGenerated
      loss.toLossDataAt curve dualInput side)
    {value slope : selection.Carrier}
    (estimates : Estimates (sourceGenerated.kernel dualInput)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).entriesPrimal dualInput count)
      ((loss.toLossDataAt.bind continuationSafe continuationGenerated).entriesTangent dualInput count)
      value slope) :
    Estimates ((GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput)
      (loss.primalReading dualInput ((Code.ReadoutShape.terms count).bind continuationShape))
      (loss.tangentReading dualInput ((Code.ReadoutShape.terms count).bind continuationShape))
      value slope := by
  have primalSize := premises.primal_size
  have tangentSize := premises.tangent_size
  let fiber := GeneratedAt.runEntriesAt continuationGenerated count
  have bindEq : (GeneratedAt.bind sourceGenerated continuationGenerated).kernel dualInput =
      (sourceGenerated.kernel dualInput).bind
        (continuationKernelAt fiber.program fiber.safe dualInput) :=
    Code.kernelAt_bind sourceGenerated.program fiber.program _ sourceGenerated.safe fiber.safe
      dualInput
  rw [bindEq] at primalSize tangentSize ⊢
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.primalReading_measurable dualInput
        ((Code.ReadoutShape.terms count).bind continuationShape))] at primalSize
  rw [Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
      (loss.tangentReading_measurable dualInput
        ((Code.ReadoutShape.terms count).bind continuationShape))] at tangentSize
  refine Estimates.bind _ _
    (loss.primalReading_measurable dualInput
      ((Code.ReadoutShape.terms count).bind continuationShape))
    (loss.tangentReading_measurable dualInput
      ((Code.ReadoutShape.terms count).bind continuationShape))
    primalSize tangentSize
    ((premises.primal_fibers.and premises.tangent_fibers).mono fun entries fibers => ?_) estimates
  rw [Code.continuationKernelAt_apply]
  exact runEntriesAt_estimates loss.toLossDataAt
    (loss.toLossDataAt.bind continuationSafe continuationGenerated) continuationGenerated dualInput
    count entries
    (entriesEachAt_zip
      (fun point primal tangent =>
        fiber_estimatesAt loss.toLossDataAt continuationSafe continuationGenerated dualInput point
          primal tangent)
      count entries fibers.1 fibers.2)

end BindSemantics

namespace SoundAt

variable {context : Ctx}

/-- Step 3: Bind rule at the law, for arbitrary bound type `first` (including
higher-order closures) and arbitrary readout shapes. -/
@[trust_claim] theorem bind {first ty : Ty} {left right : Grade}
    {sourceCode : Code context left first} {continuationCode : Code (first :: context) right ty}
    {sourceSafe : Safe sourceCode Measure.Set.univ}
    {continuationSafe : Safe continuationCode Measure.Set.univ}
    {sourceShape continuationShape : Code.ReadoutShape}
    {sourceGenerated : GeneratedAt context first sourceShape}
    {continuationGenerated : GeneratedAt (first :: context) ty continuationShape}
    (loss : LossAt context ty side)
    (continuationSound : SoundAt continuationSafe continuationGenerated (loss.weaken first))
    (sourceSound : SoundAt sourceSafe sourceGenerated
      (LossAt.bind loss continuationSafe continuationGenerated continuationSound))
    (integrable : AlongRelatedAt (side := side) context loss.domain fun curve dualInput =>
      BindIntegrableAt sourceSafe continuationSafe sourceGenerated continuationGenerated
        loss.toLossDataAt curve dualInput side) :
    SoundAt (Safe.Meaning.bind_safe _ _ sourceSafe continuationSafe)
      (GeneratedAt.bind sourceGenerated continuationGenerated) loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sourceSound curve dualInput related inside
  have premises := integrable curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near premises.source_size
    refine ⟨radius, positive, fun step small => ?_⟩
    obtain ⟨outer, size⟩ := holds step small
    have kEq := Code.kernelAt_bind sourceCode continuationCode
      (Safe.Meaning.bind_safe _ _ sourceSafe continuationSafe) sourceSafe continuationSafe
      (curve (side.along step))
    rw [kEq] at size ⊢
    refine Probability.Inference.Derivative.Continuous.hasRealIntegral_bind _ _
      (loss.value_measurable (curve (side.along step)))
      ((Probability.Inference.Derivative.Continuous.sizeFinite_bind_iff _ _
          (loss.value_measurable (curve (side.along step)))).mp size)
      ((Probability.Inference.Derivative.Continuous.ae_hasRealIntegral_of_sizeFinite_bind _ _
          (loss.value_measurable (curve (side.along step))) size).mono fun point fiber => ?_)
      outer
    obtain ⟨val, integral⟩ := fiber
    replace integral : HasRealIntegral
        (kernelAt continuationCode continuationSafe (point, curve (side.along step)))
        (loss.value (curve (side.along step))) val := integral
    show HasRealIntegral _ _
      (signedIntegral (kernelAt continuationCode continuationSafe (point, curve (side.along step)))
        (loss.value (curve (side.along step))))
    rw [signedIntegral_eq (loss.value_measurable (curve (side.along step))) integral]
    exact integral
  · cases sourceShape with
    | point =>
        cases continuationShape with
        | point => exact bind_point_point_estimates loss premises estimates
        | terms count => exact bind_point_terms_estimates loss premises estimates
    | terms count => exact bind_terms_estimates loss premises estimates

end SoundAt

/-- Direct soundness for binding a pure return `.ret value` into any continuation,
at arbitrary higher-order bound type `first` (with no `FirstOrder`, singleton
measurability, or envelope premise). -/
@[trust_claim] theorem SoundAt.bindRet {context : Ctx} {first ty : Ty} {right : Grade}
    (value : context ⊢ first) (pure : Pure value)
    {continuationCode : Code (first :: context) right ty}
    {continuationSafe : Safe continuationCode Measure.Set.univ}
    {continuationGenerated : GeneratedAt (first :: context) ty .point}
    (loss : LossAt context ty side)
    (admissible : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      AdmissibleAt side value pure (curve zero))
    (continuationSound : SoundAt continuationSafe continuationGenerated (loss.weaken first)) :
    SoundAt (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.of_pure pure Measure.Set.univ))
        continuationSafe)
      (GeneratedAt.bind (GeneratedAt.ret value pure) continuationGenerated) loss := by
  intro curve dualInput related inside
  have valueSafe := Safe.of_pure pure Measure.Set.univ
  have dualSafe := Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ
  have outcomeRel := meaning_outcomeRelated value pure related
    (admissible curve dualInput related inside)
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    continuationSound
      (fun step => (Safe.Meaning.meaning value valueSafe (curve step), curve step))
      (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, dualInput)
      (CurveRelated.cons outcomeRel related) inside
  have est := LossDataAt.weaken_estimates loss.toLossDataAt first estimates
  let prodVal :
      Val (Code.entryTy ty :: Dual.Core.dualTy first :: Code.entryTy first ::
          Dual.Core.dualCtx context) (Code.entryTy ty) :=
    .pair (.projectFirst (.var .head))
      (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
        (.projectSecond (.var (.tail (.tail .head)))) (.projectSecond (.var .head)))
  have prodSafe : Safe prodVal Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var .head))
      (GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
        (Safe.projectSecond (Safe.var (.tail (.tail .head))))
        (Safe.projectSecond (Safe.var .head)))
  have prodEq : ∀ output,
      Safe.Meaning.meaning prodVal prodSafe
          (output,
            Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput,
            (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue),
            dualInput) =
        (output.1, scaleJet Code.unitJetValue output.2) := by
    intro output
    refine (Safe.Rules.pair_apply (.projectFirst (.var .head))
        (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
          (.projectSecond (.var (.tail (.tail .head)))) (.projectSecond (.var .head)))
        prodSafe
        (Safe.projectFirst (Safe.var .head))
        (GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
          (Safe.projectSecond (Safe.var (.tail (.tail .head))))
          (Safe.projectSecond (Safe.var .head)))
        _).trans ?_
    rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _,
      GeneratedAt.mulJet_meaning _ _ _
        (Safe.projectSecond (Safe.var (.tail (.tail .head))))
        (Safe.projectSecond (Safe.var .head)) _,
      Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail .head))) _,
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head) _,
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  let mapMeas : MeasurableMap (space (Code.entryTy ty)).toMeasurable
      (space (Code.entryTy ty)).toMeasurable
      (fun output => (output.1, scaleJet Code.unitJetValue output.2)) :=
    measurableMap_congr
      (Hom.comp (Safe.Meaning.meaning prodVal prodSafe)
        (Space.pair (Hom.identity _)
          (Hom.constant _ _
            (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput,
              (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput,
                Code.unitJetValue),
              dualInput)))).toMeasurable
      prodEq
  have genKernel :
      (GeneratedAt.bind (GeneratedAt.ret value pure) continuationGenerated).kernel dualInput =
        (continuationGenerated.kernel
            (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, dualInput)).map
          (fun output => (output.1, scaleJet Code.unitJetValue output.2)) mapMeas := by
    dsimp only [GeneratedAt.bind, GeneratedAt.kernel]
    have innerBindSafe : Safe
        (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret prodVal))
        Measure.Set.univ :=
      Safe.Meaning.bind_safe _ _
        (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
          continuationGenerated.safe)
        (Safe.ret prodSafe)
    have contSafe : Safe
        (.bind (.ret (.projectFirst (.var .head)))
          (.bind (continuationGenerated.program.rename (Code.Generated.skipPair _)) (.ret prodVal)))
        Measure.Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head))) innerBindSafe
    rw [Code.kernelAt_bind (GeneratedAt.ret value pure).program _ _ (GeneratedAt.ret value pure).safe
        contSafe dualInput,
      GeneratedAt.ret_kernel value pure dualInput, Measure.dirac_bind]
    rw [Code.continuationKernelAt_apply,
      Code.kernelAt_ret_bind _ _ _ (Safe.projectFirst (Safe.var .head)) innerBindSafe _]
    have drawnEq : Safe.Meaning.meaning
        (.projectFirst (.var .head) :
          Val (Code.entryTy first :: Dual.Core.dualCtx context) (Dual.Core.dualTy first))
        (Safe.projectFirst (Safe.var .head))
        ((Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue),
          dualInput) =
        Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput := by
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _, Safe.Values.var_apply]
      rfl
    rw [drawnEq]
    refine (Code.kernelAt_bind_ret (continuationGenerated.program.rename (Code.Generated.skipPair _))
        prodVal innerBindSafe
        (Safe.rename continuationGenerated.program (Code.Generated.skipPair _)
          continuationGenerated.safe)
        prodSafe _ (fun output => (output.1, scaleJet Code.unitJetValue output.2))
        prodEq mapMeas).trans ?_
    have renEq := Code.kernelAt_rename continuationGenerated.program
      (Code.Generated.skipPair (Code.entryTy first))
      (Safe.rename continuationGenerated.program (Code.Generated.skipPair (Code.entryTy first))
        continuationGenerated.safe)
      continuationGenerated.safe
      (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput,
        (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, Code.unitJetValue),
        dualInput)
      (Safe.Meaning.meaning (Dual.Core.dualValue value) dualSafe dualInput, dualInput)
      (fun boundVar => by cases boundVar <;> rfl)
    rw [renEq]
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · refine near.mono fun step holds => ?_
    rw [Code.kernelAt_ret_bind value continuationCode _ valueSafe continuationSafe (curve step)]
    exact holds
  · change Estimates ((GeneratedAt.bind (GeneratedAt.ret value pure) continuationGenerated).kernel
        dualInput) (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
        (objective zero) slope
    rw [genKernel]
    erw [Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
        (loss.tangentReadout_measurable dualInput)]
    refine est.congr (fun output => ?_) (fun output => ?_)
    · rw [loss.primalReadout_scale dualInput Code.unitJetValue output,
        show Code.unitJetValue.1.val = one from ofRat_one, one_mul]
      rfl
    · rw [loss.tangentReadout_scale dualInput Code.unitJetValue output,
        show Code.unitJetValue.1.val = one from ofRat_one,
        show Code.unitJetValue.2.val = zero from ofRat_zero, zero_mul, one_mul, zero_add]
      rfl

/-! ### Step 4: Normalization at the law -/

/-- Positive finite unnormalized mass of a law-level kernel. -/
@[trust_claim] structure UnnormalizedMassAt {context : Ctx} {ty : Ty}
    (kernel : Kernel (environment context).toMeasurable (space ty).toMeasurable) : Type where
  mass : (environment context).Carrier → NNReal
  total : ∀ input, kernel input Measure.Set.univ = ENNReal.finite (mass input)
  positive : ∀ input, mass input ≠ NNReal.zero

theorem UnnormalizedMassAt.normalizable {context : Ctx} {ty : Ty}
    {kernel : Kernel (environment context).toMeasurable (space ty).toMeasurable}
    (weights : UnnormalizedMassAt kernel) (input : (environment context).Carrier) :
    Measure.IsNormalizable (kernel input) :=
  Measure.IsNormalizable.of_finite_mass (weights.total input) (weights.positive input)

/-- Law-level normalize mass obligation, with no first-order premise on context
or result type. -/
@[obligation, trust_claim] structure NormalizeMassAt {context : Ctx} {ty : Ty}
    {code : Code context .sfin ty} (safe : Safe code Measure.Set.univ)
    (domain : (environment context).Carrier → Prop) (side : Side) : Type where
  weights : UnnormalizedMassAt (kernelAt code safe)
  mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet
  pure : Pure mass
  related : AlongRelatedAt (side := side) context domain fun curve dualInput =>
    OutcomeRelated side (ty% ℝ)
      (fun step => Carrier.Stock.Real.realLift (weights.mass (curve step)).toReal)
      (Safe.Meaning.meaning mass (Safe.of_pure pure Measure.Set.univ) dualInput)

request_facts {
  key := ``NormalizeMassAt
  category := some .obligation }

namespace SoundAt

variable {context : Ctx}

/-- Step 4: Promoted normalization at the law, for any QBS context and result
type. -/
@[trust_claim] theorem promoteNormalizeOk {ty : Ty} {code : Code context .sfin ty}
    {safe : Safe code Measure.Set.univ} {generated : GeneratedAt context ty}
    (loss : LossAt context ty side) (sound : SoundAt safe generated loss)
    (obligation : NormalizeMassAt safe loss.domain side) :
    SoundAt (Safe.promote_normalizeOk safe obligation.weights.normalizable)
      (generated.normalize obligation.mass obligation.pure) loss := by
  intro curve dualInput related inside
  obtain ⟨numerator, slope, near, derivative, estimates⟩ := sound curve dualInput related inside
  have massSafe := Safe.of_pure obligation.pure Measure.Set.univ
  have massOut := obligation.related curve dualInput related inside
  obtain ⟨mRaw, dmRaw, hM, hDM, hMRel⟩ := massOut
  have massBase : (obligation.weights.mass (curve zero)).toReal =
      (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val := by
    rw [show Safe.Meaning.meaning obligation.mass massSafe dualInput = dmRaw from
      Prod.ext hDM.1 hDM.2, ← hMRel.1]
    exact congrArg Subtype.val (hM zero)
  have massDeriv : HasDerivativeOn side
      (fun step => (obligation.weights.mass (curve step)).toReal) zero
      (Safe.Meaning.meaning obligation.mass massSafe dualInput).2.val := by
    have funEq : (fun step => (obligation.weights.mass (curve step)).toReal) =
        fun step => (mRaw step).val := funext fun step => congrArg Subtype.val (hM step)
    rw [funEq, show Safe.Meaning.meaning obligation.mass massSafe dualInput = dmRaw from
      Prod.ext hDM.1 hDM.2]
    exact hMRel.2
  have massJet : Probability.Inference.Derivative.Continuous.Jet
      (fun step => (obligation.weights.mass (curve step)).toReal)
      (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val
      (Safe.Meaning.meaning obligation.mass massSafe dualInput).2.val side :=
    ⟨massBase, massDeriv⟩
  have nonzero : (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val ≠ zero := by
    rw [← massJet.base]
    exact NNReal.toReal_ne_zero (obligation.weights.positive (curve zero))
  obtain ⟨quotientEstimates, quotientJet⟩ :=
    Estimates.quotient (numerator := numerator) estimates ⟨rfl, derivative⟩ massJet nonzero
  have quotientBase : div (numerator zero) (obligation.weights.mass (curve zero)).toReal =
      mul (inverse (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val) (numerator zero) :=
    quotientJet.base
  refine ⟨fun step => div (numerator step) (obligation.weights.mass (curve step)).toReal, _, ?_,
    quotientJet.derivative, ?_⟩
  · obtain ⟨radius, positive, holds⟩ := near
    refine ⟨radius, positive, fun step small => ?_⟩
    dsimp only
    rw [Code.kernelAt_promoteNormalizeOk code _ safe _ (obligation.weights.normalizable _)]
    exact Probability.Measure.normalize_hasRealIntegral _ _ _
      (obligation.weights.total (curve (side.along step))) (holds step small)
  · show Estimates _ _ _ (div (numerator zero) (obligation.weights.mass (curve zero)).toReal) _
    rw [quotientBase]
    let outVal : Val (Code.entryTy ty :: Dual.Core.dualCtx context) (Code.entryTy ty) :=
      .pair (.projectFirst (.var .head))
        (Dual.Core.binary Dual.Core.Body.divClassified (.projectSecond (.var .head))
          (obligation.mass.weaken (Code.entryTy ty)))
    have outSafe : Safe outVal Measure.Set.univ :=
      Safe.pair (Safe.projectFirst (Safe.var .head))
        (GeneratedAt.binary_safe (Safe.of_pure Code.Body.divClassified_pure Measure.Set.univ)
          (Safe.projectSecond (Safe.var .head))
          (Safe.rename obligation.mass (Renaming.weaken _) massSafe))
    have outEq : ∀ entry,
        Safe.Meaning.meaning outVal outSafe (entry, dualInput) =
          (entry.1,
            Dual.embedJet (div entry.2.1.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val,
              div
                (sub
                  (mul entry.2.2.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val)
                  (mul entry.2.1.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).2.val))
                (mul (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val
                  (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val))) := by
      intro entry
      refine (Safe.Rules.pair_apply (.projectFirst (.var .head))
          (Dual.Core.binary Dual.Core.Body.divClassified (.projectSecond (.var .head))
            (obligation.mass.weaken (Code.entryTy ty)))
          outSafe
          (Safe.projectFirst (Safe.var .head))
          (GeneratedAt.binary_safe (Safe.of_pure Code.Body.divClassified_pure Measure.Set.univ)
            (Safe.projectSecond (Safe.var .head))
            (Safe.rename obligation.mass (Renaming.weaken _) massSafe))
          (entry, dualInput)).trans ?_
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) _]
      erw [GeneratedAt.divClassifiedJet_meaning _ _ _ (Safe.projectSecond (Safe.var .head))
          (Safe.rename obligation.mass (Renaming.weaken _) massSafe) (entry, dualInput)]
      rw [Safe.Rules.projectSecond_apply _ _ (Safe.var .head) _]
      erw [Safe.Meaning.weaken obligation.mass massSafe _ entry dualInput]
      rw [Safe.Values.var_apply]
      rfl
    have normKernel : (generated.normalize obligation.mass obligation.pure).kernel dualInput =
        (generated.kernel dualInput).map
          (fun entry =>
            (entry.1,
              Dual.embedJet (div entry.2.1.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val,
                div
                  (sub
                    (mul entry.2.2.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val)
                    (mul entry.2.1.val (Safe.Meaning.meaning obligation.mass massSafe dualInput).2.val))
                  (mul (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val
                    (Safe.Meaning.meaning obligation.mass massSafe dualInput).1.val))))
          (measurableMap_congr
            (Hom.comp (Safe.Meaning.meaning outVal outSafe)
              (Space.pair (Hom.identity _) (Hom.constant _ _ dualInput))).toMeasurable
            outEq) :=
      Code.kernelAt_bind_ret generated.program outVal _ generated.safe outSafe dualInput _
        outEq _
    rw [normKernel]
    erw [Estimates.map_iff _ _ _ (loss.primalReadout_measurable dualInput)
        (loss.tangentReadout_measurable dualInput)]
    exact quotientEstimates.congr
      (fun point => quotient_primal _ _ _)
      (fun point => quotient_scale nonzero)

/-- Step 5: `force (thunk body)` shares `body`'s law kernel at any QBS context
and result type. -/
@[trust_claim] theorem forceThunk {grade : Grade} {ty : Ty} {body : Code context grade ty}
    {safe : Safe body Measure.Set.univ} {shape : Code.ReadoutShape}
    {generated : GeneratedAt context ty shape} {loss : LossAt context ty side}
    (sound : SoundAt safe generated loss) :
    SoundAt (Safe.force (Safe.thunk safe)) generated loss :=
  transport (fun input => by
    change (Laws.embed grade (space ty) (Safe.Meaning.meaning body safe input)).val =
      (Laws.embed grade (space ty)
        (Safe.Meaning.meaning (.force (.thunk body)) (Safe.force (Safe.thunk safe)) input)).val
    congr 2
    obtain ⟨_, eq⟩ := Safe.Substitution.force_thunk_safe body Measure.Set.univ
    have h := congrFun (congrArg Hom.toFun (eq safe)) ⟨input, trivial⟩
    exact ((Safe.Meaning.meaningOn_eq_meaning (.force (.thunk body))
        (Safe.force (Safe.thunk safe)) _ _).symm.trans
      (h.trans (Safe.Meaning.meaningOn_eq_meaning body safe _ _))).symm) sound

/-- Step 5: `foldM initial step .listNil` shares `initial`'s law kernel at any
QBS context and state type. -/
@[trust_claim] theorem foldMNil {grade : Grade} {row state : Ty}
    {initial : Code context grade state} {step : Code (row :: state :: context) grade state}
    {initialSafe : Safe initial Measure.Set.univ} (stepSafe : Safe step Measure.Set.univ)
    {shape : Code.ReadoutShape} {generated : GeneratedAt context state shape}
    {loss : LossAt context state side} (sound : SoundAt initialSafe generated loss) :
    SoundAt (Safe.foldM initialSafe stepSafe Safe.listNil) generated loss :=
  transport (fun input => by
    change (Laws.embed grade (space state) (Safe.Meaning.meaning initial initialSafe input)).val =
      (Laws.embed grade (space state)
        (Safe.Meaning.meaning (Code.foldM initial step .listNil)
          (Safe.foldM initialSafe stepSafe Safe.listNil) input)).val
    congr 2
    exact (Ch.Meaning.Fold.Laws.foldM_nil_apply initial step _ initialSafe stepSafe input).symm)
    sound

end SoundAt

end RePPL.Inference.ADEV.Rules
