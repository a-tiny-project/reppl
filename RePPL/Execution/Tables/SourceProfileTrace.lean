module

public import RePPL.Execution.TableStage
public import RePPL.Execution.Tables.SourcePlan
public import RePPL.Execution.DynamicUse

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.SourceProfileTrace

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Request
open RePPL.Inference.Exact.Enumerate.Discrete RePPL.Inference.Exact.Enumerate RePPL.Inference.Exact.Enumerate.Form RePPL.Choir.Dialect.Signature RePPL.Choir.Dialect RePPL.Choir.Lower.Fusion RePPL.Choir.Writer

inductive ProfileInputOf (profile : Identity.ProfileKey) {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner) :
    {context : Ctx} → ProfileSemantics.ProfileEnv profile context → Prop where
  | closed {input : ProfileSemantics.ProfileEnv profile []} (encoded : Identity.EncodedInput) :
      key.argument = some encoded → TableStage.WordBytes encoded.lanes [] → TableStage.WordBytes encoded.segment [0] →
      encoded.atoms = owner.key.atoms → key.capture = none → ProfileInputOf profile key input
  | unary {argument : Ty} {input : ProfileSemantics.ProfileEnv profile [argument]}
      (encoded : Identity.EncodedInput) (words : List UInt64) :
      key.argument = some encoded → TableStage.WordBytes encoded.lanes words → TableStage.WordBytes encoded.segment [0] →
      encoded.atoms = owner.key.atoms → ProfileSemantics.BoundaryRep profile argument words (input .head) →
      key.capture = none → ProfileInputOf profile key input

structure SourceArtifactOf [Fusions] {context : Ctx} {ty : Ty} (plan : SourcePlan.SourceTablePlan context ty)
    (request : SourcePlan.SourceTableRequest context ty) (owner : Identity.ArtifactInstance) where
  signature : Signature
  written : Written signature
  limits : Limits
  admitted : Written.admit limits signature written.module written.data = .ok written
  sourceModule : SourcePlan.SourceModuleOf plan request written.module
  argument : SourcePlan.SourceArgument context signature.argument
  moduleSignature : written.module.signature = signature
  bytes : owner.key.bytes = written.bytes
  argumentKey : owner.key.argumentKey = typeKey signature.argument
  answerKey : owner.key.answerKey = typeKey signature.answer
  atoms : owner.key.atoms = written.atoms
  dataPolicy : owner.key.dataPolicy = written.data.map (fun data => ⟨data.words, data.inputWords⟩)
  answer : signature.answer =
    if regionLoops written.module.entry then .sum .unit request.resultTy else request.resultTy

structure SourceStageOf [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty} {request : SourcePlan.SourceTableRequest context ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (artifact : SourceArtifactOf plan request owner) (capability : TableStage.WideTableCapability profile ty key trace) where
  sourceSite : SourcePlan.ModuleTableSite
  lowered : SourcePlan.LoweringSiteOf plan request artifact.written.module sourceSite
  targetSite : SourcePlan.TargetStageBinding sourceSite trace.target
  enter : Fin trace.events.size
  enterKind : trace.events[enter].kind = .callEnter
  enterOrigin : trace.events[enter].origin = .runtime .invocation
  enterParent : trace.events[enter].fields.parent = none
  enterActivation : trace.events[enter].fields.activation = some capability.snapshot.activation.toNat
  beforeTable : enter.val < capability.event.val
  stageOrigin : trace.events[capability.event].origin = .target targetSite.marker
  stageSite : capability.snapshot.stageSite.toNat = targetSite.stageSite
  tableValue : trace.events[capability.event].fields.argument = some targetSite.rootValue
  activeEnvironment : Nat
  active : DynamicUse.ActivationPrefix trace capability.event.val
    [⟨enter.val, .callEnter, capability.snapshot.activation.toNat, activeEnvironment, none⟩]

def SourceStageOf.rootFrame [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner}
    {capability : TableStage.WideTableCapability profile ty key trace}
    (stage : SourceStageOf artifact capability) (environment : Nat) : DynamicUse.ActivationFrame :=
  ⟨stage.enter.val, .callEnter, capability.snapshot.activation.toNat, environment, none⟩

structure ConsumerInvocationOf [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty} {request : SourcePlan.SourceTableRequest context ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner} {capability : TableStage.WideTableCapability profile ty key trace}
    (stage : SourceStageOf artifact capability) where
  mapping : SourcePlan.TargetConsumerBinding stage.sourceSite trace.target
  outerEnvironment : Nat
  outerHistory : DynamicUse.ActivationPrefix trace stage.enter.val []
  outerEntered : DynamicUse.ActivationStep trace stage.enter.val [] [stage.rootFrame outerEnvironment]
  capture : DynamicUse.ClosureCaptureOf trace (stage.rootFrame outerEnvironment) []
    mapping.creation mapping.functionValue mapping.captureType
  enter : Fin trace.events.size
  activation : Nat
  captureBefore : capture.event.val < enter.val
  tableBefore : capability.event.val < enter.val
  enteredKind : trace.events[enter].kind = .callEnter
  enteredOrigin : trace.events[enter].origin = .target mapping.application
  enteredArgument : trace.events[enter].fields.argument = some capability.root
  enteredFunction : trace.events[enter].fields.continuation = some mapping.functionValue
  history : DynamicUse.ActivationPrefix trace enter.val [stage.rootFrame outerEnvironment]
  entered : DynamicUse.ActivationStep trace enter.val [stage.rootFrame outerEnvironment]
    [⟨enter.val, .callEnter, activation, capture.environment,
      some capability.snapshot.activation.toNat⟩, stage.rootFrame outerEnvironment]

def ConsumerInvocationOf.frame [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner}
    {capability : TableStage.WideTableCapability profile ty key trace}
    {stage : SourceStageOf artifact capability} (consumer : ConsumerInvocationOf stage) :
    DynamicUse.ActivationFrame :=
  ⟨consumer.enter.val, .callEnter, consumer.activation, consumer.capture.environment,
    some capability.snapshot.activation.toNat⟩

set_option maxHeartbeats 400000 in
structure QueryUse [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty} {request : SourcePlan.SourceTableRequest context ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner} {capability : TableStage.WideTableCapability profile ty key trace}
    (stage : SourceStageOf artifact capability) (role : SourcePlan.QueryRole) where
  emitted : SourcePlan.QueryEmissionAt artifact.written.module (SourcePlan.sourceQuerySite request stage.sourceSite role)
  mapping : SourcePlan.TargetQueryBinding (SourcePlan.sourceQuerySite request stage.sourceSite role) trace.target
  consumer : ConsumerInvocationOf stage
  capture : DynamicUse.ClosureCaptureOf trace consumer.frame [stage.rootFrame consumer.outerEnvironment]
    mapping.capture mapping.callbackValue mapping.captureType
  begin : Fin trace.events.size
  completed : Fin trace.events.size
  materialized : Fin trace.events.size
  activation : Nat
  result : Nat
  output : Nat
  captureBefore : capture.event.val < begin.val
  afterTable : capability.event.val < begin.val
  use : DynamicUse.DynamicUseOf trace begin completed
  foldFrame : use.frame = ⟨begin.val, .foldBegin, activation, consumer.capture.environment,
    some consumer.activation⟩
  callers : use.callers = [consumer.frame, stage.rootFrame consumer.outerEnvironment]
  materializedAfter : completed.val < materialized.val
  restored : DynamicUse.ActivationSegment trace (completed.val + 1) materialized.val use.callers use.callers
  beginKind : trace.events[begin].kind = .foldBegin
  completionKind : trace.events[completed].kind = .foldEnd
  materializationKind : trace.events[materialized].kind = .operation
  beginOrigin : trace.events[begin].origin = .target mapping.begin
  completionOrigin : trace.events[completed].origin = .target mapping.completed
  materializationOrigin : trace.events[materialized].origin = .target mapping.materialize
  inputRoot : trace.events[begin].fields.argument = some capability.root
  sourceStage : trace.events[begin].fields.stage = some capability.snapshot.stageSite.toNat
  callbackValue : trace.events[begin].fields.continuation = some mapping.callbackValue
  callbacks : ∀ index : Fin trace.events.size,
    begin.val < index.val → index.val < completed.val →
    trace.events[index].kind = .callbackEnter →
    DynamicUse.ActivationPrefix trace index.val (use.frame :: use.callers) →
    trace.events[index].origin = .target mapping.callback ∧
      trace.events[index].fields.environment = some capture.environment ∧
      trace.events[index].fields.continuation = some mapping.callbackValue
  resultObserved : trace.events[completed].fields.result = some result
  materializationInput : trace.events[materialized].fields.argument = some result
  materializationActivation : trace.events[materialized].fields.activation = some consumer.activation
  materializationEnvironment : trace.events[materialized].fields.environment = some consumer.capture.environment
  materializationParent : trace.events[materialized].fields.parent = some capability.snapshot.activation.toNat
  nearestCompletion : ∀ index : Fin trace.events.size,
    completed.val < index.val → index.val < materialized.val →
    trace.events[index].kind = .foldEnd →
    trace.events[index].fields.parent ≠ some consumer.activation
  firstMaterialization : ∀ index : Fin trace.events.size,
    completed.val < index.val → index.val < materialized.val →
    trace.events[index].origin = .target mapping.materialize →
    trace.events[index].fields.activation ≠ some consumer.activation
  outputObserved : trace.events[materialized].fields.result = some output

def QueryUse.CallbackAt [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner}
    {capability : TableStage.WideTableCapability profile ty key trace}
    {stage : SourceStageOf artifact capability} {role : SourcePlan.QueryRole}
    (query : QueryUse stage role) (index : Fin trace.events.size) : Prop :=
  query.begin.val < index.val ∧
    index.val < query.completed.val ∧
    trace.events[index].kind = .callbackEnter ∧
    DynamicUse.ActivationPrefix trace index.val (query.use.frame :: query.use.callers)

def QueryUsesOverlap [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner}
    {capability : TableStage.WideTableCapability profile ty key trace}
    {stage : SourceStageOf artifact capability} (mass : QueryUse stage .mass)
    (integral : QueryUse stage .integral) : Prop :=
  mass.begin = integral.begin ∨
    mass.completed = integral.completed ∨
    mass.materialized = integral.materialized ∨
    ∃ index, mass.CallbackAt index ∧ integral.CallbackAt index

structure CheckedQuerySharing [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty} {request : SourcePlan.SourceTableRequest context ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner} {capability : TableStage.WideTableCapability profile ty key trace}
    {stage : SourceStageOf artifact capability} (mass : QueryUse stage .mass) (integral : QueryUse stage .integral) : Prop where
  testOne : request.test = Inference.Exact.Blocks.TableBlock.TableCertificate.one
  begin : mass.begin = integral.begin
  completed : mass.completed = integral.completed
  materialized : mass.materialized = integral.materialized
  consumer : mass.consumer.enter = integral.consumer.enter
  activation : mass.activation = integral.activation
  capture : mass.capture.event = integral.capture.event
  result : mass.result = integral.result
  output : mass.output = integral.output

structure ExportUse {profile : Identity.ProfileKey} {ty : Ty} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key} (capability : TableStage.WideTableCapability profile ty key trace) where
  event : Fin trace.events.size
  afterTable : capability.event.val < event.val
  eventKind : trace.events[event].kind = .operation
  origin : trace.events[event].origin = .runtime .capture
  root : trace.events[event].fields.argument = some capability.root
  stage : trace.events[event].fields.stage = some capability.snapshot.stageSite.toNat
  activation : trace.events[event].fields.activation = some capability.snapshot.activation.toNat

inductive SourceConsumerOf [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty} (request : SourcePlan.SourceTableRequest context ty)
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {artifact : SourceArtifactOf plan request owner} {capability : TableStage.WideTableCapability profile ty key trace}
    (stage : SourceStageOf artifact capability) : Type where
  | rows : request.kind = .rows → ExportUse capability → SourceConsumerOf request stage
  | mass : request.kind = .mass → QueryUse stage .mass → SourceConsumerOf request stage
  | integral : request.kind = .integral → QueryUse stage .integral → SourceConsumerOf request stage
  | summary (mass : QueryUse stage .mass) (integral : QueryUse stage .integral)
      (exported : ExportUse capability) :
      request.kind = .summary → mass.materialized.val < exported.event.val →
      integral.materialized.val < exported.event.val →
      mass.consumer.enter = integral.consumer.enter →
      (QueryUsesOverlap mass integral → CheckedQuerySharing mass integral) →
      SourceConsumerOf request stage

structure SourceProfileTraceOf [Fusions] (profile : Identity.ProfileKey) {context : Ctx} {ty : Ty}
    (plan : SourcePlan.SourceTablePlan context ty) (request : SourcePlan.SourceTableRequest context ty)
    (input : ProfileSemantics.ProfileEnv profile context) {owner : Identity.ArtifactInstance}
    (key : Identity.RunKey owner) (trace : RawTrace.Trace key) where
  artifact : SourceArtifactOf plan request owner
  narrowingObserved : key.narrowing = profile.narrowing
  cleaningObserved : key.observedCleaning = some trace.target.cleaning
  inputs : ProfileInputOf profile key input
  capability : TableStage.WideTableCapability profile ty key trace
  sourceStage : SourceStageOf artifact capability
  consumer : SourceConsumerOf request sourceStage

def SourceProfileTraceOf.table [Fusions] {profile : Identity.ProfileKey} {context : Ctx} {ty : Ty}
    {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty}
    {input : ProfileSemantics.ProfileEnv profile context} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (bound : SourceProfileTraceOf profile plan request input key trace) : Storage.StoredTable ty :=
  bound.capability.table

theorem SourceProfileTraceOf.profileObserved [Fusions] {profile : Identity.ProfileKey}
    {context : Ctx} {ty : Ty} {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty}
    {input : ProfileSemantics.ProfileEnv profile context} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (bound : SourceProfileTraceOf profile plan request input key trace) :
    key.observedProfile = some profile :=
  bound.capability.observedProfile

def SourceProfileTraceOf.operations [Fusions] {profile : Identity.ProfileKey} {context : Ctx}
    {ty : Ty} {plan : SourcePlan.SourceTablePlan context ty}
    {request : SourcePlan.SourceTableRequest context ty}
    {input : ProfileSemantics.ProfileEnv profile context} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (_bound : SourceProfileTraceOf profile plan request input key trace) :
    Array (RawTrace.Event key) :=
  trace.events

end RePPL.Execution.Tables.SourceProfileTrace
