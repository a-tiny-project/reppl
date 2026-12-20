module

public import RePPL.Execution.AllocationHistory
public import RePPL.Execution.RawTrace
public import RePPL.Execution.ProfileSemantics

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.TableStage

open RePPL.Ch RePPL.Ch.Syntax.Type

def WordBytes (bytes : ByteArray) (words : List UInt64) : Prop :=
  bytes.size = 8 * words.length ∧
    ∀ index : Fin words.length,
      ∀ octet : Fin 8,
        bytes[8 * index.val + octet.val]? =
          some ((words[index] >>> (8 * octet.val).toUInt64).toUInt8)

def At {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner)
    (trace : RawTrace.Trace key) (index : Nat) (snapshot : Storage.StageSnapshot owner) : Prop :=
  ∃ slot event,
    trace.stages[slot]? = some snapshot ∧
      trace.events[index]? = some event ∧
      event.kind = .stageExit ∧
      event.stageSnapshot = some slot ∧
      event.fields.stage = some snapshot.stageSite.toNat ∧
      event.fields.activation = some snapshot.activation.toNat ∧
      event.fields.result = some snapshot.root.toNat ∧
      event.fields.topAfter = some snapshot.usedTop ∧
      event.fields.ceiling = some snapshot.ceiling ∧
      snapshot.commit = 1 ∧
      snapshot.runOrdinal = key.ordinal ∧
      snapshot.target = trace.target

structure OwnerMapOf {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner) (trace : RawTrace.Trace key)
    (index : Nat) (snapshot : Storage.StageSnapshot owner) (records : Storage.OwnershipMap) : Prop where
  stage : At key trace index snapshot
  shape : Ownership.OwnershipShape snapshot records
  history : AllocationHistory.AllocationPrefix trace snapshot index
    ⟨.ready, snapshot.usedTop.toNat, snapshot.usedTop.toNat, records.toList, []⟩
  preserved : AllocationHistory.AllocationTransition trace snapshot index
    ⟨.ready, snapshot.usedTop.toNat, snapshot.usedTop.toNat, records.toList, []⟩
    ⟨.ready, snapshot.usedTop.toNat, snapshot.usedTop.toNat, records.toList, []⟩

theorem OwnerMapOf.allocated {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {index : Nat} {snapshot : Storage.StageSnapshot owner}
    {records : Storage.OwnershipMap} (owned : OwnerMapOf key trace index snapshot records) :
    ∀ record ∈ records.toList,
      record.allocationEvent < index ∧ AllocationHistory.AllocationRecordOf trace snapshot record := by
  simpa only [List.append_nil] using owned.history.allocated

theorem OwnerMapOf.complete {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {index : Nat} {snapshot : Storage.StageSnapshot owner}
    {records : Storage.OwnershipMap} (owned : OwnerMapOf key trace index snapshot records) :
    ∀ eventIndex,
      eventIndex < index →
        ∀ event allocation,
          trace.events[eventIndex]? = some event →
            event.kind = .allocation →
            event.allocation = some allocation →
            ∃ record ∈ records.toList, record.allocationEvent = eventIndex ∧
              record.start = allocation.start ∧ record.layoutCode = allocation.layoutCode := by
  simpa only [List.append_nil] using owned.history.complete

inductive TableOutcome : Ty → Prop where
  | unit : TableOutcome .unit
  | bool : TableOutcome .bool
  | nat : TableOutcome .nat
  | real (domain : Domain) : TableOutcome (.real domain)
  | index (shape : Shape) : TableOutcome (.index shape)
  | product {left right : Ty} : TableOutcome left → TableOutcome right → TableOutcome (.product left right)
  | sum {left right : Ty} : TableOutcome left → TableOutcome right → TableOutcome (.sum left right)
  | tensor {shape : Shape} {element : Ty} : TableOutcome element → TableOutcome (.tensor shape element)

structure TableRep (profile : Identity.ProfileKey) (ty : Ty) {owner : Identity.ArtifactInstance}
    (key : Identity.RunKey owner) (trace : RawTrace.Trace key) (index : Nat) (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) (root : Nat) (table : Storage.StoredTable ty) : Prop where
  wide : profile.weightMode = .wide
  supported : TableOutcome ty
  owners : OwnerMapOf key trace index snapshot records
  rootObserved : snapshot.root.toNat = root
  read : Ownership.readWideRows ty (ProfileSemantics.fieldWidth profile .stored ty) snapshot
    ⟨records, owners.shape⟩ root 0 = .ok table
  fields : ∀ row ∈ table, ∃ outcome : ProfileSemantics.ProfileValue profile ty,
    ProfileSemantics.NativeFieldRep profile .stored ty row.outcomeWords.toList outcome

structure WideTableCapability (profile : Identity.ProfileKey) (ty : Ty) {owner : Identity.ArtifactInstance}
    (key : Identity.RunKey owner) (trace : RawTrace.Trace key) where
  event : Fin trace.events.size
  snapshot : Storage.StageSnapshot owner
  owners : Storage.OwnershipMap
  root : Nat
  table : Storage.StoredTable ty
  represented : TableRep profile ty key trace event.val snapshot owners root table
  observedProfile : key.observedProfile = some profile

theorem WideTableCapability.wide {profile : Identity.ProfileKey} {ty : Ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (capability : WideTableCapability profile ty key trace) : profile.weightMode = .wide :=
  capability.represented.wide

theorem WideTableCapability.committed {profile : Identity.ProfileKey} {ty : Ty}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (capability : WideTableCapability profile ty key trace) : capability.snapshot.commit = 1 :=
  capability.represented.owners.shape.1

end RePPL.Execution.TableStage
