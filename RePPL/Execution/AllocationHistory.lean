module

public import RePPL.Execution.Ownership
public import RePPL.Execution.RawTrace
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.AllocationHistory

inductive AllocationPhase where
  | idle
  | importing
  | ready
  deriving DecidableEq, Repr

structure AllocationState where
  phase : AllocationPhase
  published : Nat
  temporary : Nat
  records : List Storage.OwnedRecord
  pending : List Storage.OwnedRecord
  deriving DecidableEq, Repr

def AllocationState.initial : AllocationState := ⟨.idle, 0, 0, [], []⟩

def ImportCommit {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (event : RawTrace.Event key) : Prop :=
  event.kind = .operation ∧
    event.origin = .runtime .importData ∧
    event.fields.secondaryBool = some true

def PublishedTopOf {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (event : RawTrace.Event key) (top : Nat) : Prop :=
  match event.fields.topAfter with
  | none => True
  | some value => value.toNat = top

def TopChangeOf {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (event : RawTrace.Event key) (before after : Nat) : Prop :=
  (event.fields.topBefore = none ∨ event.fields.topBefore = some before.toUInt64) ∧
    PublishedTopOf event after

def AllocationRecordOf {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (snapshot : Storage.StageSnapshot owner)
    (record : Storage.OwnedRecord) : Prop :=
  ∃ event allocation entry,
    trace.events[record.allocationEvent]? = some event ∧
      event.kind = .allocation ∧
      event.allocation = some allocation ∧
      snapshot.target.layouts[record.layoutCode - 1]? = some entry ∧
      allocation.start = record.start ∧
      allocation.layoutCode = record.layoutCode ∧
      allocation.width = entry.width ∧
      record.start + entry.width ≤ snapshot.usedTop.toNat

inductive AllocationTransition {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (snapshot : Storage.StageSnapshot owner) (index : Nat) :
    AllocationState → AllocationState → Prop where
  | unchanged {state : AllocationState} {event : RawTrace.Event key} :
      trace.events[index]? = some event → event.allocation = none →
      event.kind ≠ .allocation → event.kind ≠ .allocationRefused → ¬ ImportCommit event →
      TopChangeOf event state.published state.published →
      AllocationTransition trace snapshot index state state
  | roll {state : AllocationState} {event : RawTrace.Event key} {allocation : Storage.AllocationEvent}
      {entry : Storage.LayoutEntry} {operation : RawTrace.OperationRef} :
      trace.events[index]? = some event → event.kind = .allocation →
      event.origin = .target operation → event.fields.secondaryBool = some true →
      event.allocation = some allocation → allocation.kind = .rolled →
      allocation.publication = .published →
      (state.phase = .idle ∨ state.phase = .ready) → state.pending = [] →
      allocation.start = state.published → allocation.publishedTopBefore = state.published →
      allocation.publishedTopAfter = some (state.published + allocation.width) →
      allocation.temporaryTopBefore = none → allocation.temporaryTopAfter = none →
      snapshot.target.layouts[allocation.layoutCode - 1]? = some entry →
      allocation.width = entry.width → state.published + allocation.width ≤ snapshot.usedTop.toNat →
      TopChangeOf event state.published (state.published + allocation.width) →
      AllocationTransition trace snapshot index state
        ⟨.ready, state.published + allocation.width, state.published + allocation.width,
          state.records ++ [⟨allocation.start, allocation.layoutCode, index⟩], []⟩
  | importRecord {state : AllocationState} {event : RawTrace.Event key} {allocation : Storage.AllocationEvent}
      {entry : Storage.LayoutEntry} :
      trace.events[index]? = some event → event.kind = .allocation →
      event.origin = .runtime .importData → event.allocation = some allocation →
      allocation.kind = .imported → allocation.publication = .unpublished →
      (state.phase = .idle ∨ state.phase = .importing) → state.published = 0 → state.records = [] →
      allocation.start = state.temporary → allocation.publishedTopBefore = state.published →
      allocation.publishedTopAfter = none →
      allocation.temporaryTopBefore = some state.temporary →
      allocation.temporaryTopAfter = some (state.temporary + allocation.width) →
      snapshot.target.layouts[allocation.layoutCode - 1]? = some entry →
      allocation.width = entry.width → state.temporary + allocation.width ≤ snapshot.usedTop.toNat →
      TopChangeOf event state.published state.published →
      AllocationTransition trace snapshot index state
        ⟨.importing, state.published, state.temporary + allocation.width, state.records,
          state.pending ++ [⟨allocation.start, allocation.layoutCode, index⟩]⟩
  | publishImport {state : AllocationState} {event : RawTrace.Event key} :
      trace.events[index]? = some event → ImportCommit event → event.allocation = none →
      (state.phase = .idle ∨ state.phase = .importing) →
      state.published = 0 → state.records = [] →
      event.fields.topBefore = some state.published.toUInt64 →
      event.fields.topAfter = some state.temporary.toUInt64 →
      state.temporary ≤ snapshot.usedTop.toNat →
      AllocationTransition trace snapshot index state
        ⟨.ready, state.temporary, state.temporary, state.records ++ state.pending, []⟩

inductive AllocationPrefix {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (snapshot : Storage.StageSnapshot owner) : Nat → AllocationState → Prop where
  | reset : AllocationPrefix trace snapshot 0 .initial
  | next {index : Nat} {before after : AllocationState} :
      AllocationPrefix trace snapshot index before →
      AllocationTransition trace snapshot index before after →
      AllocationPrefix trace snapshot (index + 1) after

private theorem AllocationTransition.known {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {snapshot : Storage.StageSnapshot owner} {index : Nat} {before after : AllocationState}
    (transition : AllocationTransition trace snapshot index before after)
    (known : ∀ record ∈ before.records ++ before.pending,
      record.allocationEvent < index ∧ AllocationRecordOf trace snapshot record) :
    ∀ record ∈ after.records ++ after.pending,
      record.allocationEvent < index + 1 ∧ AllocationRecordOf trace snapshot record := by
  cases transition with
  | unchanged =>
      intro record member
      obtain ⟨earlier, represented⟩ := known record member
      exact ⟨by omega, represented⟩
  | roll observed kind origin go payload rolled published phase pending start beforeTop afterTop beforeTemp afterTemp layout width bounded =>
      intro record member
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at member
      rcases member with previous | equal
      · obtain ⟨earlier, represented⟩ := known record (List.mem_append_left _ previous)
        exact ⟨by omega, represented⟩
      · subst record
        refine ⟨Nat.lt_succ_self index, ?_⟩
        exact ⟨_, _, _, observed, kind, payload, layout, rfl, rfl, width,
          by simpa [start, width] using bounded⟩
  | importRecord observed kind origin payload imported unpublished phase published records start beforeTop afterTop beforeTemp afterTemp layout width bounded =>
      intro record member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with previous | previous | equal
      · obtain ⟨earlier, represented⟩ := known record (List.mem_append_left _ previous)
        exact ⟨by omega, represented⟩
      · obtain ⟨earlier, represented⟩ := known record (List.mem_append_right _ previous)
        exact ⟨by omega, represented⟩
      · subst record
        refine ⟨Nat.lt_succ_self index, ?_⟩
        exact ⟨_, _, _, observed, kind, payload, layout, rfl, rfl, width,
          by simpa [start, width] using bounded⟩
  | publishImport =>
      intro record member
      simp only [List.append_nil] at member
      obtain ⟨earlier, represented⟩ := known record member
      exact ⟨by omega, represented⟩

theorem AllocationPrefix.allocated {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {snapshot : Storage.StageSnapshot owner} {index : Nat}
    {state : AllocationState} (history : AllocationPrefix trace snapshot index state) :
    ∀ record ∈ state.records ++ state.pending,
      record.allocationEvent < index ∧ AllocationRecordOf trace snapshot record := by
  induction history with
  | reset => intro record member; cases member
  | next _ transition induction => exact transition.known induction

private theorem AllocationTransition.includes {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {snapshot : Storage.StageSnapshot owner} {index : Nat} {before after : AllocationState}
    (transition : AllocationTransition trace snapshot index before after)
    {record : Storage.OwnedRecord} (member : record ∈ before.records ++ before.pending) :
    record ∈ after.records ++ after.pending := by
  cases transition with
  | unchanged => exact member
  | roll _ _ _ _ _ _ _ _ pending =>
      simp only [pending, List.append_nil] at member
      simp only [List.append_nil, List.mem_append, List.mem_singleton]
      exact Or.inl member
  | importRecord =>
      rcases List.mem_append.mp member with first | second
      · exact List.mem_append_left _ first
      · exact List.mem_append_right _ (List.mem_append_left _ second)
  | publishImport => simpa using member

theorem AllocationPrefix.complete {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {snapshot : Storage.StageSnapshot owner} {index : Nat}
    {state : AllocationState} (history : AllocationPrefix trace snapshot index state) :
    ∀ eventIndex,
      eventIndex < index →
        ∀ event allocation,
          trace.events[eventIndex]? = some event →
            event.kind = .allocation →
            event.allocation = some allocation →
            ∃ record ∈ state.records ++ state.pending, record.allocationEvent = eventIndex ∧
              record.start = allocation.start ∧ record.layoutCode = allocation.layoutCode := by
  induction history with
  | reset => intro eventIndex before; omega
  | @next index before after history transition induction =>
      intro eventIndex earlier event allocation observed kind payload
      by_cases previous : eventIndex < index
      · obtain ⟨record, member, same, start, layout⟩ :=
          induction eventIndex previous event allocation observed kind payload
        exact ⟨record, transition.includes member, same, start, layout⟩
      · have same : eventIndex = index := by omega
        subst eventIndex
        cases transition with
        | unchanged observedHere noAllocation noKind =>
            have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
            subst event
            exact False.elim (noKind kind)
        | roll observedHere _ _ _ actual =>
            have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
            subst event
            have equalAllocation : allocation = _ := Option.some.inj (payload.symm.trans actual)
            refine ⟨⟨allocation.start, allocation.layoutCode, index⟩, ?_, rfl, rfl, rfl⟩
            rw [equalAllocation]
            simp only [List.append_nil, List.mem_append, List.mem_singleton]
            exact Or.inr True.intro
        | importRecord observedHere _ _ actual =>
            have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
            subst event
            have equalAllocation : allocation = _ := Option.some.inj (payload.symm.trans actual)
            refine ⟨⟨allocation.start, allocation.layoutCode, index⟩, ?_, rfl, rfl, rfl⟩
            rw [equalAllocation]
            simp only [List.mem_append, List.mem_singleton]
            exact Or.inr (Or.inr True.intro)
        | publishImport observedHere commit =>
            have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
            subst event
            have inconsistent := commit.1.symm.trans kind
            cases inconsistent

theorem AllocationPrefix.firstStep {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {snapshot : Storage.StageSnapshot owner} {index : Nat}
    {state : AllocationState} (history : AllocationPrefix trace snapshot index state)
    (positive : 0 < index) : ∃ after, AllocationTransition trace snapshot 0 .initial after := by
  induction history with
  | reset => omega
  | @next index before after prior transition induction =>
      by_cases zero : index = 0
      · subst index
        cases prior
        exact ⟨after, transition⟩
      · exact induction (by omega)

theorem AllocationTransition.initial_roll_start {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {snapshot : Storage.StageSnapshot owner} {after : AllocationState}
    (transition : AllocationTransition trace snapshot 0 .initial after) {event : RawTrace.Event key}
    {allocation : Storage.AllocationEvent} (observed : trace.events[0]? = some event)
    (kind : event.kind = .allocation) (payload : event.allocation = some allocation)
    (rolled : allocation.kind = .rolled) : allocation.start = 0 := by
  cases transition with
  | unchanged observedHere _ noKind =>
      have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
      subst event
      exact False.elim (noKind kind)
  | roll observedHere _ _ _ payloadHere _ _ _ _ start =>
      have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
      subst event
      have sameAllocation : allocation = _ := Option.some.inj (payload.symm.trans payloadHere)
      exact (congrArg Storage.AllocationEvent.start sameAllocation).trans start
  | importRecord observedHere _ _ payloadHere imported =>
      have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
      subst event
      have sameAllocation : allocation = _ := Option.some.inj (payload.symm.trans payloadHere)
      rw [sameAllocation] at rolled
      have impossible := rolled.symm.trans imported
      cases impossible
  | publishImport observedHere commit =>
      have equal : event = _ := Option.some.inj (observed.symm.trans observedHere)
      subst event
      have impossible := commit.1.symm.trans kind
      cases impossible

end RePPL.Execution.AllocationHistory

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
