module

public import RePPL.Ch.Defun.Frame
public import RePPL.Execution.UniformUse
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.EngineTrace

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Defun

inductive EngineSubject where
  | entry
  | site (id : Frame.SourceSite)
  | application (id : Frame.ApplicationSite)
  | wrapper
  | unresolved
  deriving DecidableEq, Repr

def EngineSubject.Valid {outer : Ctx} {judgment : Judgment} (plan : Frame.CodePlan outer judgment) :
    EngineSubject → Prop
  | .entry | .wrapper | .unresolved => True
  | .site id => ∃ site ∈ plan.sites.toList, site.sourceSite = id
  | .application id => ∃ cut ∈ plan.cuts.toList, cut.applicationSite = id

instance subjectValidDecidable {outer : Ctx} {judgment : Judgment}
    (plan : Frame.CodePlan outer judgment) :
    (subject : EngineSubject) → Decidable (subject.Valid plan)
  | .entry | .wrapper | .unresolved => isTrue trivial
  | .site id => inferInstanceAs (Decidable (∃ site ∈ plan.sites.toList, site.sourceSite = id))
  | .application id =>
      inferInstanceAs
          (Decidable (∃ cut ∈ plan.cuts.toList, cut.applicationSite = id))

def EngineSubject.observed : EngineSubject → RawTrace.EventOrigin → Option Nat → Option Nat → Bool
  | .entry, .target _, some _, _ => true
  | .site _, .target _, some _, some _ => true
  | .application _, .target _, some _, some _ => true
  | .wrapper, .target _, _, _ => true
  | .wrapper, .runtime _, _, _ => true
  | .unresolved, _, _, _ => true
  | _, _, _, _ => false

structure EngineBinding where
  eventIndex : Nat
  subject : EngineSubject
  origin : RawTrace.EventOrigin
  occurrence : Nat
  kind : RawTrace.EventKind
  stage : Option Nat
  activation : Option Nat
  parent : Option Nat
  deriving DecidableEq, Repr

def EngineBinding.Matches {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (binding : EngineBinding) (event : RawTrace.Event key) : Prop :=
  binding.origin = event.origin ∧
    binding.occurrence = event.occurrence ∧
    binding.kind = event.kind ∧
    binding.stage = event.fields.stage ∧
    binding.activation = event.fields.activation ∧
    binding.parent = event.fields.parent

instance bindingMatchesDecidable {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (binding : EngineBinding) (event : RawTrace.Event key) : Decidable (binding.Matches event) :=
  inferInstanceAs (Decidable
    (binding.origin = event.origin ∧ binding.occurrence = event.occurrence ∧
      binding.kind = event.kind ∧ binding.stage = event.fields.stage ∧
      binding.activation = event.fields.activation ∧ binding.parent = event.fields.parent))

def EngineBinding.ValidAt {outer : Ctx} {judgment : Judgment} {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (plan : Frame.CodePlan outer judgment) (binding : EngineBinding) :
    Option (RawTrace.Event key) → Prop
  | none => False
  | some event =>
      binding.subject.Valid plan ∧
        binding.subject.observed binding.origin binding.stage binding.activation = true ∧
        binding.Matches event

instance bindingValidAtDecidable {outer : Ctx} {judgment : Judgment}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (plan : Frame.CodePlan outer judgment) (binding : EngineBinding) :
    (event : Option (RawTrace.Event key)) → Decidable (binding.ValidAt plan event)
  | none => isFalse id
  | some event =>
      inferInstanceAs (Decidable
          (binding.subject.Valid plan ∧
            binding.subject.observed binding.origin binding.stage binding.activation = true ∧
            binding.Matches event))

def EngineTargetMatches (left right : Storage.TargetKey) : Prop :=
  left.coreBytes.data.toList = right.coreBytes.data.toList ∧
    left.cleaning = right.cleaning ∧
    left.options.data.toList = right.options.data.toList ∧
    left.layouts.toList = right.layouts.toList

instance sameTargetDecidable (left right : Storage.TargetKey) :
    Decidable (EngineTargetMatches left right) :=
  inferInstanceAs (Decidable
    (left.coreBytes.data.toList = right.coreBytes.data.toList ∧
      left.cleaning = right.cleaning ∧
      left.options.data.toList = right.options.data.toList ∧
      left.layouts.toList = right.layouts.toList))

def EngineSnapshotBound {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (snapshot : Storage.StageSnapshot owner) : Prop :=
  snapshot.runOrdinal = key.ordinal ∧
    EngineTargetMatches snapshot.target trace.target ∧
    snapshot.commit = 1

instance snapshotBoundDecidable {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (snapshot : Storage.StageSnapshot owner) :
    Decidable (EngineSnapshotBound trace snapshot) :=
  inferInstanceAs (Decidable
    (snapshot.runOrdinal = key.ordinal ∧ EngineTargetMatches snapshot.target trace.target ∧
      snapshot.commit = 1))

def EngineSnapshotIndexValid {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) : Option Nat → Prop
  | none => True
  | some index => index < trace.stages.size

instance snapshotIndexDecidable {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) :
    (index : Option Nat) → Decidable (EngineSnapshotIndexValid trace index)
  | none => isTrue trivial
  | some index => inferInstanceAs (Decidable (index < trace.stages.size))

def EngineEventSnapshotMatchesAt {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (event : RawTrace.Event key) : Option (Storage.StageSnapshot owner) → Prop
  | none => False
  | some snapshot =>
      event.fields.stage = some snapshot.stageSite.toNat ∧
        event.fields.activation = some snapshot.activation.toNat

instance eventSnapshotMatchesAtDecidable {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (event : RawTrace.Event key) :
    (snapshot : Option (Storage.StageSnapshot owner)) →
      Decidable (EngineEventSnapshotMatchesAt event snapshot)
  | none => isFalse id
  | some snapshot =>
      inferInstanceAs (Decidable
          (event.fields.stage = some snapshot.stageSite.toNat ∧
            event.fields.activation = some snapshot.activation.toNat))

def EngineEventSnapshotMatchesIndex {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (trace : RawTrace.Trace key) (event : RawTrace.Event key) :
    Option Nat → Prop
  | none => True
  | some index => EngineEventSnapshotMatchesAt event trace.stages[index]?

instance eventSnapshotMatchesIndexDecidable {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (trace : RawTrace.Trace key) (event : RawTrace.Event key) :
    (index : Option Nat) → Decidable (EngineEventSnapshotMatchesIndex trace event index)
  | none => isTrue trivial
  | some index => eventSnapshotMatchesAtDecidable event trace.stages[index]?

def EngineEventSnapshotMatches {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (event : RawTrace.Event key) : Prop :=
  EngineEventSnapshotMatchesIndex trace event event.stageSnapshot

instance eventSnapshotMatchesDecidable {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (trace : RawTrace.Trace key) (event : RawTrace.Event key) :
    Decidable (EngineEventSnapshotMatches trace event) :=
  eventSnapshotMatchesIndexDecidable trace event event.stageSnapshot

structure EngineBindingsShape {outer : Ctx} {judgment : Judgment}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (plan : Frame.CodePlan outer judgment) (trace : RawTrace.Trace key)
    (bindings : Array EngineBinding) : Prop where
  count : bindings.size = trace.events.size
  records : ∀ index : Fin bindings.size,
    bindings[index].eventIndex = index.val ∧
      (bindings[index]).ValidAt plan trace.events[index.val]?
  snapshots : ∀ snapshot ∈ trace.stages.toList, EngineSnapshotBound trace snapshot
  events : ∀ event ∈ trace.events.toList, EngineEventSnapshotMatches trace event
  stores : ∀ store ∈ trace.stores.toList, EngineSnapshotIndexValid trace store.stageSnapshot

instance engineBindingsShapeDecidable {outer : Ctx} {judgment : Judgment}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (plan : Frame.CodePlan outer judgment) (trace : RawTrace.Trace key)
    (bindings : Array EngineBinding) : Decidable (EngineBindingsShape plan trace bindings) :=
  decidable_of_iff
    (bindings.size = trace.events.size ∧
      (∀ index : Fin bindings.size,
        bindings[index].eventIndex = index.val ∧
          (bindings[index]).ValidAt plan trace.events[index.val]?) ∧
      (∀ snapshot ∈ trace.stages.toList, EngineSnapshotBound trace snapshot) ∧
      (∀ event ∈ trace.events.toList, EngineEventSnapshotMatches trace event) ∧
      (∀ store ∈ trace.stores.toList, EngineSnapshotIndexValid trace store.stageSnapshot))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.count, h.records, h.snapshots, h.events, h.stores⟩⟩

structure EngineTraceView {outer : Ctx} {judgment : Judgment}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (plan : Frame.IndexedPlan outer judgment) (trace : RawTrace.Trace key) where
  bindings : Array EngineBinding
  shape : EngineBindingsShape plan.plan trace bindings

namespace EngineTraceView

variable {outer : Ctx} {judgment : Judgment} {owner : Identity.ArtifactInstance}
  {key : Identity.RunKey owner} {plan : Frame.IndexedPlan outer judgment}
  {trace : RawTrace.Trace key}

def check (plan : Frame.IndexedPlan outer judgment) (trace : RawTrace.Trace key)
    (bindings : Array EngineBinding) : Option (EngineTraceView plan trace) :=
  if shape : EngineBindingsShape plan.plan trace bindings then some ⟨bindings, shape⟩ else none

theorem check_isSome (bindings : Array EngineBinding) :
    (check plan trace bindings).isSome = true ↔ EngineBindingsShape plan.plan trace bindings := by
  unfold check
  split
  · exact ⟨fun _ => ‹EngineBindingsShape plan.plan trace bindings›, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (by contradiction)⟩

def binding (view : EngineTraceView plan trace) (event : Fin trace.events.size) : EngineBinding :=
  view.bindings[(⟨event.val, view.shape.count.symm ▸ event.isLt⟩ : Fin view.bindings.size)]

theorem binding_index (view : EngineTraceView plan trace) (event : Fin trace.events.size) :
    (view.binding event).eventIndex = event.val :=
  (view.shape.records ⟨event.val, view.shape.count.symm ▸ event.isLt⟩).1

theorem binding_matches (view : EngineTraceView plan trace) (event : Fin trace.events.size) :
    (view.binding event).Matches trace.events[event] := by
  have valid := (view.shape.records ⟨event.val, view.shape.count.symm ▸ event.isLt⟩).2
  change (view.binding event).ValidAt plan.plan trace.events[event.val]? at valid
  have found : trace.events[event.val]? = some trace.events[event] := by simp
  rw [found] at valid
  exact valid.2.2

theorem binding_subject (view : EngineTraceView plan trace) (event : Fin trace.events.size) :
    (view.binding event).subject.Valid plan.plan := by
  have valid := (view.shape.records ⟨event.val, view.shape.count.symm ▸ event.isLt⟩).2
  change (view.binding event).ValidAt plan.plan trace.events[event.val]? at valid
  have found : trace.events[event.val]? = some trace.events[event] := by simp
  rw [found] at valid
  exact valid.1

def UniformAssociated (view : EngineTraceView plan trace) (use : UniformUse trace) : Prop :=
  use.WellFormed ∧
    (view.binding use.request).subject = (view.binding use.returned).subject ∧
    ((view.binding use.primitive).subject = (view.binding use.request).subject ∨
      (view.binding use.primitive).subject = .wrapper ∨
      (view.binding use.primitive).subject = .unresolved)

instance uniformAssociatedDecidable (view : EngineTraceView plan trace) (use : UniformUse trace) :
    Decidable (view.UniformAssociated use) :=
  inferInstanceAs (Decidable (use.WellFormed ∧
    (view.binding use.request).subject = (view.binding use.returned).subject ∧
    ((view.binding use.primitive).subject = (view.binding use.request).subject ∨
      (view.binding use.primitive).subject = .wrapper ∨
      (view.binding use.primitive).subject = .unresolved)))

end EngineTraceView

def isPrefixKind : RawTrace.EventKind → Bool
  | .foldBegin | .foldSuspend | .foldBase | .foldResume | .foldEnd | .pathClosed |
    .cutSuspend | .cutResume => true
  | _ => false

structure EnginePrefixRef {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} (trace : RawTrace.Trace key) where
  event : Fin trace.events.size
  kind : isPrefixKind trace.events[event].kind = true

structure ContributionEventRef {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) where
  event : Fin trace.events.size
  kind : trace.events[event].kind = .rowContribution
  available : trace.events[event].fields.result.isSome = true

def ContributionEventRef.root {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} (reference : ContributionEventRef trace) : Nat :=
  trace.events[reference.event].fields.result.get reference.available

end RePPL.Execution.EngineTrace

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
