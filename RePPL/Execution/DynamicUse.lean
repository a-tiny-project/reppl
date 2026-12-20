module

public import RePPL.Execution.RawTrace
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.DynamicUse

def ActivationEntry : RawTrace.EventKind → Prop
  | .callEnter | .callbackEnter | .foldBegin => True
  | _ => False

def ActivationReturn : RawTrace.EventKind → Prop
  | .callReturn | .callbackReturn | .foldEnd => True
  | _ => False

def ActivationCloses : RawTrace.EventKind → RawTrace.EventKind → Prop
  | .callEnter, .callReturn | .callbackEnter, .callbackReturn | .foldBegin, .foldEnd => True
  | _, _ => False

structure ActivationFrame where
  entered : Nat
  kind : RawTrace.EventKind
  activation : Nat
  environment : Nat
  parent : Option Nat
  deriving DecidableEq, Repr

def ActivationFresh {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (index activation : Nat) : Prop :=
  ∀ earlier event,
    earlier < index →
      trace.events[earlier]? = some event →
      ActivationEntry event.kind →
      event.fields.activation ≠ some activation

inductive ActivationStep {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (index : Nat) : List ActivationFrame → List ActivationFrame → Prop where
  | enter {stack : List ActivationFrame} {event : RawTrace.Event key} {frame : ActivationFrame} :
      trace.events[index]? = some event → ActivationEntry event.kind →
      frame.entered = index → frame.kind = event.kind →
      event.fields.activation = some frame.activation →
      event.fields.environment = some frame.environment → event.fields.parent = frame.parent →
      frame.parent = stack.head?.map ActivationFrame.activation →
      ActivationFresh trace index frame.activation →
      ActivationStep trace index stack (frame :: stack)
  | leave {stack : List ActivationFrame} {event : RawTrace.Event key} {frame : ActivationFrame} :
      trace.events[index]? = some event → ActivationCloses frame.kind event.kind →
      event.fields.activation = some frame.activation →
      event.fields.environment = some frame.environment → event.fields.parent = frame.parent →
      ActivationStep trace index (frame :: stack) stack
  | ordinary {stack : List ActivationFrame} {event : RawTrace.Event key} :
      trace.events[index]? = some event → ¬ ActivationEntry event.kind →
      ¬ ActivationReturn event.kind → ActivationStep trace index stack stack

inductive ActivationPrefix {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) : Nat → List ActivationFrame → Prop where
  | reset : ActivationPrefix trace 0 []
  | next {index : Nat} {before after : List ActivationFrame} :
      ActivationPrefix trace index before → ActivationStep trace index before after →
      ActivationPrefix trace (index + 1) after

inductive ActivationSegment {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) : Nat → Nat → List ActivationFrame → List ActivationFrame → Prop where
  | empty (index : Nat) (stack : List ActivationFrame) :
      ActivationSegment trace index index stack stack
  | next {start index : Nat} {first before after : List ActivationFrame} :
      ActivationSegment trace start index first before →
      ActivationStep trace index before after → ActivationSegment trace start (index + 1) first after

structure DynamicUseOf {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} (trace : RawTrace.Trace key)
    (begin completed : Fin trace.events.size) where
  frame : ActivationFrame
  callers : List ActivationFrame
  history : ActivationPrefix trace begin.val callers
  opened : ActivationStep trace begin.val callers (frame :: callers)
  begun : frame.entered = begin.val
  completedAfter : begin.val < completed.val
  inside : ActivationSegment trace (begin.val + 1) completed.val (frame :: callers) (frame :: callers)
  closed : ActivationStep trace completed.val (frame :: callers) callers

inductive CaptureRepresentation where
  | inlineSnapshot
  | declaredEnvironment
  deriving DecidableEq, Repr

structure ClosureCaptureOf {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (trace : RawTrace.Trace key) (creator : ActivationFrame) (callers : List ActivationFrame) (creation : RawTrace.OperationRef)
    (functionValue : Nat) (captureType : Ch.Syntax.Type.Ty) where
  event : Fin trace.events.size
  store : Fin trace.stores.size
  representation : CaptureRepresentation
  environment : Nat
  creatorBefore : creator.entered < event.val
  origin : trace.events[event].origin = .target creation
  kind : trace.events[event].kind =
    match representation with | .inlineSnapshot => .operation | .declaredEnvironment => .environmentCreated
  creatorActivation : trace.events[event].fields.activation = some creator.activation
  capturedParent : trace.events[event].fields.environment = some creator.environment
  functionObserved : trace.events[event].fields.continuation = some functionValue
  storeObserved : trace.events[event].fields.argument = some store.val
  environmentObserved : trace.events[event].fields.result = some environment
  storedType : trace.stores[store].ty = some captureType
  storage : match representation with
    | .inlineSnapshot => trace.stores[store].region = .workspace
    | .declaredEnvironment => trace.stores[store].region = .arena ∧ trace.stores[store].offset = environment
  activeCreator : ActivationPrefix trace event.val (creator :: callers)

theorem ActivationCloses.notEntry {beginning ending : RawTrace.EventKind}
    (closed : ActivationCloses beginning ending) : ¬ ActivationEntry ending := by
  unfold ActivationCloses at closed
  split at closed <;> simp_all [ActivationEntry]

theorem ActivationStep.enter_parent {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key} {index : Nat}
    {before after : List ActivationFrame} (step : ActivationStep trace index before after)
    {event : RawTrace.Event key} (observed : trace.events[index]? = some event)
    (entered : ActivationEntry event.kind) :
    event.fields.parent = before.head?.map ActivationFrame.activation := by
  cases step with
  | enter found kind enteredAt same activation environment parent expected fresh =>
      have equal := Option.some.inj (found.symm.trans observed)
      subst event
      exact parent.trans expected
  | leave found closes activation environment parent =>
      have equal := Option.some.inj (found.symm.trans observed)
      apply False.elim
      apply ActivationCloses.notEntry closes
      rw [equal]
      exact entered
  | ordinary found notEntry notReturn =>
      have equal := Option.some.inj (found.symm.trans observed)
      subst event
      exact False.elim (notEntry entered)

theorem ActivationSegment.append {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} {start middle stop : Nat}
    {first second last : List ActivationFrame}
    (left : ActivationSegment trace start middle first second)
    (right : ActivationSegment trace middle stop second last) :
    ActivationSegment trace start stop first last := by
  induction right with
  | empty => exact left
  | next previous step induction => exact .next (induction left) step

end RePPL.Execution.DynamicUse

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
