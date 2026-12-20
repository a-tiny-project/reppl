import Church.Execution
import Church.Accy.Capture

set_option autoImplicit false

namespace Church.Accy.Compiled

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Dialect RePPL.Choir.Writer RePPL.Execution.Accy RePPL.Execution.Observation
open RePPL.Execution.Identity Church.Execution

structure _root_.Church.Accy.Compiled {captures argument result : Ty} (region : Region captures argument result) where
  private mk ::
  artifact : CompiledArtifact region.signature
  capture : Capture captures
  moduleObserved : artifact.written.module = region.module
  admission : ∃ limits, region.write limits = .ok artifact.written

def view {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) : ResultView compiled.artifact :=
  if looped : region.outerMissing = true then
    .bounded result
      (by simpa [looped] using region.signature_answer)
      (by rw [compiled.moduleObserved]; exact looped)
  else .native

theorem payload {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) : compiled.view.payload = result := by
  unfold view
  split
  · rfl
  · rename_i plain
    simp only [ResultView.payload]
    rw [region.signature_answer]
    simp [plain]

private def refused (phase : Phase) (reason : String) : Status :=
  { phase,
    reason := some reason
    classification := if phase = .observation then .observationRefusal else .validationRefusal }

structure Compilation {captures argument result : Ty} (region : Region captures argument result) where
  private mk ::
  receipt : Option ((written : Written region.signature) × CompilationReceipt written)
  outcome : Outcome (Compiled region)

def compile {captures argument result : Ty} (region : Region captures argument result)
    (captures : captures.Native) (backend : ChurchRuntime.CompileBackend)
    (limits : Limits := .executing) (budget : UInt64 := Native.defaultWorkspaceBudget)
    (expectedProfile : Option ProfileKey := none) : IO (Compilation region) := do
  let capture ← match Capture.bind region captures with
    | .ok capture => pure capture
    | .error reason => return ⟨none, .lost (refused .validation reason)⟩
  match admitted : region.write limits with
  | .error reason => return ⟨none, .lost (refused .validation reason.describe)⟩
  | .ok written =>
      let receipt ← compileWritten written (budget := budget) (route := .deterministicAccyFragment)
        (profile := expectedProfile) (backend := some backend)
      match held : receipt.outcome with
      | .lost status => return ⟨some ⟨written, receipt⟩, .lost status⟩
      | .held artifact =>
          let origin : artifact.written.module = region.module := by
            rw [receipt.heldWritten artifact held]
            exact Written.admit_module admitted
          let admission : ∃ checkedLimits, region.write checkedLimits = .ok artifact.written := by
            refine ⟨limits, ?_⟩
            rw [receipt.heldWritten artifact held]
            exact admitted
          return ⟨some ⟨written, receipt⟩, .held ⟨artifact, capture, origin, admission⟩⟩

theorem written_admitted {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) : ∃ limits, region.write limits = .ok compiled.artifact.written :=
  compiled.admission

private structure PackedView where
  lanes : List UInt8
  segment : List UInt8
  atoms : List String
  deriving DecidableEq

private def packedView (input : Option EncodedInput) : Option PackedView :=
  input.map fun value => ⟨value.lanes.data.toList, value.segment.data.toList, value.atoms.toList⟩

def captureMetadata {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) : EncodedCapture :=
  { typeKey := compiled.capture.codec.typeKey
    codec := ("reppl-fragment-public-lanes-v1:" ++ compiled.capture.codec.typeKey).toUTF8
    packing := "capture-prefix-argument-suffix-v1".toUTF8
    input :=
      ⟨compiled.capture.lanes.bytes, compiled.capture.segment, compiled.capture.lanes.atoms.names⟩ }

def pack {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native) : region.signature.argument.Native :=
  region.signature_argument.symm ▸ (compiled.capture.value, argument)

private structure CaptureView where
  typeKey : String
  codec : List UInt8
  packing : List UInt8
  input : Option PackedView
  deriving DecidableEq

private def captureView (capture : Option EncodedCapture) : Option CaptureView :=
  capture.map fun value =>
    ⟨value.typeKey, value.codec.data.toList, value.packing.data.toList,
      packedView (some value.input)⟩

def ReceiptInputs {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native)
    (receipt : InvocationReceipt compiled.artifact compiled.view) : Prop :=
  match region.signature.argument.encodeCarried (compiled.pack argument)
      compiled.artifact.program.data compiled.artifact.program.atoms with
  | .error _ => False
  | .ok (words, segment) =>
      packedView receipt.key.argument =
          packedView (some ⟨words.bytes, segment, words.atoms.names⟩) ∧
        captureView receipt.key.capture = captureView (some compiled.captureMetadata)

instance {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native)
    (receipt : InvocationReceipt compiled.artifact compiled.view) :
    Decidable (ReceiptInputs compiled argument receipt) := by
  unfold ReceiptInputs
  split <;> infer_instance

structure Invocation {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native) where
  private mk ::
  receipt : InvocationReceipt compiled.artifact compiled.view
  inputs : Decidable (ReceiptInputs compiled argument receipt)

def Invocation.outcome {captures argument result : Ty} {region : Region captures argument result}
    {compiled : Compiled region} {argument : argument.Native}
    (invocation : Invocation compiled argument) : Outcome result.Native :=
  match invocation.receipt.outcome with
  | .lost status => .lost status
  | .held value =>
      match invocation.inputs with
      | .isFalse _ => .lost (refused .observation "fragment receipt input packing mismatch")
      | .isTrue _ => .held (Eq.mp (congrArg Ty.Native compiled.payload) value)

def invoke {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native)
    (narrowing : ChurchRuntime.Narrowing := .rounded) : IO (Invocation compiled argument) := do
  let receipt ← compiled.artifact.invoke compiled.view (compiled.pack argument) narrowing
    (some compiled.captureMetadata)
  return ⟨receipt, inferInstance⟩

def invokeChain {captures argument result : Ty} {region : Region captures argument result}
    (compiled : Compiled region) (argument : argument.Native) (chain : ByteArray)
    (narrowing : ChurchRuntime.Narrowing := .rounded) : IO (Invocation compiled argument) := do
  let receipt ← compiled.artifact.invokeChain compiled.view (compiled.pack argument) chain narrowing
    (some compiled.captureMetadata)
  return ⟨receipt, inferInstance⟩

theorem Invocation.held_inputs {captures argument result : Ty}
    {region : Region captures argument result} {compiled : Compiled region}
    {argument : argument.Native} (invocation : Invocation compiled argument) {value : result.Native}
    (held : invocation.outcome = .held value) :
    ReceiptInputs compiled argument invocation.receipt := by
  unfold outcome at held
  cases observed : invocation.receipt.outcome with
  | lost status => simp [observed] at held
  | held actual =>
      cases inputs : invocation.inputs with
      | isFalse _ => simp [observed, inputs] at held
      | isTrue evidence => exact evidence

end Church.Accy.Compiled
