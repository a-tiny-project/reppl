import Church.Accy.Compiled
import RePPL.Execution.ProfileSemantics

set_option autoImplicit false

namespace Church.Accy.ProfileBoundary

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Execution.Accy RePPL.Execution.Identity RePPL.Execution.ProfileSemantics Church.Execution

def boundaryWords (ty : Ty) (bytes : ByteArray) : List UInt64 :=
  (List.range ty.lanes).map fun index => Ty.readWord bytes (8 * index)

def OutputRep {captures argument result : Ty} (profile : ProfileKey)
    (_region : Region captures argument result) (value : result.Native)
    (profileValue : ProfileValue profile result) : Prop :=
  ∃ words segment,
    result.encodeCarried value none = .ok (words, segment) ∧
      BoundaryRep profile result (boundaryWords result words.bytes) profileValue

def InputRep {captures argument result : Ty} (profile : ProfileKey)
    (_region : Region captures argument result) (capture : Capture captures)
    (argumentValue : argument.Native)
    (environment : ProfileEnv profile [.product captures argument]) : Prop :=
  ∃ words segment,
    (Ty.product captures argument).encodeCarried (capture.value, argumentValue) none =
        .ok (words, segment) ∧
      BoundaryRep profile (.product captures argument)
        (boundaryWords (.product captures argument) words.bytes) (environment .head)

def _root_.Church.Accy.Compiled.Invocation.InputRep {captures argument result : Ty}
    {region : Region captures argument result} {compiled : Compiled region}
    {argumentValue : argument.Native} (invocation : Compiled.Invocation compiled argumentValue)
    (profile : ProfileKey) (environment : ProfileEnv profile [.product captures argument]) : Prop :=
  invocation.receipt.key.observedProfile = some profile ∧
    Compiled.ReceiptInputs compiled argumentValue invocation.receipt ∧
    Church.Accy.ProfileBoundary.InputRep profile region compiled.capture argumentValue environment

def _root_.Church.Accy.Compiled.Invocation.OutputRep {captures argument result : Ty}
    {region : Region captures argument result} {compiled : Compiled region}
    {argumentValue : argument.Native} (invocation : Compiled.Invocation compiled argumentValue)
    (profile : ProfileKey) (profileValue : ProfileValue profile result) : Prop :=
  invocation.receipt.key.observedProfile = some profile ∧
    ∃ value,
      invocation.outcome = .held value ∧
        Church.Accy.ProfileBoundary.OutputRep profile region value profileValue

theorem _root_.Church.Accy.Compiled.Invocation.outputRep_inputs {captures argument result : Ty}
    {region : Region captures argument result} {compiled : Compiled region}
    {argumentValue : argument.Native} (invocation : Compiled.Invocation compiled argumentValue)
    {profile : ProfileKey} {profileValue : ProfileValue profile result}
    (represented : invocation.OutputRep profile profileValue) :
    Compiled.ReceiptInputs compiled argumentValue invocation.receipt := by
  obtain ⟨_, value, held, _⟩ := represented
  exact invocation.held_inputs held

theorem _root_.Church.Accy.Compiled.Invocation.outputRep_captured {captures argument result : Ty}
    {region : Region captures argument result} {compiled : Compiled region}
    {argumentValue : argument.Native} (invocation : Compiled.Invocation compiled argumentValue)
    {profile : ProfileKey} {profileValue : ProfileValue profile result}
    (represented : invocation.OutputRep profile profileValue) :
    ∃ snapshot,
      invocation.receipt.captured = some snapshot ∧
        invocation.receipt.outcome =
          observeCaptured compiled.artifact compiled.view invocation.receipt.decoderAtoms
            snapshot := by
  obtain ⟨_, value, held, _⟩ := represented
  cases observed : invocation.receipt.outcome with
  | lost status => simp [Compiled.Invocation.outcome, observed] at held
  | held actual =>
      have available := (invocation.receipt.held_has_buffers observed).2.1
      cases captured : invocation.receipt.captured with
      | none => simp [captured] at available
      | some snapshot =>
          exact ⟨snapshot, rfl, observed.symm.trans (invocation.receipt.captured_outcome captured)⟩

end Church.Accy.ProfileBoundary
