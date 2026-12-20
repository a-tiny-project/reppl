import RePPL.Api
import Church.Native
import Church.Execution.Profile
import RePPL.Execution.Identity
import RePPL.Execution.Observation

set_option autoImplicit false

namespace Church.Execution

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Dialect.Signature RePPL.Choir.Dialect RePPL.Execution RePPL.Choir.Writer

structure LoadedIdentity where
  info : ArtifactInfo

structure CompiledArtifact (s : Signature) where
  private mk ::
  «instance» : RePPL.Execution.Identity.ArtifactInstance
  written : Written s
  program : Native.Program s
  moduleSignature : written.module.signature = s
  loaded : Option LoadedIdentity := none
  observedProfile : Option RePPL.Execution.Identity.ProfileKey := none

structure CompilationReceipt {s : Signature} (written : Written s) where
  private mk ::
  key : RePPL.Execution.Identity.ArtifactKey
  outcome : Observation.Outcome (CompiledArtifact s)
  refusal : Option ChurchRuntime.Refusal := none
  heldWritten : ∀ artifact, outcome = .held artifact → artifact.written = written
  heldKey : ∀ artifact, outcome = .held artifact → artifact.instance.key = key

private def statusOfError (phase : Observation.Phase) (error : IO.Error)
    (classification : Observation.Classification := .unclassified) : Observation.Status :=
  { phase,
    code :=
      match error with
      | .otherError code _ => some code
      | _ => none
    reason := some error.toString
    classification }

private def keyOf {s : Signature} (written : Written s) (budget : UInt64)
    (route : RePPL.Execution.Identity.CompilationRoute)
    (profile : Option RePPL.Execution.Identity.ProfileKey)
    (backend : Option ChurchRuntime.CompileBackend) : RePPL.Execution.Identity.ArtifactKey :=
  { bytes := written.bytes
    argumentKey := typeKey s.argument
    answerKey := typeKey s.answer
    atoms := written.atoms
    dataPolicy := written.data.map fun policy => ⟨policy.words, policy.inputWords⟩
    budget,
    route,
    requestedBackend := backend.map ChurchRuntime.CompileBackend.fields,
    requestedProfile := profile }

private def compilationLost {s : Signature} (written : Written s)
    (key : RePPL.Execution.Identity.ArtifactKey) (status : Observation.Status)
    (refusal : Option ChurchRuntime.Refusal := none) : CompilationReceipt written :=
  { key,
    outcome := .lost status,
    refusal
    heldWritten := by intro artifact impossible; cases impossible
    heldKey := by intro artifact impossible; cases impossible }

/-- Compile retained written Choir bytes (`Written s`) into a tracked
`CompiledArtifact s`, recording the artifact's content identity or the exact
failure phase and reason in a `CompilationReceipt`.

**Obligations.** Ties the held native artifact to its written bytes and
compilation route; records execution provenance without proving semantic
equivalence of native machine code to mathematical `λCh` laws.

**Surface spelling.** `let receipt ← Church.Execution.compileWritten written`. -/
def compileWritten {s : Signature} (written : Written s)
    (budget : UInt64 := Native.defaultWorkspaceBudget)
    (route : RePPL.Execution.Identity.CompilationRoute := .automatic)
    (profile : Option RePPL.Execution.Identity.ProfileKey := none)
    (backend : Option ChurchRuntime.CompileBackend := none) : IO (CompilationReceipt written) := do
  let key := keyOf written budget route profile backend
  if route == .deterministicAccyFragment && backend.isNone then
    return compilationLost written key
      { phase := .validation, reason := some "the deterministic fragment route requires an explicit backend",
        classification := .validationRefusal }
  if signature : written.module.signature = s then
    let nativeRoute := match route with
      | .automatic => ChurchRuntime.CompileRoute.automatic
      | .deterministicAccyFragment => ChurchRuntime.CompileRoute.deterministicFragment
    let nativePrecision := match profile.map RePPL.Execution.Identity.ProfileKey.scalarPrecision with
      | some .f32 => ChurchRuntime.CompilePrecision.f32
      | some .f64 => ChurchRuntime.CompilePrecision.f64
      | none => ChurchRuntime.CompilePrecision.default
    let compiled ← (written.compileProfileRefusing nativeRoute (backend.getD .cpu) nativePrecision
      false false budget).toBaseIO
    match compiled with
    | .error error =>
        return compilationLost written key (statusOfError .observation error .observationRefusal)
    | .ok native =>
        let refusal := match native with
          | .error refusal => some refusal
          | .ok _ => none
        match written.checkedCompiled native with
        | .error error =>
            return compilationLost written key (statusOfError (if refusal.isSome then .compilation else .validation)
              error.toIOError) refusal
        | .ok program =>
            let observed ← (ArtifactInfo.artifactInfoHandle program.handle).toBaseIO
            match observed with
            | .error error =>
                return compilationLost written key (statusOfError .observation error .observationRefusal)
            | .ok info =>
                let derived : Except String
                    (Option RePPL.Execution.Identity.ProfileKey) := match info with
                      | none => .ok none
                      | some actual =>
                          (Profile.profileFromArtifact actual
                              ((profile.map RePPL.Execution.Identity.ProfileKey.narrowing).getD
                                .rounded)).map
                            some
                match derived with
                | .error reason =>
                    return compilationLost written key
                      { phase := .validation, reason := some reason, classification := .validationRefusal }
                | .ok observedProfile =>
                    if route ==
                        RePPL.Execution.Identity.CompilationRoute.deterministicAccyFragment then
                      unless Profile.fragmentSelectionMatches (backend.getD .cpu) info do
                        return compilationLost written key
                          { phase := .validation, reason := some "the loaded fragment does not match the selected backend or draw-free protocol",
                            classification := .validationRefusal }
                    match profile with
                    | some expected =>
                        unless observedProfile == some expected do
                          return compilationLost written key
                            { phase := .validation, reason := some "the loaded numeric profile differs from the requested profile",
                              classification := .validationRefusal }
                    | none => pure ()
                    let owner ← RePPL.Execution.Identity.ArtifactInstance.freshWithKey key
                    return {
                      key := key
                      outcome := .held {
                        «instance» := owner.val, written, program, moduleSignature := signature,
                        loaded := info.map fun info => ⟨info⟩, observedProfile }
                      heldWritten := by intro artifact held; cases held; rfl
                      heldKey := by intro artifact held; cases held; exact owner.property
                    }
  else
    return compilationLost written key
      { phase := .validation, reason := some "the retained module has a different signature",
        classification := .validationRefusal }

/-- Observation projection for a `CompiledArtifact s` invocation: `.native`
retains the raw decoded `s.answer.Native` value, while `.bounded` unwraps a
`.sum .unit ty` exhaustion wrapper and records `inl ()` as a lost observation.

**Obligations.** `.bounded` requires both `s.answer = .sum .unit ty` and proof
that the lowered entry has exhaustion sites (`regionLoops = true`); a lost
observation does not identify which loop or arena site exhausted.

**Surface spelling.** Passed to `CompiledArtifact.invoke` or
`CompiledArtifact.invokeChain`, e.g. `artifact.invoke .native arg`. -/
inductive ResultView {s : Signature} (artifact : CompiledArtifact s) where
  /-- Retain the complete decoded answer in an invocation receipt. A
  successfully decoded value is held as `s.answer.Native`, including any sum
  wrapper. Decoding errors are lost observations. -/
  | native
  /-- Read an exhaustion-wrapped answer as an observation of `ty`. Requires
  the answer shape `sum unit ty` and the entry's exhaustion classification.
  The right branch is held, while the left unit is lost without identifying
  the exhausted site. Decoding errors are also lost observations. -/
  | bounded (ty : Ty) (answer : s.answer = .sum .unit ty)
      (looped : regionLoops artifact.written.module.entry = true)

def ResultView.payload {s : Signature} {artifact : CompiledArtifact s} : ResultView artifact → Ty
  | .native => s.answer
  | .bounded ty _ _ => ty

abbrev ResultView.Payload {s : Signature} {artifact : CompiledArtifact s}
    (view : ResultView artifact) :=
  view.payload.Native

def ResultView.key {s : Signature} {artifact : CompiledArtifact s} : ResultView artifact → String
  | .native => "native:" ++ typeKey s.answer
  | .bounded ty _ _ => "bounded:" ++ typeKey ty

private def decoderStatus (message : String) : Observation.Status :=
  { phase := .observation, reason := some message, classification := .observationRefusal }

def ResultView.observe {s : Signature} {artifact : CompiledArtifact s} (view : ResultView artifact)
    (decoded : Except String s.answer.Native) : Observation.Outcome view.Payload :=
  match decoded with
  | .error message => .lost (decoderStatus message)
  | .ok value =>
      match view with
      | .native => .held value
      | .bounded _ answer _ =>
          match answer ▸ value with
          | .inl () => .lost { phase := .execution, tag := some 0 }
          | .inr value => .held value

structure ReturnedBuffers where
  answer : ByteArray
  workspace : ByteArray
  chainAfter : Option ByteArray

def recordingBuffers (recording : ChurchRuntime.RecordedCall) : Option ReturnedBuffers :=
  if recording.code = 0 then
    some { answer := recording.answer,
           workspace := recording.workspace,
           chainAfter := recording.chain }
  else none

structure CapturedBuffers where
  lanes : ByteArray
  segment : ByteArray

def observeCaptured {s : Signature} (artifact : CompiledArtifact s) (view : ResultView artifact)
    (atoms : Native.Atoms) (captured : CapturedBuffers) : Observation.Outcome view.Payload :=
  view.observe (s.answer.decodeCarried captured.lanes captured.segment artifact.program.data atoms)

structure InvocationReceipt {s : Signature} (artifact : CompiledArtifact s)
    (view : ResultView artifact) where
  private mk ::
  key : RePPL.Execution.Identity.RunKey artifact.instance
  viewObserved : key.viewKey = view.key
  argument : s.argument.Native
  decoderAtoms : Native.Atoms
  returned : Option ReturnedBuffers
  recording : Option ChurchRuntime.RecordedCall
  recordingReturned : ∀ raw, recording = some raw → returned = recordingBuffers raw
  captured : Option CapturedBuffers
  decoded : Option (Except String s.answer.Native)
  captureReturned : captured.isSome = true → returned.isSome = true
  decodeObserved : ∀ words, captured = some words →
    decoded = some (s.answer.decodeCarried words.lanes words.segment artifact.program.data decoderAtoms)
  outcome : Observation.Outcome view.Payload
  captureObserved : ∀ words, captured = some words →
    outcome = observeCaptured artifact view decoderAtoms words
  heldAvailable : ∀ value, outcome = .held value →
    returned.isSome = true ∧ captured.isSome = true ∧
      ∃ decodedValue, decoded = some (.ok decodedValue)

theorem InvocationReceipt.captured_outcome {s : Signature} {artifact : CompiledArtifact s}
    {view : ResultView artifact} (receipt : InvocationReceipt artifact view)
    {words : CapturedBuffers} (captured : receipt.captured = some words) :
    receipt.outcome = observeCaptured artifact view receipt.decoderAtoms words :=
  receipt.captureObserved words captured

theorem InvocationReceipt.held_has_buffers {s : Signature} {artifact : CompiledArtifact s}
    {view : ResultView artifact} (receipt : InvocationReceipt artifact view) {value : view.Payload}
    (held : receipt.outcome = .held value) :
    receipt.returned.isSome = true ∧
      receipt.captured.isSome = true ∧
      ∃ decodedValue, receipt.decoded = some (.ok decodedValue) :=
  receipt.heldAvailable value held

private def lostReceipt {s : Signature} (artifact : CompiledArtifact s) (view : ResultView artifact)
    (key : RePPL.Execution.Identity.RunKey artifact.instance) (viewBound : key.viewKey = view.key)
    (argument : s.argument.Native) (atoms : Native.Atoms) (returned : Option ReturnedBuffers)
    (status : Observation.Status) : InvocationReceipt artifact view :=
  { key,
    viewObserved := viewBound,
    argument,
    decoderAtoms := atoms,
    returned,
    recording := none,
    recordingReturned := by intro raw impossible; cases impossible
    captured := none,
    decoded := none
    captureReturned := by intro impossible; cases impossible
    decodeObserved := by intro words impossible; cases impossible
    outcome := .lost status
    captureObserved := by intro words impossible; cases impossible
    heldAvailable := by intro value impossible; cases impossible }

private def InvocationReceipt.withRecording {s : Signature} {artifact : CompiledArtifact s}
    {view : ResultView artifact} (receipt : InvocationReceipt artifact view)
    (raw : ChurchRuntime.RecordedCall) (binding : receipt.returned = recordingBuffers raw) :
    InvocationReceipt artifact view :=
  { receipt with
    recording := some raw
    recordingReturned := by intro actual equal; cases equal; exact binding }

private def runKey {s : Signature} (artifact : CompiledArtifact s) (view : ResultView artifact)
    (ordinal : Nat) (chain : Option ByteArray) (narrowing : ChurchRuntime.Narrowing)
    (capture : Option RePPL.Execution.Identity.EncodedCapture) :
    RePPL.Execution.Identity.RunKey artifact.instance :=
  { ordinal,
    viewKey := view.key
    narrowing :=
      match narrowing with
      | .rounded => .rounded
      | .normal => .normal
    argument := none,
    capture := capture
    suppliedAnswer := .empty,
    suppliedWorkspace := .empty,
    initialChain := chain
    observedProfile := artifact.observedProfile.map fun actual =>
      { actual with
        narrowing :=
          match narrowing with
          | .rounded => .rounded
          | .normal => .normal }
    capacities :=
      { workspaceBytes := artifact.program.workspaceBytes,
        answerBytes := 8 * s.answer.lanes
        dataWords := artifact.program.data.map (·.words)
        inputWords := artifact.program.data.bind (·.inputWords) } }

private def invokeOn {s : Signature} (artifact : CompiledArtifact s) (view : ResultView artifact)
    (argument : s.argument.Native) (chain : Option ByteArray) (narrowing : ChurchRuntime.Narrowing)
    (capture : Option RePPL.Execution.Identity.EncodedCapture) :
    IO (InvocationReceipt artifact view) := artifact.instance.withInvocation fun ordinal => do
  let key := runKey artifact view ordinal chain narrowing capture
  let carried ← (artifact.program.carried argument).toBaseIO
  match carried with
  | .error error =>
      return lostReceipt artifact view key (by rfl) argument artifact.program.atoms none
        (statusOfError .validation error .validationRefusal)
  | .ok (words, segment) =>
      let key := { key with argument := some ⟨words.bytes, segment, words.atoms.names⟩ }
      let workspace ← (artifact.program.workspaceFor segment).toBaseIO
      match workspace with
      | .error error =>
          return lostReceipt artifact view key (by rfl) argument words.atoms none
            (statusOfError .validation error .validationRefusal)
      | .ok workspace =>
          let key := { key with suppliedWorkspace := workspace }
          let called ← (do
            match chain with
            | some state =>
                if s.argument.declared then
                  ChurchRuntime.callChainDataRecordingHandle artifact.program.handle words.bytes
                    segment .empty workspace state
                else
                  ChurchRuntime.callChainRecordingHandle artifact.program.handle words.bytes .empty
                    workspace state
            | none =>
                if s.argument.declared then
                  ChurchRuntime.callDataRecordingHandle artifact.program.handle words.bytes segment
                    .empty workspace
                else
                  ChurchRuntime.callRecordingHandle artifact.program.handle words.bytes .empty
                    workspace).toBaseIO
          match called with
          | .error error =>
              return lostReceipt artifact view key (by rfl) argument words.atoms none
                (statusOfError .execution error)
          | .ok recording =>
              if failed : recording.code ≠ 0 then
                return (lostReceipt artifact view key (by rfl) argument words.atoms none
                  { phase := .execution, code := some recording.code }).withRecording recording
                    (by simp [recordingBuffers, failed, lostReceipt])
              else
                have success : recording.code = 0 := by simpa using failed
                let returned : ReturnedBuffers :=
                  { answer := recording.answer,
                    workspace := recording.workspace,
                    chainAfter := recording.chain }
                match recording.record with
                | .error message =>
                    return (lostReceipt artifact view key (by rfl) argument words.atoms (some returned)
                      (decoderStatus message)).withRecording recording
                        (by simp [recordingBuffers, success, returned, lostReceipt])
                | .ok _ => pure ()
                let captured ← (artifact.program.readCarriedWords returned.answer returned.workspace
                  narrowing).toBaseIO
                match captured with
                | .error error =>
                    return (lostReceipt artifact view key (by rfl) argument words.atoms (some returned)
                      (statusOfError .observation error .observationRefusal)).withRecording recording
                        (by simp [recordingBuffers, success, returned, lostReceipt])
                | .ok (lanes, segment) =>
                    let captured : CapturedBuffers := ⟨lanes, segment⟩
                    let decoded :=
                      s.answer.decodeCarried lanes segment artifact.program.data words.atoms
                    return {
                      key := key
                      viewObserved := rfl
                      argument := argument
                      decoderAtoms := words.atoms
                      returned := some returned
                      recording := some recording
                      recordingReturned := by
                        intro actual equal
                        cases equal
                        simp [recordingBuffers, success, returned]
                      captured := some captured
                      decoded := some decoded
                      captureReturned := by intro; rfl
                      decodeObserved := by intro actual equal; cases equal; rfl
                      outcome := view.observe decoded
                      captureObserved := by intro actual equal; cases equal; rfl
                      heldAvailable := by
                        intro value held
                        refine ⟨rfl, rfl, ?_⟩
                        cases resultEq : decoded with
                        | error message => simp [ResultView.observe, resultEq] at held
                        | ok actual => exact ⟨actual, rfl⟩
                    }

/-- Execute a tracked `CompiledArtifact s` on `argument` under `view`,
returning an `InvocationReceipt` capturing the argument, raw buffers, decoded
result, and observation status (`.held` or `.lost`).

**Obligations.** Records per-call provenance and respects `view` (`.native` vs
`.bounded` exhaustion filtering) without asserting a semantic correctness proof.

**Surface spelling.** `let receipt ← artifact.invoke .native arg`. -/
def CompiledArtifact.invoke {s : Signature} (artifact : CompiledArtifact s)
    (view : ResultView artifact) (argument : s.argument.Native)
    (narrowing : ChurchRuntime.Narrowing := .rounded)
    (capture : Option RePPL.Execution.Identity.EncodedCapture := none) :
    IO (InvocationReceipt artifact view) :=
  invokeOn artifact view argument none narrowing capture

/-- Execute a tracked `CompiledArtifact s` using explicit RNG state bytes
`chain`, returning an `InvocationReceipt` that retains both the decoded
observation under `view` and the post-call generator state.

**Obligations.** Supply a valid serialized `ChainState` byte buffer (e.g. from
`Church.Native.seedChain`); identical input chain bytes replay identical draws.

**Surface spelling.** `let receipt ← artifact.invokeChain .native arg chain.bytes`. -/
def CompiledArtifact.invokeChain {s : Signature} (artifact : CompiledArtifact s)
    (view : ResultView artifact) (argument : s.argument.Native) (chain : ByteArray)
    (narrowing : ChurchRuntime.Narrowing := .rounded)
    (capture : Option RePPL.Execution.Identity.EncodedCapture := none) :
    IO (InvocationReceipt artifact view) :=
  invokeOn artifact view argument (some chain) narrowing capture

end Church.Execution

attribute [api execution]
  Church.Execution.compileWritten
  Church.Execution.ResultView
  Church.Execution.CompiledArtifact.invoke
  Church.Execution.CompiledArtifact.invokeChain
