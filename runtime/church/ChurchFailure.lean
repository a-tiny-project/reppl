module

public section

set_option autoImplicit false

namespace ChurchFailure

structure OwnedText where
  bytes : ByteArray
  truncated : Bool
  deriving BEq

instance : Repr OwnedText where
  reprPrec value precedence := reprPrec (value.bytes.data, value.truncated) precedence

def OwnedText.text? (value : OwnedText) : Option String := String.fromUTF8? value.bytes

private structure Input where
  words : Array UInt64
  blobs : Array ByteArray
  wordAt : Nat := 0
  blobAt : Nat := 0

private abbrev Reader := StateT Input (Except String)

private def word : Reader UInt64 := do
  let input ← get
  if input.wordAt ≥ input.words.size then throw "Accy record word count"
  set { input with wordAt := input.wordAt + 1 }
  return input.words[input.wordAt]!

private def word32 : Reader UInt64 := do
  let value ← word
  if value.toNat > 4294967295 then throw "Accy record UInt32 overflow"
  return value

private def flag : Reader Bool := do
  match (← word32).toNat with
  | 0 => return false
  | 1 => return true
  | _ => throw "Accy record presence flag"

private def blob : Reader ByteArray := do
  let input ← get
  if input.blobAt ≥ input.blobs.size then throw "Accy record byte field count"
  set { input with blobAt := input.blobAt + 1 }
  return input.blobs[input.blobAt]!

private def text (capacity : Nat) : Reader OwnedText := do
  let bytes ← blob
  let length := (← word32).toNat
  let truncated ← flag
  if bytes.size != capacity + 1 || length > capacity then throw "Accy record text length"
  if bytes[length]! != 0 then throw "Accy record text terminator"
  return ⟨bytes.extract 0 length, truncated⟩

private def arrayOf {α : Type} (count : Nat) (read : Reader α) : Reader (Array α) := do
  let mut result := #[]
  for _ in [:count] do
    result := result.push (← read)
  return result

inductive Stage where
  | conversion
  | lift
  | backend
  | preparation
  | compile
  | load
  | workspace
  | invoke
  deriving Repr, BEq, Inhabited

private def readStage : Reader Stage := do
  match (← word32).toNat with
  | 0 => return .conversion
  | 1 => return .lift
  | 2 => return .backend
  | 3 => return .preparation
  | 4 => return .compile
  | 5 => return .load
  | 6 => return .workspace
  | 7 => return .invoke
  | _ => throw "Accy record unknown Stage"

inductive KernelStage where
  | kernelize
  | register
  | decode
  | lower
  | emit
  deriving Repr, BEq, Inhabited

private def readKernelStage : Reader KernelStage := do
  match (← word32).toNat with
  | 0 => return .kernelize
  | 1 => return .register
  | 2 => return .decode
  | 3 => return .lower
  | 4 => return .emit
  | _ => throw "Accy record unknown KernelStage"

inductive PreparationKind where
  | pass
  | verifier
  | target
  | exhausted
  | manager
  deriving Repr, BEq, Inhabited

private def readPreparationKind : Reader PreparationKind := do
  match (← word32).toNat with
  | 0 => return .pass
  | 1 => return .verifier
  | 2 => return .target
  | 3 => return .exhausted
  | 4 => return .manager
  | _ => throw "Accy record unknown PreparationKind"

inductive LocationRelation where
  | first
  | fusedWith
  | calledFrom
  | within
  deriving Repr, BEq, Inhabited

private def readLocationRelation : Reader LocationRelation := do
  match (← word32).toNat with
  | 0 => return .first
  | 1 => return .fusedWith
  | 2 => return .calledFrom
  | 3 => return .within
  | _ => throw "Accy record unknown LocationRelation"

inductive LocationKind where
  | file
  | range
  | name
  deriving Repr, BEq, Inhabited

private def readLocationKind : Reader LocationKind := do
  match (← word32).toNat with
  | 0 => return .file
  | 1 => return .range
  | 2 => return .name
  | _ => throw "Accy record unknown LocationKind"

inductive BackendClause where
  | none
  | operation
  | mask
  | warpKind
  | elementType
  | addressSpace
  | shape
  | controlFlow
  | signature
  | stageMemory
  | subgroupOperation
  | feature
  | dtype
  | floatControl
  | texture
  | runtime
  | callDepth
  | bindingSlot
  | bindingBytes
  | bufferLimit
  | subgroupSize
  deriving Repr, BEq, Inhabited

private def readBackendClause : Reader BackendClause := do
  match (← word32).toNat with
  | 0 => return .none
  | 1 => return .operation
  | 2 => return .mask
  | 3 => return .warpKind
  | 4 => return .elementType
  | 5 => return .addressSpace
  | 6 => return .shape
  | 7 => return .controlFlow
  | 8 => return .signature
  | 9 => return .stageMemory
  | 10 => return .subgroupOperation
  | 11 => return .feature
  | 12 => return .dtype
  | 13 => return .floatControl
  | 14 => return .texture
  | 15 => return .runtime
  | 16 => return .callDepth
  | 17 => return .bindingSlot
  | 18 => return .bindingBytes
  | 19 => return .bufferLimit
  | 20 => return .subgroupSize
  | _ => throw "Accy record unknown BackendClause"

inductive BackendSubject where
  | none
  | name
  | helper
  deriving Repr, BEq, Inhabited

private def readBackendSubject : Reader BackendSubject := do
  match (← word32).toNat with
  | 0 => return .none
  | 1 => return .name
  | 2 => return .helper
  | _ => throw "Accy record unknown BackendSubject"

inductive BackendFigures where
  | plain
  | bound
  | requiredReported
  deriving Repr, BEq, Inhabited

private def readBackendFigures : Reader BackendFigures := do
  match (← word32).toNat with
  | 0 => return .plain
  | 1 => return .bound
  | 2 => return .requiredReported
  | _ => throw "Accy record unknown BackendFigures"

inductive AllocationTerm where
  | retained
  | transient
  deriving Repr, BEq, Inhabited

private def readAllocationTerm : Reader AllocationTerm := do
  match (← word32).toNat with
  | 0 => return .retained
  | 1 => return .transient
  | _ => throw "Accy record unknown AllocationTerm"

inductive AllocationReason where
  | quota
  | contiguous
  deriving Repr, BEq, Inhabited

private def readAllocationReason : Reader AllocationReason := do
  match (← word32).toNat with
  | 0 => return .quota
  | 1 => return .contiguous
  | _ => throw "Accy record unknown AllocationReason"

inductive BodyKind where
  | missingMeasurement
  | launchFeasibility
  | performancePolicy
  | compilationPolicy
  | loadingPolicy
  deriving Repr, BEq, Inhabited

private def readBodyKind : Reader BodyKind := do
  match (← word32).toNat with
  | 0 => return .missingMeasurement
  | 1 => return .launchFeasibility
  | 2 => return .performancePolicy
  | 3 => return .compilationPolicy
  | 4 => return .loadingPolicy
  | _ => throw "Accy record unknown BodyKind"

inductive BodyResource where
  | targetProfile
  | graphNodes
  | graphEdges
  | sourceBytes
  | emittedBytes
  | compileWork
  | codeBytes
  | registersPerThread
  | localAllocationBytes
  | sharedAllocationBytes
  | stackBytesPerThread
  | localBytesPerThread
  | spillLoadBytes
  | spillStoreBytes
  | threadsPerBlock
  | activeBlocksPerMultiprocessor
  | loadedImages
  | mappedImageBytes
  | imageSections
  | imageImports
  | imageRelocations
  | externalSymbols
  | externalNameBytes
  | virtualWords
  | virtualPredicates
  | parameterBytes
  | staticSharedBytesBound
  | dynamicSharedBytesMinimum
  deriving Repr, BEq, Inhabited

private def readBodyResource : Reader BodyResource := do
  match (← word32).toNat with
  | 0 => return .targetProfile
  | 1 => return .graphNodes
  | 2 => return .graphEdges
  | 3 => return .sourceBytes
  | 4 => return .emittedBytes
  | 5 => return .compileWork
  | 6 => return .codeBytes
  | 7 => return .registersPerThread
  | 8 => return .localAllocationBytes
  | 9 => return .sharedAllocationBytes
  | 10 => return .stackBytesPerThread
  | 11 => return .localBytesPerThread
  | 12 => return .spillLoadBytes
  | 13 => return .spillStoreBytes
  | 14 => return .threadsPerBlock
  | 15 => return .activeBlocksPerMultiprocessor
  | 16 => return .loadedImages
  | 17 => return .mappedImageBytes
  | 18 => return .imageSections
  | 19 => return .imageImports
  | 20 => return .imageRelocations
  | 21 => return .externalSymbols
  | 22 => return .externalNameBytes
  | 23 => return .virtualWords
  | 24 => return .virtualPredicates
  | 25 => return .parameterBytes
  | 26 => return .staticSharedBytesBound
  | 27 => return .dynamicSharedBytesMinimum
  | _ => throw "Accy record unknown BodyResource"

inductive Target where
  | cpu
  | cuda
  deriving Repr, BEq, Inhabited

private def readTarget : Reader Target := do
  match (← word32).toNat with
  | 0 => return .cpu
  | 1 => return .cuda
  | _ => throw "Accy record unknown Target"

inductive RandomProfile where
  | sourceReachedXoshiro
  | philoxModelKeyV1
  | accyZeroV1
  deriving Repr, BEq, Inhabited

private def readRandomProfile : Reader RandomProfile := do
  match (← word32).toNat with
  | 0 => return .sourceReachedXoshiro
  | 1 => return .philoxModelKeyV1
  | 2 => return .accyZeroV1
  | _ => throw "Accy record unknown RandomProfile"

structure Excess where
  present : Bool
  bound : OwnedText
  limit : UInt64
  in_use : UInt64
  request : UInt64
  deriving Repr

private def readExcess : Reader Excess := do
  let present ← flag
  let bound ← text 64
  let limit ← word
  let in_use ← word
  let request ← word
  return { present, bound, limit, in_use, request }

structure LocationFrame where
  relation : LocationRelation
  kind : LocationKind
  label : OwnedText
  line : UInt64
  column : UInt64
  end_line : UInt64
  end_column : UInt64
  start_byte : UInt64
  end_byte : UInt64
  deriving Repr

private def readLocationFrame : Reader LocationFrame := do
  let relation ← readLocationRelation
  let kind ← readLocationKind
  let label ← text 64
  let line ← word32
  let column ← word32
  let end_line ← word32
  let end_column ← word32
  let start_byte ← word
  let end_byte ← word
  return { relation, kind, label, line, column, end_line, end_column, start_byte, end_byte }

structure Location where
  present : Bool
  count : UInt64
  truncated : Bool
  frames : Array LocationFrame
  rendered : OwnedText
  deriving Repr

private def readLocation : Reader Location := do
  let present ← flag
  let count ← word32
  let truncated ← flag
  let frames ← arrayOf 4 (readLocationFrame)
  let rendered ← text 192
  if count.toNat > 4 then throw "Accy record location count"
  return { present, count, truncated, frames, rendered }

structure Cause where
  present : Bool
  error_name : OwnedText
  operation_present : Bool
  operation : OwnedText
  message : OwnedText
  location : Location
  excess : Excess
  deriving Repr

private def readCause : Reader Cause := do
  let present ← flag
  let error_name ← text 64
  let operation_present ← flag
  let operation ← text 64
  let message ← text 192
  let location ← readLocation
  let excess ← readExcess
  return { present, error_name, operation_present, operation, message, location, excess }

structure BackendRefusal where
  present : Bool
  clause : BackendClause
  operation : OwnedText
  subject : BackendSubject
  subject_name : OwnedText
  helper : UInt64
  figures : BackendFigures
  limit : UInt64
  in_use : UInt64
  request : UInt64
  required : UInt64
  reported : UInt64
  deriving Repr

private def readBackendRefusal : Reader BackendRefusal := do
  let present ← flag
  let clause ← readBackendClause
  let operation ← text 64
  let subject ← readBackendSubject
  let subject_name ← text 64
  let helper ← word32
  let figures ← readBackendFigures
  let limit ← word
  let in_use ← word
  let request ← word
  let required ← word
  let reported ← word
  return { present, clause, operation, subject, subject_name, helper, figures, limit, in_use, request, required, reported }

structure Preparation where
  present : Bool
  kind : PreparationKind
  pipeline : OwnedText
  pass_present : Bool
  pass_name : OwnedText
  target_operation : OwnedText
  target_symbol_present : Bool
  target_symbol : OwnedText
  verifier_present : Bool
  verifier_error : OwnedText
  worker_count : UInt64
  cause : Cause
  deriving Repr

private def readPreparation : Reader Preparation := do
  let present ← flag
  let kind ← readPreparationKind
  let pipeline ← text 64
  let pass_present ← flag
  let pass_name ← text 64
  let target_operation ← text 64
  let target_symbol_present ← flag
  let target_symbol ← text 64
  let verifier_present ← flag
  let verifier_error ← text 64
  let worker_count ← word
  let cause ← readCause
  return { present, kind, pipeline, pass_present, pass_name, target_operation, target_symbol_present, target_symbol, verifier_present, verifier_error, worker_count, cause }

structure Allocation where
  present : Bool
  term : AllocationTerm
  reason : AllocationReason
  quota : UInt64
  reservation : UInt64
  actual_allocation : UInt64
  request : UInt64
  retained_reservation : UInt64
  transient_reservation : UInt64
  deriving Repr

private def readAllocation : Reader Allocation := do
  let present ← flag
  let term ← readAllocationTerm
  let reason ← readAllocationReason
  let quota ← word
  let reservation ← word
  let actual_allocation ← word
  let request ← word
  let retained_reservation ← word
  let transient_reservation ← word
  return { present, term, reason, quota, reservation, actual_allocation, request, retained_reservation, transient_reservation }

structure Measurement where
  present : Bool
  value : UInt64
  deriving Repr

private def readMeasurement : Reader Measurement := do
  let present ← flag
  let value ← word
  return { present, value }

structure BodyRefusal where
  present : Bool
  kind : BodyKind
  resource : BodyResource
  limit : UInt64
  observed : Measurement
  in_use : UInt64
  request : Measurement
  deriving Repr

private def readBodyRefusal : Reader BodyRefusal := do
  let present ← flag
  let kind ← readBodyKind
  let resource ← readBodyResource
  let limit ← word
  let observed ← readMeasurement
  let in_use ← word
  let request ← readMeasurement
  return { present, kind, resource, limit, observed, in_use, request }

structure BodySnapshot where
  present : Bool
  profile : OwnedText
  target : Target
  cuda_sm : Measurement
  driver_version : Measurement
  registers_per_thread : Measurement
  local_bytes_per_thread : Measurement
  stack_bytes_per_thread : Measurement
  spill_load_bytes : Measurement
  spill_store_bytes : Measurement
  static_shared_bytes : Measurement
  max_dynamic_shared_bytes : Measurement
  constant_bytes : Measurement
  code_bytes : Measurement
  max_threads_per_block : Measurement
  threads_per_block : Measurement
  active_blocks_per_multiprocessor : Measurement
  deriving Repr

private def readBodySnapshot : Reader BodySnapshot := do
  let present ← flag
  let profile ← text 256
  let target ← readTarget
  let cuda_sm ← readMeasurement
  let driver_version ← readMeasurement
  let registers_per_thread ← readMeasurement
  let local_bytes_per_thread ← readMeasurement
  let stack_bytes_per_thread ← readMeasurement
  let spill_load_bytes ← readMeasurement
  let spill_store_bytes ← readMeasurement
  let static_shared_bytes ← readMeasurement
  let max_dynamic_shared_bytes ← readMeasurement
  let constant_bytes ← readMeasurement
  let code_bytes ← readMeasurement
  let max_threads_per_block ← readMeasurement
  let threads_per_block ← readMeasurement
  let active_blocks_per_multiprocessor ← readMeasurement
  return { present, profile, target, cuda_sm, driver_version, registers_per_thread, local_bytes_per_thread, stack_bytes_per_thread, spill_load_bytes, spill_store_bytes, static_shared_bytes, max_dynamic_shared_bytes, constant_bytes, code_bytes, max_threads_per_block, threads_per_block, active_blocks_per_multiprocessor }

structure BodyAdmission where
  present : Bool
  kernel_present : Bool
  kernel : UInt64
  work_present : Bool
  work : UInt64
  refusal : BodyRefusal
  measured : BodySnapshot
  deriving Repr

private def readBodyAdmission : Reader BodyAdmission := do
  let present ← flag
  let kernel_present ← flag
  let kernel ← word
  let work_present ← flag
  let work ← word
  let refusal ← readBodyRefusal
  let measured ← readBodySnapshot
  return { present, kernel_present, kernel, work_present, work, refusal, measured }

structure Kernel where
  body_refusal : BodyRefusal
  present : Bool
  stage_present : Bool
  stage : KernelStage
  work_present : Bool
  work : UInt64
  segment_present : Bool
  segment : OwnedText
  requested_bytes : UInt64
  refusal : BackendRefusal
  cause : Cause
  allocation : Allocation
  deriving Repr

private def readKernel : Reader Kernel := do
  let body_refusal ← readBodyRefusal
  let present ← flag
  let stage_present ← flag
  let stage ← readKernelStage
  let work_present ← flag
  let work ← word
  let segment_present ← flag
  let segment ← text 64
  let requested_bytes ← word
  let refusal ← readBackendRefusal
  let cause ← readCause
  let allocation ← readAllocation
  return { body_refusal, present, stage_present, stage, work_present, work, segment_present, segment, requested_bytes, refusal, cause, allocation }

structure Failure where
  body : BodyAdmission
  present : Bool
  stage : Stage
  error_present : Bool
  error_name : OwnedText
  preparation : Preparation
  kernel : Kernel
  load : BackendRefusal
  deriving Repr

private def readFailure : Reader Failure := do
  let body ← readBodyAdmission
  let present ← flag
  let stage ← readStage
  let error_present ← flag
  let error_name ← text 64
  let preparation ← readPreparation
  let kernel ← readKernel
  let load ← readBackendRefusal
  return { body, present, stage, error_present, error_name, preparation, kernel, load }

structure InvocationRecord where
  handle : UInt64
  observation_present : Bool
  completed : Bool
  status : UInt64
  lane_exhaustion : UInt64
  accepted_launches : UInt64
  nonempty_grid_launches : UInt64
  launch_count_saturated : Bool
  draw_present : Bool
  profile : RandomProfile
  draw_input : Array UInt64
  cursor_before : Array UInt64
  cursor_after : Array UInt64
  accy : Failure
  excess : Excess
  deriving Repr

private def readInvocationRecord : Reader InvocationRecord := do
  let handle ← word
  let observation_present ← flag
  let completed ← flag
  let status ← word
  let lane_exhaustion ← word32
  let accepted_launches ← word
  let nonempty_grid_launches ← word
  let launch_count_saturated ← flag
  let draw_present ← flag
  let profile ← readRandomProfile
  let draw_input ← arrayOf 3 (word)
  let cursor_before ← arrayOf 4 (word)
  let cursor_after ← arrayOf 4 (word)
  let accy ← readFailure
  let excess ← readExcess
  if nonempty_grid_launches > accepted_launches then throw "Accy record launch counts"
  return { handle, observation_present, completed, status, lane_exhaustion, accepted_launches, nonempty_grid_launches, launch_count_saturated, draw_present, profile, draw_input, cursor_before, cursor_after, accy, excess }

private def decodeFields {α : Type} (read : Reader α) (words : Array UInt64)
    (blobs : Array ByteArray) : Except String α := do
  let (value, rest) ← read.run { words, blobs }
  if rest.wordAt != words.size || rest.blobAt != blobs.size then throw "Accy record trailing fields"
  return value

def Failure.decode (words : Array UInt64) (blobs : Array ByteArray) : Except String Failure := do
  if words.size != 240 || blobs.size != 30 then throw "Accy record field counts"
  decodeFields readFailure words blobs

def InvocationRecord.decode (words : Array UInt64) (blobs : Array ByteArray) :
    Except String InvocationRecord := do
  if words.size != 267 || blobs.size != 31 then throw "Accy record field counts"
  decodeFields readInvocationRecord words blobs

def RandomProfile.ofTag (value : UInt32) : Except String RandomProfile :=
  decodeFields readRandomProfile #[value.toUInt64] #[]

end ChurchFailure
