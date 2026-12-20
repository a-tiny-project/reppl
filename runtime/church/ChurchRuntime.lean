module

public import ChurchFailure

public section

/-! The boundary between RePPL and Choir.

Bytes, words, and program handles cross. The native side holds no Lean object
outside `../native/src/lean_ffi.zig`, and Lean holds a compiled program only as an opaque
handle. The Lean kernel does not check the native implementation.

A native refusal names the step that refused with an `IO.Error`. Calls on
an explicit chain also carry the final state after entry. The typed layer
over these entries is `Church.Native`.
-/

set_option autoImplicit false

namespace ChurchRuntime

/-- Hand a serialized Choir module to the native side, and read back the
container Choir's own encoder produces from what its reader built.

This checks representation stability: decoding and re-encoding canonical input
returns the same bytes. Arbitrary accepted layouts may normalize. Byte equality
alone does not establish semantic agreement with the Lean program or validate
how the native reader interprets the container. Semantic field comparisons and
execution witnesses provide separate evidence for the cases they exercise.
Resource-bearing inputs are refused because this runtime has no resource binding
or rewrite policy. -/
@[extern "reppl_church_round_trip"]
opaque roundTrip (module : @& ByteArray) : IO ByteArray

private opaque ProgramHandlePointed : NonemptyType

/-- The native side's handle to one compiled program. The program is released
when the last reference to its handle drops, so no Lean code releases it and
no call outlives it. -/
def ProgramHandle : Type := ProgramHandlePointed.type

instance : Nonempty ProgramHandle := ProgramHandlePointed.property

private opaque WorkspacePointed : NonemptyType

def Workspace : Type := WorkspacePointed.type

instance : Nonempty Workspace := WorkspacePointed.property

@[extern "reppl_church_lean_stream_open"]
opaque openStream (programs : @& Array ProgramHandle) (plan initial chain : @& ByteArray)
    (capacity : UInt64) : IO Workspace

@[extern "reppl_church_lean_stream_snapshot"]
opaque snapshotStream (workspace : @& Workspace) : IO Workspace

@[extern "reppl_church_lean_stream_query"]
opaque queryStream (workspace : @& Workspace) (programs : @& Array ProgramHandle) : IO ByteArray

@[extern "reppl_church_lean_stream_feed"]
opaque feedStream (workspace : @& Workspace) (programs : @& Array ProgramHandle)
    (input : @& ByteArray) (start stop skip : UInt64) : IO ByteArray

@[extern "reppl_church_lean_stream_read"]
opaque readStream (workspace : @& Workspace) : IO (ByteArray × ByteArray)

/-- Read a serialized Choir module, check that its argument and answer have
these type keys, carry it to the core dialects, and generate machine code for
it.

Compiling is separate from calling because a program is compiled once and
called many times. Everything that costs a parse happens here. `budget` bounds
the bytes of the program's argument, its answer, and the workspace its tensors
need; a program over it is refused at compile time, never at a call. The
refusal comes back as this compile's value, read from the record the native
side filled for this call alone; `compileHandle` names it. -/
@[extern "reppl_church_lean_compile"]
private opaque compileFields (module : @& ByteArray) (argument answer : @& String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ProgramHandle)

/-- Frozen call-time storage and optional policy metadata. Policy may be absent;
present zero values remain distinct. -/
structure Needs where
  answerLanes : UInt64
  workspaceBytes : UInt64
  dataWords : Option UInt64
  dataInputWords : Option UInt64
  deriving Repr, BEq

/-- What a compiled program needs of every call: its answer's lanes and its
workspace's bytes. Both are fixed when it compiles. -/
@[extern "reppl_church_lean_needs"]
opaque needsHandle (program : @& ProgramHandle) : IO Needs

/-- A zeroed workspace of exactly the bytes a compiled program needs. -/
@[extern "reppl_church_lean_workspace"]
opaque workspaceHandle (program : @& ProgramHandle) : IO ByteArray

@[extern "reppl_church_lean_data_workspace_bytes"]
opaque dataWorkspaceBytesHandle (program : @& ProgramHandle) (segmentWords : UInt64) : IO UInt64

@[extern "reppl_church_lean_data_workspace"]
opaque dataWorkspaceHandle (program : @& ProgramHandle) (segmentWords : UInt64) : IO ByteArray

/-- The data arena's used words in the workspace a call of this program left,
dead records included. The call runs no program. -/
@[extern "reppl_church_lean_arena_used"]
opaque arenaUsedHandle (program : @& ProgramHandle) (workspace : @& ByteArray) : IO UInt64

/-- What an image does with a weight that leaves the normal range. The native
side reads a constructor by its position. -/
inductive Narrowing where
  /-- Below the normal range a weight rounds, once. -/
  | rounded
  /-- A nonzero weight that would leave the normal range is refused, so every
  weight in the image is exact. Benchmark export reads under this. -/
  | normal
  deriving DecidableEq, Repr, Inhabited

/-- Call a compiled program once. Its argument, its answer, and its workspace
are 64-bit words, eight little-endian bytes per lane. The answer is sized from
the program's needs. The workspace is taken at its size, and one smaller than
the program needs is refused as `Outcome.workspaceTooSmall`. Each is written in
place when the caller holds its only reference, and both come back so a caller
can pass them again. A run that latches numerical failure is refused as
`Outcome.callRefused`, and one that reaches a lowered `fail` as
`Outcome.domainFailure`; the first reason a run latches is the one it reports. -/
@[extern "reppl_church_lean_call"]
opaque callHandle (program : @& ProgramHandle) (arguments : @& ByteArray)
    (answer workspace : ByteArray) : IO (ByteArray × ByteArray)

/-- The caller's buffers after entry. A native stop clears the answer's length
and preserves its storage. The workspace and generator bytes are exactly those
left by the call, including any draws before the stop. -/
structure ChainStop where
  reason : IO.Error
  answer : ByteArray
  workspace : ByteArray
  bytes : ByteArray

/-- A refusal before entry consumes no draws. From entry on, a failure carries
the state at the interruption, even if the program drew nothing. -/
inductive ChainFailure where
  | refused (reason : IO.Error)
  | stopped (stop : ChainStop)

def ChainFailure.reason : ChainFailure → IO.Error
  | .refused reason => reason
  | .stopped stop => stop.reason

/-- Use `action.toBaseIO` to inspect an explicit chain on both outcomes.
Binding the action directly in `IO` raises the original error and discards
any continuation. -/
abbrev ChainIO := EIO ChainFailure

@[inline] def ChainIO.before {α : Type} (action : IO α) : ChainIO α :=
  EIO.adapt .refused action

instance : MonadLift ChainIO IO where
  monadLift := EIO.toIO ChainFailure.reason

/-- Call a compiled program once, as `callHandle` does, drawing from `chain`,
32 bytes of generator state, and from nothing else. The chain is advanced in
place when the caller holds its only reference, and otherwise copied exactly
and the copy advanced, so a shared chain is left as it was. A chain of another
size is refused as `Outcome.chainSizeMismatch`, and one that is all zero as
`Outcome.generatorUnseeded`, before the program runs. Once the program starts,
the answer, workspace and chain return on success or in `ChainFailure.stopped`. -/
@[extern "reppl_church_lean_call_chain_state"]
opaque callChainHandle (program : @& ProgramHandle) (arguments : @& ByteArray)
    (answer workspace chain : ByteArray) : ChainIO (ByteArray × ByteArray × ByteArray)

/-- Like `callHandle` with a declared argument. Pass the segment beside its
lanes, and size the workspace with `dataWorkspaceHandle`. -/
@[extern "reppl_church_lean_call_data"]
opaque callDataHandle (program : @& ProgramHandle) (arguments segment : @& ByteArray)
    (answer workspace : ByteArray) : IO (ByteArray × ByteArray)

@[extern "reppl_church_lean_call_chain_data_state"]
opaque callChainDataHandle (program : @& ProgramHandle) (arguments segment : @& ByteArray)
    (answer workspace chain : ByteArray) : ChainIO (ByteArray × ByteArray × ByteArray)

@[extern "reppl_church_lean_capture"]
private opaque captureHandle (program : @& ProgramHandle) (key : @& String) (narrowing : Narrowing)
    (answer workspace : @& ByteArray) : IO (Option ByteArray)

/-- Call and capture the declared root from the same workspace. A call refusal
throws. A read failure stays separate from an absent answer. -/
def completeHandle (program : ProgramHandle) (key : String) (narrowing : Narrowing)
    (arguments answer workspace : ByteArray) :
    IO (Except IO.Error (Option ByteArray) × ByteArray × ByteArray) := do
  let (answer, workspace) ← callHandle program arguments answer workspace
  let read ← (captureHandle program key narrowing answer workspace).toBaseIO
  return (read, answer, workspace)

/-- Copy an answer's lanes and segment before reusing either returned buffer.
Supply the answer and workspace from the same successful call. -/
@[extern "reppl_church_lean_capture_segment"]
opaque captureSegmentHandle (program : @& ProgramHandle) (narrowing : Narrowing)
    (answer workspace : @& ByteArray) : IO (ByteArray × ByteArray)

/-- Chain `index` of `seed`: the generator `reseed seed` starts, advanced by
`index` jumps of 2^128 draws. An index at or past 65,536 is refused as
`Outcome.chainOutOfRange`. -/
@[extern "reppl_church_lean_seed_chain"]
opaque seedChainBytes (seed index : UInt64) : IO ByteArray

@[extern "reppl_church_lean_word_on"]
opaque wordOnBytes (chain : ByteArray) : IO (UInt64 × ByteArray)

/-- The chain after `chain`: it advanced by one jump. -/
@[extern "reppl_church_lean_next_chain"]
opaque nextChainBytes (chain : @& ByteArray) : IO ByteArray

/-- Start the generator again from `seed`.

A compiled program is unaffected: the draws change and the code does not, so
a run is reproduced by seeding rather than by compiling again. Each Uniform
draw consumes one xoshiro256++ word `w` and returns `(w >> 11) * 2^-53`, on
the fixed grid `{k * 2^-53 | 0 ≤ k < 2^53}`. -/
@[extern "reppl_church_lean_reseed"]
opaque reseed (seed : UInt64) : IO Unit

/-- The most memory this process has had resident, in bytes, as the system
accounts it (`getrusage`); 0 where the system does not say. It is for
measurement and says nothing about a program. -/
@[extern "reppl_church_lean_peak_resident"]
opaque peakResident : IO UInt64

/-- What a compile checks its program against. The native side reads a
constructor by its position. -/
inductive Check where
  /-- Nothing: a program compiles once. -/
  | off
  /-- The program, compiled again with hoisting off. -/
  | hoisting
  deriving DecidableEq, Repr, Inhabited

/-- Set what later compiles check against, and answer what they checked
against before, as `IO.setStdout` does. Under a check each program is compiled
both ways, and each call runs both from one generator state and is refused as
`Outcome.hoistingChanged` unless their answers
and draws agree bit for bit. A compile refused one way and not the other, or
refused differently, is refused the same way. A program keeps the check it was
compiled under. Only tests turn a check on. -/
@[extern "reppl_church_lean_check"]
opaque setCheck (mode : Check) : IO Check

@[extern "reppl_church_lean_capacity"]
private opaque capacityFields : IO (Array (String × UInt64) × String × String × String)

/-! The native side's refusal codes that a caller may want to tell apart. Each
arrives as `IO.Error.otherError code message`. -/

namespace Outcome
/-- A call latched numerical failure: an invalid lane or an overflow. -/
def callRefused : UInt32 := 11
/-- A type holds a term native code has no carrier for. `Capacity.uncarried`
names it. -/
def resultTypeNotCarried : UInt32 := 14
/-- An argument's words are not the program's argument type. -/
def argumentTypeMismatch : UInt32 := 16
/-- Regions, or applications, branches, and attempts, nest deeper than
`Capacity.nestingDepth`. -/
def nestingDepthExceeded : UInt32 := 23
/-- A value that holds no tensor has more lanes than `Capacity.lanes`, or an
argument or answer needs more bytes than the compile's budget. -/
def valueLanesExceeded : UInt32 := 25
/-- A type key is longer than `Capacity.typeBytes`. -/
def typeKeyTooLong : UInt32 := 26
/-- A type has more nodes than `Capacity.typeNodes`. -/
def typeNodesExceeded : UInt32 := 27
/-- A program's tensors need more workspace than the compile's budget. -/
def tensorStorageExceeded : UInt32 := 32
/-- A call's workspace is smaller than its program needs. -/
def workspaceTooSmall : UInt32 := 33
/-- A shape's entries, lanes, or bytes do not fit in 64 bits. -/
def shapeOverflow : UInt32 := 34
/-- A shape has more axes than the native side carries. -/
def rankExceeded : UInt32 := 35
/-- The maps enclosing one position draw from more outside weight tensors than
the native side keeps prefix sums for. -/
def prefixSumsExceeded : UInt32 := 36
/-- Under the hoisting check, a call answered or drew differently with hoisting
off, or a compile refused differently. -/
def hoistingChanged : UInt32 := 37
/-- A loop's payload holds no tensor and has more lanes than
`Capacity.loopLanes`. -/
def loopLanesExceeded : UInt32 := 38
/-- Conversion holds more frames open at once than `Capacity.frames`. -/
def framesExceeded : UInt32 := 39
/-- A program names more distinct atoms than `Capacity.atoms`. -/
def atomsExceeded : UInt32 := 40
/-- The literal lanes budget was exceeded. -/
def literalLanesExceeded : UInt32 := 53
/-- The literal bytes budget was exceeded. -/
def literalBytesExceeded : UInt32 := 54
/-- The literal attribute nodes budget was exceeded. -/
def literalNodesExceeded : UInt32 := 55
/-- The literal attribute depth budget was exceeded. -/
def literalDepthExceeded : UInt32 := 56
/-- The expanded literal operations budget was exceeded. -/
def literalOperationsExceeded : UInt32 := 57
/-- The process runs with Apple's hardened runtime, which the native side's
executable-memory policy does not cover. -/
def hardenedHost : UInt32 := 58
/-- A call or a split was handed a chain that is all zero, a state no seeding
reaches. -/
def generatorUnseeded : UInt32 := 60
/-- A chain index at or past the runtime's 65,536 chains per seed. -/
def chainOutOfRange : UInt32 := 61
/-- A chain that is not the 32 bytes of one generator state. -/
def chainSizeMismatch : UInt32 := 62
/-- A call reached a lowered `fail`: a cast off its domain on a live lane. -/
def domainFailure : UInt32 := 64
/-- The module uses data, or names a data input bound, and names no arena. -/
def dataPolicyMissing : UInt32 := 65
/-- The module's data arena or input bound is not one natural number. -/
def dataPolicyMalformed : UInt32 := 66
/-- The data arena is past what a word offset can address. -/
def dataArenaLimitExceeded : UInt32 := 67
/-- The data input bound is past the arena. -/
def dataInputBoundExceeded : UInt32 := 68
/-- A data declaration holds more sorts than the native side lays out. -/
def dataSortsExceeded : UInt32 := 69
/-- A data constructor holds more children than the native side lays out. -/
def dataChildrenExceeded : UInt32 := 70
/-- A data image is past the words its caller gave it. -/
def dataImageTooSmall : UInt32 := 71
/-- A data image's weight narrows to zero, or a field is outside its type. -/
def dataImageRefused : UInt32 := 73
/-- Under the normal narrowing, a data image's weight leaves the normal range. -/
def dataImageNotNormal : UInt32 := 74
/-- A data row's value key or nodes are not the shape a row reads. -/
def dataRowRefused : UInt32 := 75
/-- A data image's header or node count is not one the native side wrote. -/
def dataImageMalformed : UInt32 := 76
/-- A categorical draw has more lanes than its integer law holds. -/
def categoricalLanesExceeded : UInt32 := 77
/-- A compile was refused with an error the entry does not name; the entry's message carries its stage, error and operation. -/
def unnamedRefusal : UInt32 := 82
def closureStorageExceeded : UInt32 := 83
def closureFramesExceeded : UInt32 := 84
def typeSyntaxBytesExceeded : UInt32 := 85
def typeSyntaxNodesExceeded : UInt32 := 86
def typeSyntaxDepthExceeded : UInt32 := 87
def imageCapacityExceeded : UInt32 := 88
def heldMismatch : UInt32 := 89
def dataConstructorsExceeded : UInt32 := 90
def dataDeclarationsExceeded : UInt32 := 91
def dataWorkspaceTooSmall : UInt32 := 92
end Outcome

/-- The last request a region of the native side could not fit. -/
structure Exhaustion where
  /-- A `runtime.Region`, as the native side names it. A memory region's limit, use, and request count bytes.
  A count region's limit is its bound, its use the count held when the bound
  refused, and its request the count that did not fit: all of it for a count
  read whole, such as a shape's axes, and one for a count taken one at a time,
  such as a walk's operations. -/
  region : String
  /-- The Choir segment, when the context refused, the architecture and bound,
  when Choir's target refused, and empty otherwise. -/
  segment : String
  limit : Nat
  inUse : Nat
  request : Nat
  /-- The length of the module being compiled or round tripped. -/
  moduleBytes : Nat
  deriving Repr

/-- The subterm of a type key the last refused compile found no carrier for:
the key's first bytes, at most 1,024 of them and ending at a character, the whole key's length, and the
bytes `[start, stop)` the subterm takes in it. The key's printer names the
subterm's path. -/
structure Uncarried where
  key : String
  bytes : Nat
  start : Nat
  stop : Nat
  deriving Repr

structure Refusal where
  outcome : UInt32
  message : String
  stage : Option String
  error : Option String
  operation : Option String
  function : Option String := none
  symbol : Option String := none
  detail : Option String := none
  exhaustion : Option Exhaustion
  uncarried : Option Uncarried
  errorTruncated : Bool := false
  operationTruncated : Bool := false
  segmentTruncated : Bool := false
  functionTruncated : Bool := false
  symbolTruncated : Bool := false
  detailTruncated : Bool := false
  accy : Option ChurchFailure.Failure := none
  deriving Repr

def stages : List String := ["context", "decode", "convert", "codegen", "resolve"]

private def refusalText (blobs : Array ByteArray) (blobIndex maxBytes : Nat) (length flag : UInt64) :
    Except String (String × Bool) := do
  let bytes := blobs[blobIndex]!
  unless bytes.size == maxBytes + 1 && length.toNat ≤ maxBytes do throw "church refusal text length"
  unless flag == 0 || flag == 1 do throw "church refusal text truncation flag"
  unless bytes[length.toNat]! == 0 do throw "church refusal text terminator"
  let some text := String.fromUTF8? (bytes.extract 0 length.toNat)
    | throw "church refusal text is not UTF-8"
  return (text, flag == 1)

private def refusalIndex (names : List String) (value : UInt64) : Except String (Option String) :=
  if value == (0 - 1 : UInt64) then .ok none
  else
    match names[value.toNat]? with
    | some name => .ok (some name)
    | none => .error "church refusal index is outside its enum"

private def refusalMessage (refusal : Refusal) : String :=
  let step := "the church runtime refused to compile"
  match refusal.exhaustion with
  | some found =>
      if found.region == "image_entries" then
        s!"{step}: the native image {found.segment} bound of {found.limit} entries refused {found.request} with {found.inUse} held, module of {found.moduleBytes} bytes"
      else if ["context", "scratch", "engine", "workspace", "image_bytes"].contains
          found.region then
        let segment := if found.segment.isEmpty then "" else s!" segment {found.segment}"
        s!"{step}: the {found.region} region{segment} refused {found.request} bytes with {found.inUse} of {found.limit} in use, module of {found.moduleBytes} bytes"
      else
        s!"{step}: the {found.region} bound of {found.limit} refused {found.request} with {found.inUse} held, module of {found.moduleBytes} bytes"
  | none =>
      match refusal.stage with
      | some stage =>
          let function := (refusal.function.map fun name => s!" in {name}").getD ""
          let operation := (refusal.operation.map fun name => s!" at {name}").getD ""
          let symbol := (refusal.symbol.map fun name => s!" for {name}").getD ""
          let detail := (refusal.detail.map fun text => s!": {text}").getD ""
          s!"{step} at its {stage} stage: {refusal.error.getD "unknown error"}{function}{operation}{symbol}{detail} (outcome {refusal.outcome})"
      | none => s!"{step}: {refusal.error.getD "unknown error"} (outcome {refusal.outcome})"

def Refusal.ofFields (words : Array UInt64) (blobs : Array ByteArray) (region : String) :
    Except String Refusal := do
  unless words.size == 266 && blobs.size == 37 do throw "church refusal field counts"
  unless words[0]!.toNat ≤ 4294967295 do throw "church refusal outcome exceeds UInt32"
  let stage ← refusalIndex stages words[1]!
  let (error, errorTruncated) ← refusalText blobs 0 64 words[2]! words[3]!
  unless words[4]! == 0 || words[4]! == 1 do throw "church refusal operation presence"
  let (operation, operationTruncated) ← refusalText blobs 1 64 words[5]! words[6]!
  unless (words[7]! == 0 - 1) == region.isEmpty do
    throw "church refusal region is not one the native side names"
  let (segment, segmentTruncated) ← refusalText blobs 2 64 words[8]! words[9]!
  let keyBytes := blobs[3]!
  let length := words[14]!.toNat
  let start := words[15]!.toNat
  let stop := words[16]!.toNat
  unless keyBytes.size == 1024 && start ≤ stop && stop ≤ length do
    throw "church refusal uncarried span"
  let excerpt := keyBytes.extract 0 (min length 1024)
  let split := if length ≤ 1024 then [0] else [0, 1, 2, 3]
  let some key := split.findSome? fun drop => String.fromUTF8? (excerpt.extract 0 (excerpt.size - drop))
    | throw "church refusal uncarried key is not UTF-8"
  let accy ← ChurchFailure.Failure.decode (words.extract 17 257) (blobs.extract 4 34)
  unless words[257]! == 0 || words[257]! == 1 do throw "church refusal function presence"
  let (function, functionTruncated) ← refusalText blobs 34 64 words[258]! words[259]!
  unless words[260]! == 0 || words[260]! == 1 do throw "church refusal symbol presence"
  let (symbol, symbolTruncated) ← refusalText blobs 35 64 words[261]! words[262]!
  unless words[263]! == 0 || words[263]! == 1 do throw "church refusal detail presence"
  let (detail, detailTruncated) ← refusalText blobs 36 192 words[264]! words[265]!
  let refusal : Refusal :=
    { outcome := words[0]!.toUInt32, message := "", stage,
      error := if error.isEmpty then none else some error,
      operation := if words[4]! == 1 then some operation else none,
      function := if words[257]! == 1 then some function else none,
      symbol := if words[260]! == 1 then some symbol else none,
      detail := if words[263]! == 1 then some detail else none,
      exhaustion := if region.isEmpty then none else some
        { region, segment, limit := words[10]!.toNat, inUse := words[11]!.toNat,
          request := words[12]!.toNat, moduleBytes := words[13]!.toNat },
      uncarried := if length == 0 then none else some { key, bytes := length, start, stop },
      errorTruncated, operationTruncated, segmentTruncated,
      functionTruncated, symbolTruncated, detailTruncated,
      accy := if accy.present then some accy else none }
  return { refusal with message := refusalMessage refusal }

def Refusal.toIOError (refusal : Refusal) : IO.Error := .otherError refusal.outcome refusal.message

private def compiledOfFields
    (fields : Except ((Array UInt64 × Array ByteArray) × String) ProgramHandle) :
    IO (Except Refusal ProgramHandle) := do
  match fields with
  | .ok handle => return .ok handle
  | .error ((words, blobs), region) =>
      match Refusal.ofFields words blobs region with
      | .ok refusal => return .error refusal
      | .error reason =>
          throw (IO.userError s!"church compile refusal could not be decoded: {reason}")

def compileHandle (module : ByteArray) (argument answer : String) (budget : UInt64) :
    IO (Except Refusal ProgramHandle) := do
  compiledOfFields (← compileFields module argument answer budget)

/-- Every limit the native side spends, every bound a module must fit, what it
has used, and the last request that did not fit. Limits keep their runtime
names, and the shim answers each by its runtime name. -/
structure Capacity where
  programs : Nat
  live : Nat
  contextBytes : Nat
  scratchBytes : Nat
  engineBytes : Nat
  mappedBytes : Nat
  moduleBytes : Nat
  answerBytes : Nat
  /-- Lanes in one value that holds no tensor. -/
  lanes : Nat
  /-- Regions open inside one another, the program's own first. -/
  nestingDepth : Nat
  /-- Lanes in a loop's payload that holds no tensor. -/
  loopLanes : Nat
  /-- Nodes in one type. -/
  typeNodes : Nat
  /-- Bytes in one type key. -/
  typeBytes : Nat
  /-- Axes in one shape. -/
  rank : Nat
  /-- Prefix sums the maps enclosing one position keep at once. -/
  prefixSums : Nat
  /-- Frames conversion holds open at once: the regions it has entered and not
  finished, both arms of a case among them, and a closure's body at each
  application. -/
  frames : Nat
  /-- Data folds and chains, open inside one another's steps: one frame each,
  less the program's own. -/
  walks : Nat
  /-- Distinct atoms one program names. -/
  atoms : Nat
  literalLanes : Nat
  literalBytes : Nat
  literalNodes : Nat
  literalDepth : Nat
  literalOperations : Nat
  contextPeak : Nat
  scratchPeak : Nat
  enginePeak : Nat
  exhaustion : Option Exhaustion
  /-- Sorts in one data declaration. -/
  dataSorts : Nat
  /-- Children of one data constructor. -/
  dataChildren : Nat
  dataConstructors : Nat
  dataDeclarations : Nat
  /-- Words in one data arena. -/
  dataArenaWords : Nat
  closureFrameBytes : Nat
  closureHeapBytes : Nat
  uncarried : Option Uncarried
  deriving Repr

def capacity : IO Capacity := do
  let (words, region, segment, key) ← capacityFields
  let field (name : String) : IO Nat := match words.find? (·.1 == name) with
    | some (_, value) => pure value.toNat
    | none => throw (IO.userError s!"the church shim answered no capacity word named {name}")
  let exhausted : Exhaustion :=
    { region,
      segment,
      limit := (← field "exhausted_limit"),
      inUse := (← field "exhausted_in_use"),
      request := (← field "exhausted_request"),
      moduleBytes := (← field "exhausted_module") }
  let uncarried : Uncarried :=
    { key, bytes := (← field "uncarried_key_bytes"), start := (← field "uncarried_start"),
      stop := (← field "uncarried_end") }
  return {
    programs := (← field "programs"), live := (← field "live"),
    contextBytes := (← field "context_bytes"), scratchBytes := (← field "scratch_bytes"),
    engineBytes := (← field "engine_bytes"), mappedBytes := (← field "mapped_bytes"),
    moduleBytes := (← field "module_bytes"), answerBytes := (← field "answer_bytes"),
    lanes := (← field "lanes"),
    nestingDepth := (← field "nesting_depth"), loopLanes := (← field "loop_lanes"),
    typeNodes := (← field "type_nodes"), typeBytes := (← field "type_bytes"),
    rank := (← field "rank"), prefixSums := (← field "prefix_sums"),
    frames := (← field "frames"), walks := (← field "walks"), atoms := (← field "atoms"),
    literalLanes := (← field "literal_lanes"), literalBytes := (← field "literal_bytes"),
    literalNodes := (← field "literal_nodes"), literalDepth := (← field "literal_depth"),
    literalOperations := (← field "literal_operations"),
    contextPeak := (← field "context_peak"), scratchPeak := (← field "scratch_peak"),
    enginePeak := (← field "engine_peak"),
    exhaustion := if region.isEmpty then none else some exhausted,
    dataSorts := (← field "data_sorts"), dataChildren := (← field "data_children"),
    dataConstructors := (← field "data_constructors"),
    dataDeclarations := (← field "data_declarations"),
    dataArenaWords := (← field "data_arena_words"),
    closureFrameBytes := (← field "closure_frame_bytes"),
    closureHeapBytes := (← field "closure_heap_bytes"),
    uncarried := if key.isEmpty then none else some uncarried }

end ChurchRuntime

namespace ChurchRuntime

/-- How a program is compiled. `automatic` takes the route measured cheaper
on the backend: words on the CPU, lanes on an array backend;
`deterministicFragment` asks for an Accy fragment; `lanes` asks for lanes on
any backend, the CPU included, and refuses a program that does not admit
them. -/
inductive CompileRoute where
  | automatic
  | deterministicFragment
  | lanes
  deriving Repr, DecidableEq

inductive CompileBackend where
  | cpu
  | cuda (deviceOrdinal : Int32)
  | metal
  deriving Repr, DecidableEq

inductive CompilePrecision where
  | default
  | f64
  | f32
  deriving Repr, DecidableEq

def CompileRoute.tag : CompileRoute → UInt32
  | .automatic => 0
  | .deterministicFragment => 1
  | .lanes => 3

def CompileBackend.fields : CompileBackend → UInt32 × Int32
  | .cpu => (0, 0)
  | .cuda ordinal => (1, ordinal)
  | .metal => (2, 0)

def CompilePrecision.tag : CompilePrecision → UInt32
  | .default => 0
  | .f64 => 1
  | .f32 => 2

end ChurchRuntime

namespace ChurchRuntime

@[extern "reppl_church_lean_compile_route"]
private opaque compileRouteFields (route backend : UInt32) (deviceOrdinal : Int32)
    (module : @& ByteArray) (argument answer : @& String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ProgramHandle)

def compileRouteHandle (route : CompileRoute) (backend : CompileBackend) (bytes : ByteArray)
    (argument answer : String) (budget : UInt64) : IO (Except Refusal ProgramHandle) := do
  let (tag, ordinal) := backend.fields
  compiledOfFields (← compileRouteFields route.tag tag ordinal bytes argument answer budget)

@[extern "reppl_church_lean_compile_profile"]
private opaque compileProfileFields (route backend : UInt32) (deviceOrdinal : Int32)
    (precision heldFlag statefulFlag : UInt32) (module : @& ByteArray)
    (argument answer : @& String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ProgramHandle)

def compileProfileHandle (route : CompileRoute) (backend : CompileBackend)
    (precision : CompilePrecision := .default) (held stateful : Bool := false)
    (bytes : ByteArray) (argument answer : String) (budget : UInt64) :
    IO (Except Refusal ProgramHandle) := do
  let (tag, ordinal) := backend.fields
  let heldFlag : UInt32 := if held then 1 else 0
  let statefulFlag : UInt32 := if stateful then 1 else 0
  compiledOfFields
    (← compileProfileFields route.tag tag ordinal precision.tag heldFlag statefulFlag bytes argument
      answer budget)

@[extern "reppl_church_lean_compile_holding"]
private opaque compileHoldingFields (module : @& ByteArray) (argument answer : @& String)
    (budget : UInt64) : IO (Except ((Array UInt64 × Array ByteArray) × String) ProgramHandle)

/-- Compile a module whose argument is a pair with its first part held. The
keys are the module's own. The program is converted word by word and runs on
the CPU backend, reads the held part from words `holdHandle` binds, and takes
the pair's second part as each call's argument. A call before the bind is
refused as `Outcome.heldMismatch`. -/
def compileHoldingHandle (module : ByteArray) (argument answer : String) (budget : UInt64) :
    IO (Except Refusal ProgramHandle) := do
  compiledOfFields (← compileHoldingFields module argument answer budget)

/-- Bind the words of the part a program holds. They are admitted once, as a
call admits an argument, and the runtime keeps its own copy until the program
is released. A second bind, and one on a program that holds no part, are
refused as `Outcome.heldMismatch`. -/
@[extern "reppl_church_lean_hold"]
opaque holdHandle (program : @& ProgramHandle) (words : @& ByteArray) : IO Unit

@[extern "reppl_church_lean_rebind_state"]
opaque rebindStateHandle (program : @& ProgramHandle) (words : @& ByteArray) : IO Unit

@[extern "reppl_church_lean_read_state"]
opaque readStateHandle (program : @& ProgramHandle) (wordsCapacity : UInt64) : IO ByteArray

@[extern "reppl_church_lean_state_slot_count"]
opaque stateSlotCountHandle (program : @& ProgramHandle) : IO UInt64

@[extern "reppl_church_lean_state_slot_words"]
opaque stateSlotWordsHandle (program : @& ProgramHandle) (slotIndex : UInt64) : IO UInt64

@[extern "reppl_church_lean_rebind_state_slot"]
opaque rebindStateSlotHandle (program : @& ProgramHandle) (slotIndex : UInt64)
    (words : @& ByteArray) : IO Unit

@[extern "reppl_church_lean_read_state_slot"]
opaque readStateSlotHandle (program : @& ProgramHandle) (slotIndex wordsCapacity : UInt64) :
    IO ByteArray

def compileForBackendHandle (bytes : ByteArray) (argument answer : String) (budget : UInt64)
    (backend : UInt32) (deviceOrdinal : Int32) : IO (Except Refusal ProgramHandle) := do
  compiledOfFields (← compileRouteFields 0 backend deviceOrdinal bytes argument answer budget)

end ChurchRuntime

namespace ChurchRuntime

private abbrev RecordedFields :=
  UInt32 × ByteArray × ByteArray × Option ByteArray × (Array UInt64 × Array ByteArray)

@[extern "reppl_church_lean_call_recording"]
private opaque callRecordingFields (program : @& ProgramHandle) (arguments : @& ByteArray)
    (answer workspace : ByteArray) : IO RecordedFields

@[extern "reppl_church_lean_call_chain_recording"]
private opaque callChainRecordingFields (program : @& ProgramHandle) (arguments : @& ByteArray)
    (answer workspace chain : ByteArray) : IO RecordedFields

@[extern "reppl_church_lean_call_data_recording"]
private opaque callDataRecordingFields (program : @& ProgramHandle) (arguments segment : @& ByteArray)
    (answer workspace : ByteArray) : IO RecordedFields

@[extern "reppl_church_lean_call_chain_data_recording"]
private opaque callChainDataRecordingFields (program : @& ProgramHandle) (arguments segment : @& ByteArray)
    (answer workspace chain : ByteArray) : IO RecordedFields

/-- The raw artifact record for `Church.ArtifactInfo.decode`. -/
@[extern "reppl_church_lean_artifact_info"]
opaque artifactInfoFields (program : @& ProgramHandle) : IO (Array UInt64 × Array ByteArray)

@[extern "reppl_church_lean_random_profile"]
private opaque randomProfileField (program : @& ProgramHandle) : IO UInt32

structure RecordedCall where
  code : UInt32
  answer : ByteArray
  workspace : ByteArray
  chain : Option ByteArray
  rawRecord : Array UInt64 × Array ByteArray
  record : Except String ChurchFailure.InvocationRecord

private def recordedCall (fields : RecordedFields) : RecordedCall :=
  let (code, answer, workspace, chain, words, blobs) := fields
  { code,
    answer,
    workspace,
    chain,
    rawRecord := (words, blobs),
    record := ChurchFailure.InvocationRecord.decode words blobs }

def callRecordingHandle (program : ProgramHandle) (arguments answer workspace : ByteArray) :
    IO RecordedCall := do
  return recordedCall (← callRecordingFields program arguments answer workspace)

def callChainRecordingHandle (program : ProgramHandle)
    (arguments answer workspace chain : ByteArray) : IO RecordedCall := do
  return recordedCall (← callChainRecordingFields program arguments answer workspace chain)

def callDataRecordingHandle (program : ProgramHandle)
    (arguments segment answer workspace : ByteArray) : IO RecordedCall := do
  return recordedCall (← callDataRecordingFields program arguments segment answer workspace)

def callChainDataRecordingHandle (program : ProgramHandle)
    (arguments segment answer workspace chain : ByteArray) : IO RecordedCall := do
  return recordedCall (← callChainDataRecordingFields program arguments segment answer workspace chain)

/-- Inspect the compiled program's random-number protocol: source-reached
xoshiro draws, one Philox model key per invocation, or deterministic execution
with no random draws.

**Obligations.** Reports the loaded native artifact's actual RNG protocol
without making any semantic probability-law claim.

**Surface spelling.** `let profile ← ChurchRuntime.randomProfileHandle prog.handle`. -/
def randomProfileHandle (program : ProgramHandle) : IO ChurchFailure.RandomProfile := do
  match ChurchFailure.RandomProfile.ofTag (← randomProfileField program) with
  | .ok profile => return profile
  | .error reason => throw (IO.userError reason)

end ChurchRuntime
