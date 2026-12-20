module

public import ChurchRuntime
public import RePPL.Choir.Dialect.Limits

public section

/-! The Church runtime answered by a page.

A Lean that runs inside a web page has no native archive. Its host answers
`hostCall name bytes` by name, and the declarations here answer the runtime's
entries through it, each under the entry's own symbol, so a file that imports
this module compiles a program and draws from it with the code it would run
natively. The host compiles the module's bytes to WebAssembly and keeps the
program; its handle here is the number the host gave it.

An exported declaration owns its arguments, where the entries it answers
borrow some of theirs. The host's interpreter retains an argument the entry
borrows and the answer owns before it passes it.

The entries a sampler reaches when its answer is not declared data are
answered: compile, compile by route, needs, workspace, data workspace, call,
call with declared data, reseed and capacity. Such a sampler may take declared
data arguments and build and fold lists of its own: the host reports the data
arena the module was written with, validates and places each input segment into
the arena inside the workspace the host keeps, and rebases input references. A refused
compile is thrown with the host's reason and carries no refusal record. The
host has one compiler, so a compile by route answers the automatic route on
the CPU and refuses any other route or backend. A workspace is kept by the
host, so the one that crosses here is zeros of the stated size (or empty for
declared-data workspaces whose arena lives in the host). Every other
entry a page can reach from `Church.Sampler` (declared-data answers, chains, held
literals, a captured segment) refuses by name, and `ChurchTests.PageStandIns`
fails the build when one has no declaration here.
No native target imports this module: beside the archive its symbols would be
defined twice.
-/

set_option autoImplicit false

namespace Church.Page

open RePPL.Choir.Dialect

/-- Ask the host that runs this Lean for the answer to `name`. Outside such a
host there is none to ask. -/
@[extern "tiny_host_call"]
opaque hostCall (name : @& String) (input : @& ByteArray) : IO ByteArray

private def pushWord (bytes : ByteArray) (word : UInt64) : ByteArray :=
  bytes
    |>.push word.toUInt8
    |>.push (word >>> 8).toUInt8
    |>.push (word >>> 16).toUInt8
    |>.push (word >>> 24).toUInt8
    |>.push (word >>> 32).toUInt8
    |>.push (word >>> 40).toUInt8
    |>.push (word >>> 48).toUInt8
    |>.push (word >>> 56).toUInt8

private def readWord (bytes : ByteArray) (offset : Nat) : UInt64 :=
  (bytes.get! offset).toUInt64 |||
    (bytes.get! (offset + 1)).toUInt64 <<< 8 |||
    (bytes.get! (offset + 2)).toUInt64 <<< 16 |||
    (bytes.get! (offset + 3)).toUInt64 <<< 24 |||
    (bytes.get! (offset + 4)).toUInt64 <<< 32 |||
    (bytes.get! (offset + 5)).toUInt64 <<< 40 |||
    (bytes.get! (offset + 6)).toUInt64 <<< 48 |||
    (bytes.get! (offset + 7)).toUInt64 <<< 56

private def pushText (bytes : ByteArray) (text : String) : ByteArray :=
  let encoded := text.toUTF8
  let size := encoded.size.toUInt64
  (bytes
    |>.push size.toUInt8
    |>.push (size >>> 8).toUInt8
    |>.push (size >>> 16).toUInt8
    |>.push (size >>> 24).toUInt8) ++ encoded

private unsafe def handleOf (program : ChurchRuntime.ProgramHandle) : UInt64 := unsafeCast program

@[export reppl_church_lean_compile]
unsafe def compile (module : ByteArray) (argument answer : String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ChurchRuntime.ProgramHandle) := do
  let asked := pushWord (pushText (pushText .empty argument) answer) budget ++ module
  let reply ← hostCall "church.compile" asked
  if reply.size == 9 && reply.get! 0 == 0 then
    return .ok (unsafeCast (readWord reply 1))
  let reason := (String.fromUTF8? (reply.extract 1 reply.size)).getD "for a reason that is not text"
  throw (IO.userError s!"the church runtime refused to compile: {reason}")

/-- A compile by route. The page's host has one compiler, which emits WebAssembly
words for the page's own CPU, so this answers the automatic route on the CPU as
`compile` does and refuses every other route and backend by name. That is the
page's lasting answer: running lanes, or a device backend through WebGPU, in a
page is not planned. -/
@[export reppl_church_lean_compile_route]
unsafe def compileRoute (route backend : UInt32) (deviceOrdinal : Int32) (module : ByteArray)
    (argument answer : String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ChurchRuntime.ProgramHandle) := do
  unless route == ChurchRuntime.CompileRoute.automatic.tag do
    throw (IO.userError s!"the church runtime refused to compile: a page compiles by the automatic route only, not route {route}")
  unless (backend, deviceOrdinal) == ChurchRuntime.CompileBackend.cpu.fields do
    throw (IO.userError s!"the church runtime refused to compile: a page compiles for its own CPU only, not backend {backend}")
  compile module argument answer budget

@[export reppl_church_lean_compile_profile]
unsafe def compileProfile (route backend : UInt32) (deviceOrdinal : Int32)
    (precision heldFlag statefulFlag : UInt32) (module : ByteArray)
    (argument answer : String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ChurchRuntime.ProgramHandle) := do
  unless precision == ChurchRuntime.CompilePrecision.default.tag ||
      precision == ChurchRuntime.CompilePrecision.f64.tag do
    throw (IO.userError s!"the church runtime refused to compile: a page compiles f64 programs only, not precision {precision}")
  unless heldFlag == 0 && statefulFlag == 0 do
    throw (IO.userError "the church runtime refused to compile: a page does not run held or stateful programs")
  compileRoute route backend deviceOrdinal module argument answer budget

@[export reppl_church_lean_needs]
unsafe def needs (program : ChurchRuntime.ProgramHandle) : IO ChurchRuntime.Needs := do
  let reply ← hostCall "church.needs" (pushWord .empty (handleOf program))
  unless reply.size == 48 do throw (IO.userError "the host answered needs of another size")
  let stated (offset : Nat) : Option UInt64 :=
    if readWord reply offset == 0 then none else some (readWord reply (offset + 8))
  return { answerLanes := readWord reply 0, workspaceBytes := readWord reply 8,
           dataWords := stated 16, dataInputWords := stated 32 }

@[export reppl_church_lean_workspace]
unsafe def workspace (program : ChurchRuntime.ProgramHandle) : IO ByteArray := do
  let _ := program
  return .empty

private def draw (name : String) (asked workspace : ByteArray) : IO (ByteArray × ByteArray) := do
  let reply ← hostCall name asked
  if reply.size % 8 == 0 then return (reply, workspace)
  if reply.size == 1 then
    match reply.get! 0 with
    | 1 => throw (.otherError ChurchRuntime.Outcome.callRefused
        "Church computation refused this draw: numerical failure")
    | 2 => throw (.otherError ChurchRuntime.Outcome.domainFailure
        "Church computation refused this draw: outside the model domain")
    | _ => pure ()
  throw (IO.userError "the host returned an invalid Church draw")

@[export reppl_church_lean_call]
unsafe def call (program : ChurchRuntime.ProgramHandle) (arguments : ByteArray)
    (answer workspace : ByteArray) : IO (ByteArray × ByteArray) := do
  let _ := answer
  draw "church.call" (pushWord .empty (handleOf program) ++ arguments) workspace

@[export reppl_church_lean_reseed]
def reseed (seed : UInt64) : IO Unit := do
  let _ ← hostCall "church.reseed" (pushWord .empty seed)

private def unanswered {α : Type} (what : String) : IO α :=
  throw (IO.userError s!"the church runtime in a page does not run {what}; it runs samplers whose answer is not declared data, without held literals")

@[export reppl_church_lean_compile_holding]
def compileHolding (module : ByteArray) (argument answer : String) (budget : UInt64) :
    IO (Except ((Array UInt64 × Array ByteArray) × String) ChurchRuntime.ProgramHandle) :=
  let _ := (module, argument, answer, budget)
  unanswered "a program that holds literals"

@[export reppl_church_lean_hold]
def hold (program : ChurchRuntime.ProgramHandle) (words : ByteArray) : IO Unit :=
  let _ := (program, words)
  unanswered "a program that holds literals"

@[export reppl_church_lean_rebind_state]
def rebindState (program : ChurchRuntime.ProgramHandle) (words : ByteArray) : IO Unit :=
  let _ := (program, words)
  unanswered "a stateful program"

@[export reppl_church_lean_read_state]
def readState (program : ChurchRuntime.ProgramHandle) (wordsCapacity : UInt64) : IO ByteArray :=
  let _ := (program, wordsCapacity)
  unanswered "a stateful program"

@[export reppl_church_lean_state_slot_count]
def stateSlotCount (program : ChurchRuntime.ProgramHandle) : IO UInt64 :=
  let _ := program
  unanswered "a stateful program"

@[export reppl_church_lean_state_slot_words]
def stateSlotWords (program : ChurchRuntime.ProgramHandle) (slotIndex : UInt64) : IO UInt64 :=
  let _ := (program, slotIndex)
  unanswered "a stateful program"

@[export reppl_church_lean_rebind_state_slot]
def rebindStateSlot (program : ChurchRuntime.ProgramHandle) (slotIndex : UInt64)
    (words : ByteArray) : IO Unit :=
  let _ := (program, slotIndex, words)
  unanswered "a stateful program"

@[export reppl_church_lean_read_state_slot]
def readStateSlot (program : ChurchRuntime.ProgramHandle) (slotIndex wordsCapacity : UInt64) :
    IO ByteArray :=
  let _ := (program, slotIndex, wordsCapacity)
  unanswered "a stateful program"

@[export reppl_church_lean_data_workspace]
unsafe def dataWorkspace (program : ChurchRuntime.ProgramHandle) (segmentWords : UInt64) : IO ByteArray := do
  let _ := (program, segmentWords)
  return .empty

@[export reppl_church_lean_call_data]
unsafe def callData (program : ChurchRuntime.ProgramHandle) (arguments segment answer workspace : ByteArray) :
    IO (ByteArray × ByteArray) := do
  let _ := answer
  let asked := pushWord (pushWord .empty (handleOf program)) arguments.size.toUInt64 ++ arguments ++ segment
  draw "church.call_data" asked workspace

@[export reppl_church_lean_call_chain_state]
def callChain (program : ChurchRuntime.ProgramHandle) (arguments answer workspace chain : ByteArray) :
    ChurchRuntime.ChainIO (ByteArray × ByteArray × ByteArray) :=
  let _ := (program, arguments, answer, workspace, chain)
  ChurchRuntime.ChainIO.before (unanswered "a call on a chain")

@[export reppl_church_lean_call_chain_data_state]
def callChainData (program : ChurchRuntime.ProgramHandle) (arguments segment answer workspace chain : ByteArray) :
    ChurchRuntime.ChainIO (ByteArray × ByteArray × ByteArray) :=
  let _ := (program, arguments, segment, answer, workspace, chain)
  ChurchRuntime.ChainIO.before (unanswered "a call on a chain given declared data")

@[export reppl_church_lean_capture_segment]
def captureSegment (program : ChurchRuntime.ProgramHandle) (narrowing : ChurchRuntime.Narrowing)
    (answer workspace : ByteArray) : IO (ByteArray × ByteArray) :=
  let _ := (program, narrowing, answer, workspace)
  unanswered "a captured data segment"

/-- The bounds a module must fit are the ones the lowering states, since the
host's compiler is built from the same source. What the host has used is not
reported. -/
@[export reppl_church_lean_capacity]
def capacity : IO (Array (String × UInt64) × String × String × String) := do
  let limits := Limits.executing
  let stated : Array (String × Nat) := #[
    ("lanes", limits.lanes), ("nesting_depth", limits.nestingDepth),
    ("loop_lanes", limits.loopLanes), ("type_nodes", limits.typeNodes),
    ("type_bytes", limits.typeBytes), ("rank", limits.rank), ("atoms", limits.atoms),
    ("literal_lanes", limits.literalLanes), ("literal_bytes", limits.literalBytes),
    ("literal_nodes", limits.literalNodes), ("literal_depth", limits.literalDepth),
    ("literal_operations", limits.literalOperations)]
  let unstated : Array String := #[
    "exhausted_limit", "exhausted_in_use", "exhausted_request", "exhausted_module",
    "uncarried_key_bytes", "uncarried_start", "uncarried_end", "programs", "live",
    "context_bytes", "scratch_bytes", "engine_bytes", "mapped_bytes", "module_bytes",
    "answer_bytes", "prefix_sums", "frames", "walks", "context_peak", "scratch_peak",
    "engine_peak", "data_sorts", "data_children", "data_constructors",
    "data_declarations", "data_arena_words", "closure_frame_bytes", "closure_heap_bytes"]
  return (stated.map (fun (name, value) => (name, value.toUInt64)) ++
    unstated.map fun name => (name, 0), "", "", "")

end Church.Page
