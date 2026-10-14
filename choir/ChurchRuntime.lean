/-! The boundary between RePPL and Choir.

Bytes, words, and program handles cross. The native side holds no Lean object
outside `ffi/church.c`, and Lean holds a compiled program only as an opaque
handle. This module is outside `RePPL.Axioms` and outside the public
projection on purpose: it is the only place in the tree whose meaning depends
on code the Lean kernel does not see.

Every entry is `IO`, and a refusal from the native side arrives as an `IO`
error naming the step that refused rather than the symptom. The typed layer
over these entries is `Church.Native`.
-/

set_option autoImplicit false

namespace RePPL.Church

/-- Hand a serialized Choir module to the native side, and read back the
container Choir's own encoder produces from what its reader built.

This is the round trip the Lean writer is checked against. Equality with the
input is a byte-for-byte statement that both sides agree about the container.
It is the only check that catches a permuted string, type, or attribute table:
such a container decodes without error into a different program of the same
length, so no structural comparison and no length check separates them. -/
@[extern "reppl_church_round_trip"]
opaque roundTrip (module : @& ByteArray) : IO ByteArray

private opaque ProgramHandlePointed : NonemptyType

/-- The native side's handle to one compiled program. The program is released
when the last reference to its handle drops, so no Lean code releases it and
no call outlives it. -/
def ProgramHandle : Type := ProgramHandlePointed.type

instance : Nonempty ProgramHandle := ProgramHandlePointed.property

/-- Read a serialized Choir module, check that its argument and answer have
these type keys, carry it to the core dialects, and generate machine code for
it.

Compiling is separate from calling because a program is compiled once and
called many times. Everything that costs a parse happens here. `budget` bounds
the bytes of the program's argument, its answer, and the workspace its tensors
need; a program over it is refused at compile time, never at a call. -/
@[extern "reppl_church_lean_compile"]
opaque compileHandle (module : @& ByteArray) (argument answer : @& String) (budget : UInt64) :
    IO ProgramHandle

/-- Frozen call-time storage and optional policy metadata. Policy may be absent;
present zero values remain distinct. Metadata alone admits no list program. -/
structure Needs where
  answerLanes : UInt64
  workspaceBytes : UInt64
  listCapacity : Option UInt64
  listInputBound : Option UInt64
  deriving Repr, BEq

/-- What a compiled program needs of every call: its answer's lanes and its
workspace's bytes. Both are fixed when it compiles. -/
@[extern "reppl_church_lean_needs"]
opaque needsHandle (program : @& ProgramHandle) : IO Needs

/-- A zeroed workspace of exactly the bytes a compiled program needs. -/
@[extern "reppl_church_lean_workspace"]
opaque workspaceHandle (program : @& ProgramHandle) : IO ByteArray

/-- Call a compiled program once. Its argument, its answer, and its workspace
are 64-bit words, eight little-endian bytes per lane. The answer is sized from
the program's needs. The workspace is taken at its size, and one smaller than
the program needs is refused as `Outcome.workspaceTooSmall`. Each is written in
place when the caller holds its only reference, and both come back so a caller
can pass them again. -/
@[extern "reppl_church_lean_call"]
opaque callHandle (program : @& ProgramHandle) (arguments : @& ByteArray)
    (answer workspace : ByteArray) : IO (ByteArray × ByteArray)

/-- Start the generator again from `seed`.

A compiled program is unaffected: the draws change and the code does not, so
a run is reproduced by seeding rather than by compiling again. -/
@[extern "reppl_church_lean_reseed"]
opaque reseed (seed : UInt64) : IO Unit

/-- What a compile checks its program against. The native side reads a
constructor by its position. -/
inductive Check where
  /-- Nothing: a program compiles once. -/
  | off
  /-- The program, compiled again with hoisting off. -/
  | hoisting
  /-- The program, compiled again with every value in its frame slot. -/
  | allocation
  deriving DecidableEq, Repr, Inhabited

/-- Set what later compiles check against, and answer what they checked
against before, as `IO.setStdout` does. Under a check each program is compiled
both ways, and each call runs both from one generator state and is refused as
`Outcome.hoistingChanged` or `Outcome.allocationChanged` unless their answers
and draws agree bit for bit. A compile refused one way and not the other, or
refused differently, is refused the same way. A program keeps the check it was
compiled under. Each release reports both ways' costs, and where Choir placed
the program's values, to standard error. Only tests turn a check on. -/
@[extern "reppl_church_lean_check"]
opaque setCheck (mode : Check) : IO Check

@[extern "reppl_church_lean_capacity"]
private opaque capacityFields : IO (Array UInt64 × String)

/-! The native side's refusal codes that a caller may want to tell apart. Each
arrives as `IO.Error.otherError code message`. -/

namespace Outcome
/-- An argument's words are not the program's argument type. -/
def argumentTypeMismatch : UInt32 := 16
/-- A program has more operations than `Capacity.sourceOperations`. -/
def sourceOperationsExceeded : UInt32 := 21
/-- Conversion takes more steps than `Capacity.conversionSteps`. -/
def conversionStepsExceeded : UInt32 := 22
/-- Regions, or applications, branches, and attempts, nest deeper than
`Capacity.nestingDepth`. -/
def nestingDepthExceeded : UInt32 := 23
/-- Conversion binds more values than `Capacity.bindings`. -/
def bindingsExceeded : UInt32 := 24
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
/-- Under the allocation check, a call answered or drew differently with every
value in its frame slot, or a compile refused differently. -/
def allocationChanged : UInt32 := 41
/-- The module names no list capacity, or takes an argument and names no input
bound. -/
def listPolicyMissing : UInt32 := 43
/-- The module's list capacity or input bound is not one natural number. -/
def listPolicyMalformed : UInt32 := 44
/-- The list capacity is past what one record can hold. -/
def listCapacityLimitExceeded : UInt32 := 45
/-- The input bound is past the list capacity. -/
def listInputBoundExceeded : UInt32 := 46
/-- A list's element is a type no record carries. -/
def listElementNotCarried : UInt32 := 47
/-- A list the program builds may grow past the capacity. -/
def listBoundExceeded : UInt32 := 48
/-- Two values that meet at one position do not hold lists in one shape. -/
def listSummaryMismatch : UInt32 := 49
/-- A list crosses an operation that carries none. -/
def listTransferNotSupported : UInt32 := 50
/-- The list check needs more bindings, layouts, paths, or summaries than the
native side holds. -/
def listCheckerCapacityExceeded : UInt32 := 51
/-- The list check took more steps than the native side allows. -/
def listWorkBudgetExceeded : UInt32 := 52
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
/-- Choir's target refused a function past a bound it declares. The capacity's
`target` region names the architecture, the bound, and its figures. -/
def targetBoundExceeded : UInt32 := 59
end Outcome

/-- The regions of the native side, by `runtime.Region`'s order. The first
four count bytes. `shape` counts axes, each region after it up to `target`
counts what its bound in `Capacity` counts, and `target` counts what the
bound its segment names counts. -/
def regions : List String :=
  ["context", "scratch", "engine", "workspace", "shape", "operations", "nesting", "lanes",
    "loop_lanes", "type_nodes", "type_key", "steps", "bindings", "prefix_sums", "frames", "atoms",
    "literal_lanes", "literal_bytes", "literal_nodes", "literal_depth", "literal_operations",
    "target"]

/-- The last request a region of the native side could not fit. -/
structure Exhaustion where
  /-- One of `regions`. A memory region's limit, use, and request count bytes.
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

/-- Every limit the native side spends, every bound a module must fit, what it
has used, and the last request that did not fit. The fields from `programs` to
`atoms` are the runtime's `Limits`, field for field. -/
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
  /-- Operations in one program, each region's yield included. -/
  sourceOperations : Nat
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
  /-- Conversion steps. -/
  conversionSteps : Nat
  /-- Values conversion binds. -/
  bindings : Nat
  /-- Prefix sums the maps enclosing one position keep at once. -/
  prefixSums : Nat
  /-- Frames conversion holds open at once: the regions it has entered and not
  finished, both arms of a case among them, and a closure's body at each
  application. -/
  frames : Nat
  /-- Distinct atoms one program names. -/
  atoms : Nat
  /-- Summary nodes the list check holds for one compile. -/
  listSummaries : Nat
  /-- Values the list check binds. -/
  listBindings : Nat
  /-- Distinct list-bearing types the list check lays out. -/
  listLayouts : Nat
  /-- Selections in one path the list check reports. -/
  listPaths : Nat
  /-- Steps the list check takes, whatever list capacity a module declares. -/
  listWork : Nat
  /-- Values a program binds, each given a coordinate by the list check. -/
  listValues : Nat
  /-- The bytes the list check declares for those six, with the checker and
  its plan. -/
  listBytes : Nat
  literalLanes : Nat
  literalBytes : Nat
  literalNodes : Nat
  literalDepth : Nat
  literalOperations : Nat
  contextPeak : Nat
  scratchPeak : Nat
  enginePeak : Nat
  exhaustion : Option Exhaustion
  deriving Repr

/-- The words the shim answers the capacity as. -/
def capacityWords : Nat := 40

def capacity : IO Capacity := do
  let (words, segment) ← capacityFields
  unless words.size == capacityWords do
    throw (IO.userError s!"the church shim answered {words.size} capacity words, not {capacityWords}")
  let field (index : Nat) : Nat := (words[index]?.getD 0).toNat
  let region? : Option String := match field 30 with
    | 0 => none
    | index => regions[index - 1]?
  return {
    programs := field 0, live := field 1, contextBytes := field 2, scratchBytes := field 3,
    engineBytes := field 4, mappedBytes := field 5, moduleBytes := field 6,
    answerBytes := field 7, lanes := field 8, sourceOperations := field 9,
    nestingDepth := field 10, loopLanes := field 11, typeNodes := field 12,
    typeBytes := field 13, rank := field 14, conversionSteps := field 15, bindings := field 16,
    prefixSums := field 17, frames := field 18, atoms := field 19, listSummaries := field 20,
    listBindings := field 21, listLayouts := field 22, listPaths := field 23,
    listWork := field 24, listValues := field 25, listBytes := field 26,
    literalLanes := field 35,
    literalBytes := field 36,
    literalNodes := field 37,
    literalDepth := field 38,
    literalOperations := field 39,
    contextPeak := field 27, scratchPeak := field 28, enginePeak := field 29,
    exhaustion := region?.map fun region =>
      { region, segment, limit := field 31, inUse := field 32, request := field 33,
        moduleBytes := field 34 } }

end RePPL.Church
