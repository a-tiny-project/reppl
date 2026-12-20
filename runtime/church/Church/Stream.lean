module

public import Church.Sampler

public section

set_option autoImplicit false

namespace Church.Stream

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits

abbrev Byte : Ty := .index [256]
abbrev Entry : Ty := .product .nat .nat
abbrev Maybe (t : Ty) : Ty := .sum .unit t
abbrev Edit : Ty := Maybe (.product .nat (Maybe .nat))

@[expose, reducible] def batch : Option Nat → Ty → Ty
  | none, t => t
  | some n, t => .tensor [n] t

structure Policy where
  attempts : Loops := 0
  exhausts : Bool := false
  data : Option DataPolicy := none
  budget : UInt64 := Native.defaultWorkspaceBudget

inductive Pipe : Ty → Ty → Type where
  | id {a} : Pipe a a
  | next {a b c} (first : Pipe a b) (second : Pipe b c) : Pipe a c
  | kernel {a b} (code : [a] ⊢ Prob b) (policy : Policy := {}) : Pipe a b
  | lookup {a} (table : Nat) (n : Option Nat := none) :
      Pipe (.product a (batch n .nat)) (.product a (batch n (Maybe .nat)))
  | lookupD {a} (table : Nat) (n : Option Nat := none) :
      Pipe (.product a (batch n .nat)) (.product a (batch n .nat))
  | range {a} (table n : Nat) : Pipe (.product a .nat) (.product a (.tensor [n] .nat))
  | edit {a} (table : Nat) (n : Option Nat := none) : Pipe (.product a (batch n Edit)) a
  | summary {a} (table : Nat) (suffixBits : Nat := 64) : Pipe (.product a .nat) (.product a Entry)
  | select {a} (table : Nat) (suffixBits : Nat := 64) :
      Pipe (.product a Entry) (.product a (Maybe Entry))
  | before {a} (table : Nat) (suffixBits : Nat := 64) : Pipe (.product a .nat) (.product a Entry)
  | missing {a} (table : Nat) (suffixBits : Nat := 64) :
      Pipe (.product a Entry) (.product a (Maybe .nat))
  | gather {a} (first n : Nat) : Pipe (.product a (.tensor [n] (.index [n]))) a

scoped infixl:55 " ▷ " => Pipe.next

private structure Plan where
  handles : Array ChurchRuntime.ProgramHandle := #[]
  bytes : ByteArray := .empty

private def Plan.add (p : Plan) (op : UInt64) (table size : Nat) : IO Plan := do
  unless table < 2^63 && size < 2^63 do
    throw (IO.userError "stream parameter exceeds native addressing")
  let bytes := Ty.pushWord (Ty.pushWord p.bytes op) table.toUInt64
  return { p with bytes := Ty.pushWord bytes size.toUInt64 }

private def checkLanes (ty : Ty) : IO Unit := do
  IO.ofExcept ty.codable
  if ty.holdsAtom then throw (IO.userError "a stream boundary needs a stable atom dictionary")

private def lower {a b : Ty} : Pipe a b → Plan → IO Plan
  | .id, plan => return plan
  | .next first second, plan => do lower second (← lower first plan)
  | @Pipe.kernel arg result code policy, plan => do
    checkLanes arg
    checkLanes result
    let program ← Sampler.compileOpen code policy.attempts
      ⟨arg, Sampler.answerTy policy.exhausts result⟩ policy.budget policy.data
    let next ← plan.add 0 plan.handles.size (if policy.exhausts then 1 else 0)
    return { next with handles := next.handles.push program.handle }
  | .lookup table n, plan => plan.add 1 table (n.getD 1)
  | .lookupD table n, plan => plan.add 2 table (n.getD 1)
  | .edit table n, plan => plan.add 3 table (n.getD 1)
  | .summary table bits, plan => plan.add 4 table bits
  | .select table bits, plan => plan.add 5 table bits
  | .gather table n, plan => plan.add 6 table n
  | .before table bits, plan => plan.add 7 table bits
  | .missing table bits, plan => plan.add 8 table bits
  | .range table n, plan => plan.add 9 table n

structure Machine (state result : Ty) where
  initial : state.Native
  step : Pipe (.product state Byte) state
  query : Pipe state result

structure Program (state result : Ty) where
  private mk ::
  private handles : Array ChurchRuntime.ProgramHandle
  private plan : ByteArray

structure Workspace (state result : Ty) where
  private mk ::
  private program : Program state result
  private workspace : ChurchRuntime.Workspace

structure Stats where
  processed : UInt64
  used : UInt64
  capacity : UInt64
  collections : UInt64
  deriving Repr, BEq

structure ByteSlice where
  bytes : ByteArray
  start : Nat
  stop : Nat

def ByteSlice.all (bytes : ByteArray) : ByteSlice := ⟨bytes, 0, bytes.size⟩

def ByteSlice.size (input : ByteSlice) : Nat := input.stop - input.start

structure Rows (ty : Ty) where
  private mk ::
  size : Nat
  bytes : ByteArray

variable {s t : Ty}

def Rows.get (rows : Rows t) (i : Nat) : Except String t.Native := do
  unless i < rows.size do throw "stream row index out of bounds"
  return (← t.decodeAt .empty rows.bytes (8 * i * t.lanes)).1

def compile (step : Pipe (.product s Byte) s) (query : Pipe s t) : IO (Program s t) := do
  checkLanes s
  checkLanes t
  let steps ← lower step {}
  let full ← lower query steps
  return ⟨full.handles, Ty.pushWord .empty (steps.bytes.size / 24).toUInt64 ++ full.bytes⟩

def Program.init (program : Program s t) (initial : s.Native) (seed : UInt64)
    (words : Nat := 0) : IO (Workspace s t) := do
  unless words < 2^60 do throw (IO.userError "stream arena exceeds native addressing")
  let lanes ← IO.ofExcept (s.encode initial)
  let chain ← ChurchRuntime.seedChainBytes seed 0
  return ⟨program, ← ChurchRuntime.openStream program.handles program.plan lanes.bytes chain
    words.toUInt64⟩

def Machine.init (machine : Machine s t) (seed : UInt64) (words : Nat := 0) :
    IO (Workspace s t) := do
  let program ← compile machine.step machine.query
  program.init machine.initial seed words

namespace Workspace

def snapshot (ws : Workspace s t) : IO (Workspace s t) := do
  return ⟨ws.program, ← ChurchRuntime.snapshotStream ws.workspace⟩

def read (ws : Workspace s t) : IO (s.Native × Stats) := do
  let (state, stats) ← ChurchRuntime.readStream ws.workspace
  let word := Ty.readWord stats
  return (← IO.ofExcept (s.decode state), ⟨word 0, word 8, word 16, word 24⟩)

def query (ws : Workspace s t) : IO t.Native := do
  let bytes ← ChurchRuntime.queryStream ws.workspace ws.program.handles
  IO.ofExcept (t.decode bytes)

def score (ws : Workspace s t) (input : ByteSlice) (skip : Nat := 0) : IO (Rows t) := do
  unless input.start ≤ input.stop && input.stop ≤ input.bytes.size && skip ≤ input.size do
    throw (IO.userError "invalid stream slice or prefix length")
  let out ← ChurchRuntime.feedStream ws.workspace ws.program.handles input.bytes
    input.start.toUInt64 input.stop.toUInt64 skip.toUInt64
  return ⟨input.size - skip, out⟩

def feed (ws : Workspace s t) (input : ByteSlice) : IO Unit := do
  discard <| ws.score input input.size

def step (ws : Workspace s t) (byte : UInt8) : IO Unit :=
  ws.feed (.all (ByteArray.empty.push byte))

end Workspace

end Church.Stream
