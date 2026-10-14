import ChurchRuntime
import RePPL.Choir.Written

/-! Compiled programs, typed by what they take and answer.

A lowered module has a signature: the Church type of its argument and of its
answer. `compile` gives a `Program` indexed by that signature, and
`Program.call` takes the argument as an ordinary Lean value and answers one:
a scalar, a pair, a sum, an index, or a tensor. No caller reads a lane
position.

One rule lays a type out as 64-bit lanes, the same rule the native side states
in `signature.zig`. `unit` has none. `bool` is one word, zero or one. `nat` is
one word. The four real carriers are one word each, the `Float` bits. A
product is its left lanes, then its right lanes. A sum is a tag word, one for
`inr`, then its left lanes, then its right lanes, and the side it does not hold
is zero words. An index of shape `S` is one word per axis, its coordinate on
that axis. A tensor is its entries' lanes in row-major order, the last axis
fastest. No other type is carried, and its `Native` is `Empty`, so no value of
it can be passed.

An atom is one word, its index in the program's table of atoms
(`RePPL.Choir.Module.atoms`), and a `String` in Lean. A call reads its answer's
atom words through `Atoms`: the program's table, then the atoms its argument
names that the table does not hold, numbered after it in the order the
argument names them. The program can only compare and return those, so the
call means what the source means for any argument.

A tensor crosses as one flat array of words, `Church.Tensor`, never as one Lean
object per entry. Its size is checked when it is built, and the words of a
tensor answer are checked once, whole, when it is read.

A program's tensors live in a workspace outside the native frame. Its exact
size follows from the shapes in the program's types and is fixed at compile,
where a program whose argument, answer, or workspace needs more bytes than the
caller's budget is refused by name. `defaultWorkspaceBudget` is 1 GiB.

A module's signature follows from its shape. An entry region argument `A`
gives `A` to the program's value. Otherwise a value `arrow A B` gives `A` to
`B`. Otherwise the argument is `unit`. A module holding any `church.loop`
answers `sum unit value`: `inl ()` when a loop exhausted and `inr v` when every
loop accepted, the retry's own type. The native side derives the signature
again from the bytes, and `compile` is refused when the two differ.

A module is checked before it is written, and written once
(`RePPL.Choir.Written`). `Written.of` checks it against the bounds the running
runtime reports, and the runtime checks the bytes again when it compiles them.
`compileModule` answers a module that does not compile with a
`Written.Refusal` naming the phase that refused it: its signature, a bound, the
wire, or the runtime. `compileAs` throws the refusal, a bound's or the
runtime's with the runtime's outcome as its code.

A natural crosses as a `UInt64` and a real as a `Float`, the 64-bit words the
compiled program computes with.
-/

set_option autoImplicit false

namespace RePPL.Church

export RePPL.Choir (entries Signature Written ListUse)

open RePPL.Ch

/-- The names atom words stand for, by index. The first `table` are a
program's table of atoms, sorted, and an atom the program names crosses as its
index there. The rest are names a call's argument holds that the table does
not, in the order the argument names them. -/
structure Atoms where
  names : Array String
  /-- How many of `names` are the program's table. -/
  table : Nat
  deriving BEq, Inhabited

namespace Atoms

/-- A program's table, before a call names more. -/
def ofTable (table : Array String) : Atoms := ⟨table, table.size⟩

/-- No names, which is all a value without atoms needs. -/
def empty : Atoms := ofTable #[]

/-- The index `name` crosses as, if the atoms hold it: a binary search of the
table, then a scan of the names after it, which a call's argument named. -/
def index? (atoms : Atoms) (name : String) : Option Nat := Id.run do
  let mut low := 0
  let mut high := atoms.table
  -- Each step halves `high - low`, so the table is searched within its bits.
  for _ in [0 : atoms.table.log2 + 2] do
    if low < high then
      let middle := (low + high) / 2
      let probe := atoms.names[middle]!
      if probe == name then return some middle
      if probe < name then low := middle + 1 else high := middle
  for position in [atoms.table : atoms.names.size] do
    if atoms.names[position]! == name then return some position
  return none

/-- The index `name` crosses as, numbered after every name held when the atoms
do not hold it. -/
def intern (atoms : Atoms) (name : String) : Atoms × Nat :=
  match atoms.index? name with
  | some index => (atoms, index)
  | none => ({ atoms with names := atoms.names.push name }, atoms.names.size)

/-- The name an atom word stands for. -/
def name? (atoms : Atoms) (word : UInt64) : Option String :=
  atoms.names[word.toNat]?

end Atoms

/-- A tensor of shape `s` over elements of type `e`, as the words of its
entries in row-major order. Only this file builds one, and each way checks
that it holds exactly `8 * entries s * e.lanes` bytes. -/
structure Tensor (s : Shape) (e : Ty) where
  private mk ::
  /-- The entries' words, eight little-endian bytes each. -/
  words : ByteArray
  /-- The names its atom words stand for, none for a tensor without atoms. -/
  atoms : Atoms

end RePPL.Church

namespace RePPL.Ch.Ty

/-- The Lean value that crosses for a value of this type. -/
@[reducible] def Native : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .atom => String
  | .nat => UInt64
  | .real | .nnreal | .positive | .unitInterval => Float
  | .index shape => Shape.Index shape
  | .product left right => left.Native × right.Native
  | .sum left right => left.Native ⊕ right.Native
  | .tensor shape element => Church.Tensor shape element
  | .list element => List element.Native
  | _ => Empty

/-- Whether a value of this type has a lane `decode` can refuse: a Boolean, a
tag, a coordinate, an atom, or a list's length. A tensor of other elements is
read without a walk. -/
def checked : Ty → Bool
  | .bool | .atom | .index _ | .sum _ _ | .list _ => true
  | .product left right => left.checked || right.checked
  | .tensor _ element => element.checked
  | _ => false

/-- Whether a value of this type holds an atom, whose word stands for a name
only under the atoms it crossed with. -/
def holdsAtom : Ty → Bool
  | .atom => true
  | .product left right | .sum left right => left.holdsAtom || right.holdsAtom
  | .tensor _ element | .list element => element.holdsAtom
  | _ => false

/-- Whether a list lies anywhere in this type. -/
def holdsList : Ty → Bool
  | .list _ => true
  | .product left right | .sum left right => left.holdsList || right.holdsList
  | .tensor _ element => element.holdsList
  | _ => false

/-- Refuse a type no typed value crosses in under `policy`: a list the policy
does not cover, in the sentence admission gives, and a tensor that holds a
list, whose entries this caller does not read. -/
def codable (policy : Option RePPL.Choir.ListPolicy) : Ty → Except String Unit
  | .tensor _ element =>
    if element.holdsList then throw "a tensor that holds a list crosses as no typed value"
    else pure ()
  | .product left right | .sum left right => do
    codable policy left
    codable policy right
  | .list element => ((Ty.list element).checkLists policy).mapError (·.describe)
  | _ => pure ()

private def pushWord (bytes : ByteArray) (word : UInt64) : ByteArray :=
  bytes.push word.toUInt8 |>.push (word >>> 8).toUInt8 |>.push (word >>> 16).toUInt8
    |>.push (word >>> 24).toUInt8 |>.push (word >>> 32).toUInt8 |>.push (word >>> 40).toUInt8
    |>.push (word >>> 48).toUInt8 |>.push (word >>> 56).toUInt8

private def pushZeros (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | count + 1 => pushZeros (pushWord bytes 0) count

private def readWord (bytes : ByteArray) (offset : Nat) : UInt64 :=
  (bytes.get! offset).toUInt64 ||| (bytes.get! (offset + 1)).toUInt64 <<< 8
    ||| (bytes.get! (offset + 2)).toUInt64 <<< 16 ||| (bytes.get! (offset + 3)).toUInt64 <<< 24
    ||| (bytes.get! (offset + 4)).toUInt64 <<< 32 ||| (bytes.get! (offset + 5)).toUInt64 <<< 40
    ||| (bytes.get! (offset + 6)).toUInt64 <<< 48 ||| (bytes.get! (offset + 7)).toUInt64 <<< 56

/-- Append an index's coordinates, one word per axis. -/
private def encodeIndex : (shape : Shape) → Shape.Index shape → ByteArray → ByteArray
  | [], _, bytes => bytes
  | _ :: rest, coordinates, bytes =>
    encodeIndex rest coordinates.2 (pushWord bytes coordinates.1.val.toUInt64)

/-- Read an index's coordinates at byte `offset`, refusing one at or past its
extent, and the offset after them. -/
private def decodeIndex :
    (shape : Shape) → ByteArray → Nat → Except String (Shape.Index shape × Nat)
  | [], _, offset => pure ((), offset)
  | extent :: rest, bytes, offset =>
    let word := readWord bytes offset
    if bounded : word.toNat < extent then do
      let (coordinates, next) ← decodeIndex rest bytes (offset + 8)
      pure ((⟨word.toNat, bounded⟩, coordinates), next)
    else throw s!"a coordinate lane holds {word} at extent {extent}"

/-- Refuse unless the `count` lanes at byte `offset` are all zero: the side of
a sum it does not hold, or a list's records past its length. -/
private def zeros (bytes : ByteArray) (offset count : Nat) : Except String Unit :=
  match (List.range count).find? (fun lane => readWord bytes (offset + 8 * lane) != 0) with
  | some lane => throw s!"a sum's unheld lane {lane} holds {readWord bytes (offset + 8 * lane)}"
  | none => pure ()

/-- Read a value from the lanes at byte `offset`, its atom words naming
`atoms`, and the offset after them. A Boolean or a tag word other than zero or
one is refused, and so is a coordinate at or past its extent, an atom word that
names none of `atoms`, and a lane of a sum's unheld side that is not zero. A
tensor's entries are each checked when its element has such a lane. The
caller checks that the lanes exist. -/
private def decodeAt (atoms : Church.Atoms) (policy : Option RePPL.Choir.ListPolicy) :
    (t : Ty) → ByteArray → Nat → Except String (t.Native × Nat)
  | .unit, _, offset => pure ((), offset)
  | .bool, bytes, offset => match readWord bytes offset with
    | 0 => pure (false, offset + 8)
    | 1 => pure (true, offset + 8)
    | word => throw s!"a Boolean lane holds {word}"
  | .atom, bytes, offset =>
    let word := readWord bytes offset
    match atoms.name? word with
    | some name => pure (name, offset + 8)
    | none => throw s!"an atom lane holds {word}, past the {atoms.names.size} atoms the call names"
  | .nat, bytes, offset => pure (readWord bytes offset, offset + 8)
  | .real, bytes, offset => pure (Float.ofBits (readWord bytes offset), offset + 8)
  | .nnreal, bytes, offset => pure (Float.ofBits (readWord bytes offset), offset + 8)
  | .positive, bytes, offset => pure (Float.ofBits (readWord bytes offset), offset + 8)
  | .unitInterval, bytes, offset => pure (Float.ofBits (readWord bytes offset), offset + 8)
  | .product left right, bytes, offset => do
    let (first, offset) ← left.decodeAt atoms policy bytes offset
    let (second, offset) ← right.decodeAt atoms policy bytes offset
    pure ((first, second), offset)
  | .sum left right, bytes, offset => match readWord bytes offset with
    | 0 => do
      let (value, next) ← left.decodeAt atoms policy bytes (offset + 8)
      zeros bytes next (right.lanes policy)
      pure (.inl value, next + 8 * right.lanes policy)
    | 1 => do
      zeros bytes (offset + 8) (left.lanes policy)
      let (value, next) ← right.decodeAt atoms policy bytes (offset + 8 + 8 * left.lanes policy)
      pure (.inr value, next)
    | tag => throw s!"a sum's tag lane holds {tag}"
  | .index shape, bytes, offset => decodeIndex shape bytes offset
  | .tensor shape element, bytes, offset => do
    let size := 8 * (Church.entries shape * element.lanes)
    let words := bytes.extract offset (offset + size)
    if element.checked then
      for entry in [0 : Church.entries shape] do
        let _ ← element.decodeAt atoms policy words (8 * element.lanes * entry)
    pure (⟨words, if element.holdsAtom then atoms else .empty⟩, offset + size)
  | .arrow _ _, _, _ => throw "a function has no lanes"
  | .list element, bytes, offset => do
    let some declared := policy | throw "a list has no lanes under no list policy"
    let length := (readWord bytes offset).toNat
    unless length ≤ declared.capacity do
      throw s!"a list's length lane holds {length} at capacity {declared.capacity}"
    let width := 8 * element.lanes
    (zeros bytes (offset + 8 + width * length) ((declared.capacity - length) * element.lanes)
      ).mapError fun _ => s!"a list of length {length} holds a word past its length"
    let values ← (List.range length).mapM fun entry =>
      (·.1) <$> element.decodeAt atoms policy bytes (offset + 8 + width * entry)
    pure (values, offset + 8 + width * declared.capacity)
  | .thunk _ _, _, _ => throw "a thunk has no lanes"

/-- Read a value from exactly its lanes under `policy`, its atom words naming
`atoms`. A list's length past the capacity is refused, and so is a word that
is not zero in a record past its length. -/
def decode (t : Ty) (bytes : ByteArray) (atoms : Church.Atoms := .empty)
    (policy : Option RePPL.Choir.ListPolicy := none) : Except String t.Native := do
  t.codable policy
  unless bytes.size == 8 * t.lanes policy do
    throw s!"{bytes.size} bytes are not the {t.lanes policy} lanes of {RePPL.Choir.typeKey t}"
  let (value, _) ← t.decodeAt atoms policy bytes 0
  pure value

/-- The words of a value being written, and the names its atom words stand
for. -/
structure Words where
  bytes : ByteArray
  atoms : Church.Atoms

/-- Append a value's lanes, numbering each atom it names that `out.atoms` does
not hold after them. A tensor of atoms is written entry by entry, since its
words stand for its own names. A list is its length, its elements, and zeros
to its capacity. `encode` checks first what this assumes: every list has a
policy and fits it. -/
private def emit (policy : Option RePPL.Choir.ListPolicy) :
    (t : Ty) → t.Native → Words → Words
  | .unit, _, out => out
  | .bool, value, out => { out with bytes := pushWord out.bytes (if value then 1 else 0) }
  | .atom, name, out =>
    let (atoms, word) := out.atoms.intern name
    { bytes := pushWord out.bytes word.toUInt64, atoms }
  | .nat, value, out => { out with bytes := pushWord out.bytes value }
  | .real, value, out => { out with bytes := pushWord out.bytes (Float.toBits value) }
  | .nnreal, value, out => { out with bytes := pushWord out.bytes (Float.toBits value) }
  | .positive, value, out => { out with bytes := pushWord out.bytes (Float.toBits value) }
  | .unitInterval, value, out => { out with bytes := pushWord out.bytes (Float.toBits value) }
  | .product left right, (first, second), out =>
    right.emit policy second (left.emit policy first out)
  | .sum left right, .inl value, out =>
    let out := left.emit policy value { out with bytes := pushWord out.bytes 0 }
    { out with bytes := pushZeros out.bytes (right.lanes policy) }
  | .sum left right, .inr value, out =>
    right.emit policy value
      { out with bytes := pushZeros (pushWord out.bytes 1) (left.lanes policy) }
  | .index shape, value, out => { out with bytes := encodeIndex shape value out.bytes }
  | .tensor shape element, value, out =>
    if element.holdsAtom then
      -- Every entry decodes: a tensor's words were checked when it was built.
      (List.range (Church.entries shape)).foldl (init := out) fun out entry =>
        match element.decodeAt value.atoms policy value.words (8 * element.lanes * entry) with
        | .ok (item, _) => element.emit policy item out
        | .error _ => out
    else { out with bytes := out.bytes ++ value.words }
  | .arrow _ _, value, _ => nomatch value
  | .list element, values, out =>
    match policy with
    | none => out
    | some declared =>
      let out := (values.take declared.capacity).foldl
        (fun out value => element.emit policy value out)
        { out with bytes := pushWord out.bytes values.length.toUInt64 }
      { out with
        bytes := pushZeros out.bytes ((declared.capacity - values.length) * element.lanes) }
  | .thunk _ _, value, _ => nomatch value

/-- Refuse a value that holds a list longer than the policy's capacity or its
input bound, at any depth of a product or a sum. -/
private def fits (declared : RePPL.Choir.ListPolicy) : (t : Ty) → t.Native → Except String Unit
  | .product left right, (first, second) => do
    fits declared left first
    fits declared right second
  | .sum left _, .inl value => fits declared left value
  | .sum _ right, .inr value => fits declared right value
  | .list _, values => do
    unless values.length ≤ declared.capacity do
      throw s!"a list of {values.length} is past the list capacity {declared.capacity}"
    if let some bound := declared.inputBound then
      unless values.length ≤ bound do
        throw s!"a list of {values.length} is past the list input bound {bound}"
  | _, _ => pure ()

/-- A value's lanes under `policy`, its atoms numbered after those `atoms`
holds. Refused before a byte is reserved: a type `codable` refuses, a record
past signed native addressing, and a list past the capacity or input bound. -/
def encode (t : Ty) (value : t.Native) (atoms : Church.Atoms := .empty)
    (policy : Option RePPL.Choir.ListPolicy := none) : Except String Words := do
  t.codable policy
  let bytes ← t.bufferBytes policy (2 ^ 63)
  if let some declared := policy then fits declared t value
  pure (t.emit policy value ⟨ByteArray.emptyWithCapacity bytes, atoms⟩)

/-- A list-free value's lanes, its atoms numbered in the order it names them:
the lanes for a program that names no atom. `Program.call` writes an argument
under its program's table and list policy. -/
def toBytes (t : Ty) (value : t.Native) (_ : t.holdsList = false := by decide) : ByteArray :=
  (t.emit none value ⟨ByteArray.emptyWithCapacity (8 * t.lanes), .empty⟩).bytes

end RePPL.Ch.Ty

namespace RePPL.Church

open RePPL.Ch RePPL.Choir

namespace Tensor

/-- An index's entry, counted in row-major order. -/
def position : (shape : Shape) → Shape.Index shape → Nat
  | [], _ => 0
  | _ :: rest, index => index.1.val * entries rest + position rest index.2

/-- The entry at an index. The default is never answered: every tensor's words
were checked when it was built. -/
def get {s : Shape} {e : Ty} [Inhabited e.Native] (tensor : Tensor s e) (index : Shape.Index s) :
    e.Native :=
  match e.decodeAt tensor.atoms none tensor.words (8 * e.lanes * position s index) with
  | .ok (value, _) => value
  | .error _ => default

/-- The words of `ofFn`. An element that holds a list writes none. -/
private def fill {s : Shape} {e : Ty} (entry : Shape.Index s → e.Native) : Tensor s e :=
  let out := (Shape.enumerate s).foldl (fun out index => e.emit none (entry index) out)
    ⟨ByteArray.emptyWithCapacity (8 * (entries s * e.lanes)), .empty⟩
  ⟨out.bytes, out.atoms⟩

/-- The tensor whose entry at each index is `entry` there, its atoms numbered
in the order its entries name them. Its element holds no list. -/
def ofFn {s : Shape} {e : Ty} (entry : Shape.Index s → e.Native)
    (_ : e.holdsList = false := by decide) : Tensor s e :=
  fill entry

/-- A tensor's entries written again, its atoms numbered in the order its
entries name them, so two tensors of the same entries write the same words. -/
private def renumbered {s : Shape} {e : Ty} (tensor : Tensor s e) : Ty.Words :=
  (Ty.tensor s e).emit none tensor ⟨ByteArray.emptyWithCapacity tensor.words.size, .empty⟩

/-- Two tensors are equal when their entries are: their words bit for bit,
and a tensor of atoms its names, each renumbered as its entries name them. -/
instance {s : Shape} {e : Ty} : BEq (Tensor s e) where
  beq left right :=
    if e.holdsAtom then
      let left := renumbered left
      let right := renumbered right
      left.bytes == right.bytes && left.atoms.names == right.atoms.names
    else left.words == right.words

/-- A default tensor encodes a valid default entry at each position. A zero
word could select an empty side of a sum, so zeros alone are not a value. -/
instance {s : Shape} {e : Ty} [Inhabited e.Native] : Inhabited (Tensor s e) :=
  ⟨fill fun _ => default⟩

/-- A tensor as a function of its index. -/
def toFn {s : Shape} {e : Ty} [Inhabited e.Native] (tensor : Tensor s e) :
    Shape.Index s → e.Native :=
  tensor.get

/-- The real tensor whose entries are `values` in row-major order, when there
are exactly `entries s` of them. -/
def ofFloatArray? {s : Shape} (values : FloatArray) : Option (Tensor s .real) :=
  if values.size == entries s then
    some ⟨values.foldl (fun bytes value => Ty.pushWord bytes value.toBits)
      (ByteArray.emptyWithCapacity (8 * values.size)), .empty⟩
  else none

/-- A real tensor's entries in row-major order. -/
def toFloatArray {s : Shape} (tensor : Tensor s .real) : FloatArray := Id.run do
  let mut values := FloatArray.emptyWithCapacity (entries s)
  for entry in [0 : entries s] do
    values := values.push (Float.ofBits (Ty.readWord tensor.words (8 * entry)))
  return values

end Tensor

/-- The bytes a program's argument, answer, and workspace may each take when
its caller names no budget: 1 GiB. A caller may raise it to what the machine
holds. -/
def defaultWorkspaceBudget : UInt64 := (1 : UInt64) <<< 30

/-- A compiled program whose argument and answer are `s`'s. It is released when
the last reference to it drops. -/
structure Program (s : Signature) where
  private mk ::
  handle : ProgramHandle
  /-- The bytes of workspace each call needs, fixed at compile. A program
  without a tensor needs none. -/
  workspaceBytes : Nat
  /-- The names its atom words stand for: its module's table of atoms. -/
  atoms : Atoms
  /-- The list policy the runtime reports it compiled under, or none. Its
  arguments are written and its answers read under this policy. -/
  lists : Option ListPolicy

/-- Compile a written module that the caller states has signature `s`, and
whose table of atoms is `atoms`. The native side derives the signature again
from the bytes and refuses another, and refuses a program whose argument,
answer, or workspace needs more than `budget` bytes. A module that names atoms
compiles through `Written`, which derives its table: under the empty table
here, an answer's atom is refused when it is read. -/
def compileBytes (bytes : ByteArray) (s : Signature) (budget : UInt64 := defaultWorkspaceBudget)
    (atoms : Array String := #[]) : IO (Program s) := do
  let handle ← compileHandle bytes (typeKey s.argument) (typeKey s.answer) budget
  let needs ← needsHandle handle
  return ⟨handle, needs.workspaceBytes.toNat, .ofTable atoms,
    needs.listCapacity.map fun capacity =>
      ⟨capacity.toNat, needs.listInputBound.map (·.toNat)⟩⟩

/-- The bounds a module must fit, as the runtime states them. -/
def Capacity.limits (capacity : Capacity) : Limits where
  sourceOperations := capacity.sourceOperations
  nestingDepth := capacity.nestingDepth
  atoms := capacity.atoms
  lanes := capacity.lanes
  loopLanes := capacity.loopLanes
  typeNodes := capacity.typeNodes
  typeBytes := capacity.typeBytes
  rank := capacity.rank
  literalLanes := capacity.literalLanes
  literalBytes := capacity.literalBytes
  literalNodes := capacity.literalNodes
  literalDepth := capacity.literalDepth
  literalOperations := capacity.literalOperations

/-- The outcome the runtime gives a module past this bound, so a refusal here
and the runtime's own carry the same code. -/
def _root_.RePPL.Choir.Bound.outcome : Bound → UInt32
  | .sourceOperations => Outcome.sourceOperationsExceeded
  | .nestingDepth => Outcome.nestingDepthExceeded
  | .atoms => Outcome.atomsExceeded
  | .lanes => Outcome.valueLanesExceeded
  | .loopLanes => Outcome.loopLanesExceeded
  | .typeNodes => Outcome.typeNodesExceeded
  | .typeBytes => Outcome.typeKeyTooLong
  | .rank => Outcome.rankExceeded
  | .literalLanes => Outcome.literalLanesExceeded
  | .literalBytes => Outcome.literalBytesExceeded
  | .literalNodes => Outcome.literalNodesExceeded
  | .literalDepth => Outcome.literalDepthExceeded
  | .literalOperations => Outcome.literalOperationsExceeded

/-- The outcome the runtime gives a module for the same cause, where it has
one. `missing` has none: the runtime answers a list under no policy as a
mnemonic it does not carry. `unbounded` and `element` are shown against the
runtime's own report (`ChurchTests.Lists`). `capacity` and `inputBound` are
not shown from Lean, whose writer refuses both, and rest on the runtime's
tests. -/
def _root_.RePPL.Choir.ListRefusal.outcome : ListRefusal → Option UInt32
  | .missing => none
  | .unbounded => some Outcome.listPolicyMissing
  | .capacity _ => some Outcome.listCapacityLimitExceeded
  | .inputBound _ _ => some Outcome.listInputBoundExceeded
  | .element _ => some Outcome.listElementNotCarried

/-- The refusal as an IO error. A bound's and the runtime's carry the runtime's
outcome as their code, and so does a list policy's where the runtime has one
for its cause, so a caller that reads codes reads the same one either way. -/
def _root_.RePPL.Choir.Written.Refusal.toIOError : Written.Refusal → IO.Error
  | .bound refusal => .otherError refusal.bound.outcome refusal.describe
  | .lists refusal => match refusal.outcome with
    | some outcome => .otherError outcome refusal.describe
    | none => .userError refusal.describe
  | .native outcome message => .otherError outcome message
  | refusal => .userError refusal.describe

/-- Check `module` against `s`, the bounds the running church runtime reports
and the list policy, then write it, once (`Written.admit`). -/
def _root_.RePPL.Choir.Written.of (s : Signature) (module : Module)
    (lists : Option ListUse := none) : IO (Except Written.Refusal (Written s)) := do
  return Written.admit (← capacity).limits s module lists

/-- Compile a written module, its argument, answer, and workspace each within
`budget` bytes. A program whose reported list policy is not the written one is
refused and released. -/
def _root_.RePPL.Choir.Written.compile {s : Signature} (written : Written s)
    (budget : UInt64 := defaultWorkspaceBudget) : IO (Except Written.Refusal (Program s)) := do
  try
    let program ← compileBytes written.bytes s budget written.atoms
    return (written.agrees program.lists).map fun () => program
  catch
    | .otherError outcome message => return .error (.native outcome message)
    | error => throw error

/-- Check, write, and compile a lowered module as a program of signature `s`. -/
def compileModule (s : Signature) (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (lists : Option ListUse := none) : IO (Except Written.Refusal (Program s)) := do
  match ← Written.of s module lists with
  | .ok written => written.compile budget
  | .error refusal => return .error refusal

/-- Check, write, and compile a lowered module as a program of signature `s`,
throwing its refusal. -/
def compileAs (s : Signature) (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (lists : Option ListUse := none) : IO (Program s) := do
  match ← compileModule s module budget lists with
  | .ok program => return program
  | .error refusal => throw refusal.toIOError

/-- Check, write, and compile a lowered module at its own signature. -/
def compile (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (lists : Option ListUse := none) : IO (Program module.signature) :=
  compileAs module.signature module budget lists

/-- A zeroed workspace of exactly the bytes each call of `program` needs. -/
def Program.workspace {s : Signature} (program : Program s) : IO ByteArray :=
  if program.workspaceBytes == 0 then pure .empty else workspaceHandle program.handle

/-- Call a program over caller-owned words, one per lane, and answer the
answer's words and the workspace. `answer` and `workspace` are written in
place when the caller holds their only references, so a caller in a loop
passes back what the last call answered and allocates neither again. A
workspace smaller than `program.workspaceBytes` is refused. -/
def Program.callBuffers {s : Signature} (program : Program s)
    (arguments answer workspace : ByteArray) : IO (ByteArray × ByteArray) :=
  callHandle program.handle arguments answer workspace

/-- Call a program over caller-owned words, one per lane, and answer the
answer's words. `answer` is written in place when the caller holds its only
reference. Each call allocates the workspace the program needs; a caller that
reuses one calls `callBuffers`. -/
def Program.callLanes {s : Signature} (program : Program s) (arguments : ByteArray)
    (answer : ByteArray := .empty) : IO ByteArray := do
  let (answer, _) ← callHandle program.handle arguments answer (← program.workspace)
  return answer

/-- An argument's words under the program's table of atoms and list policy.
An argument the policy does not admit is refused here, before any call. -/
def Program.words {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO Ty.Words :=
  match s.argument.encode argument program.atoms program.lists with
  | .ok words => pure words
  | .error message => throw (IO.userError s!"the argument was refused before the call: {message}")

/-- Call a program once. Its argument's atoms are written under the program's
table, and its answer's read under the same names. -/
def Program.call {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO s.answer.Native := do
  let words ← program.words argument
  let (bytes, _) ← callHandle program.handle words.bytes .empty (← program.workspace)
  match s.answer.decode bytes words.atoms program.lists with
  | .ok value => pure value
  | .error message => throw (IO.userError s!"the church runtime answered {message}")

end RePPL.Church
