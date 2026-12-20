module

public import RePPL.Api
public import ChurchRuntime
public import RePPL.Choir.Writer.Written
public import Probability.Tree.Map

public section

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
fastest. A declaration's tree is `Probability.Tree` over its fields. It crosses as
one image (`Church.Image`): `codable` refuses it at `encode` and `decode`, and in
an answer it is one lane, its root, whose image `Program.complete` copies out of
the workspace its call left. An arrow or a thunk is not carried, and its
`Native` is `Empty`, so no value of it can be passed.

An atom is one word, its index in the program's table of atoms
(`RePPL.Choir.Dialect.Module.atoms`), and a `String` in Lean. A call reads its answer's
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
`B`. Otherwise the argument is `unit`. A module holding an exhaustion site, a
`church.state_loop` or a `church.data_roll`, answers `sum unit value`: `inl ()`
when a site exhausted and `inr v` when none did, the retry's own type. The native side derives the signature
again from the bytes, and `compile` is refused when the two differ.

A module is checked before it is written, and written once
(`RePPL.Choir.Writer.Written`). `Written.of` checks it against the bounds the running
runtime reports, and the runtime checks the bytes again when it compiles them.
`compileModule` answers a module that does not compile with a
`Written.Refusal` naming the phase that refused it: its signature, a bound, the
wire, or the runtime. `compileAs` throws the refusal, a bound's or the
runtime's with the runtime's outcome as its code.

Each native Uniform draw consumes exactly one word `w` of its chain's
xoshiro256++ stream and returns `(w >> 11) * 2^-53`. Its support is the fixed
grid `{k * 2^-53 | 0 ≤ k < 2^53}`. This is a value and consumption contract;
the deterministic generator does not establish stochastic independence.

A natural crosses as a `UInt64` and a real as a `Float`, the 64-bit words the
compiled program computes with.
-/

set_option autoImplicit false

namespace Church.Native

export RePPL.Choir.Dialect.Limits (entries)
export RePPL.Choir.Dialect (Signature)
export RePPL.Choir.Writer (Written)

open RePPL.Ch RePPL.Ch.Syntax.Type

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
def name? (atoms : Atoms) (word : UInt64) : Option String := atoms.names[word.toNat]?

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
  /-- The records its entries' declaration lanes name, numbered by the closure of
  its element (`Nodes.closure`); none when its element holds no declaration. -/
  nodes : ByteArray

end Church.Native

namespace RePPL.Ch.Ty

mutual
/-- The Lean value that crosses for a value of this type. -/
@[reducible, expose] def _root_.RePPL.Ch.Syntax.Type.Ty.Native : Syntax.Type.Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .atom => String
  | .nat => UInt64
  | .real _ => Float
  | .index shape => Syntax.Type.Shape.Index shape
  | .product left right => left.Native × right.Native
  | .sum left right => left.Native ⊕ right.Native
  | .tensor shape element => Church.Native.Tensor shape element
  | .arrow _ _ | .thunk _ _ => Empty
  | .data children fields sort =>
      Probability.Tree (Syntax.Type.Children.signature children)
        (fun sort ctor => FieldsNative fields sort ctor.val) sort
/-- The Lean value that crosses for a constructor's field, by sort and
constructor position. -/
@[reducible, expose] def _root_.RePPL.Ch.Syntax.Type.Ty.FieldsNative :
    {children : Syntax.Type.Children} → Syntax.Type.Fields children → Nat → Nat → Type
  | _, .nil, _, _ => Unit
  | _, .cons head _, 0, ctor => FieldListNative head ctor
  | _, .cons _ tail, sort + 1, ctor => FieldsNative tail sort ctor
/-- The field of one sort's constructor at a position. -/
@[reducible, expose] def _root_.RePPL.Ch.Syntax.Type.Ty.FieldListNative :
    {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Nat → Type
  | _, .nil, _ => Unit
  | _, .cons field _, 0 => Native field
  | _, .cons _ rest, ctor + 1 => FieldListNative rest ctor
end

/-- Whether a value of this type has a lane `decode` can refuse: a Boolean, a
tag, a coordinate, an atom, or a list's length. A tensor of other elements is
read without a walk. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.checked : Syntax.Type.Ty → Bool
  | .bool | .atom | .index _ | .sum _ _ => true
  | .product left right => left.checked || right.checked
  | .tensor _ element => element.checked
  | .unit | .nat | .real _
  | .arrow _ _ | .thunk _ _ | .data _ _ _ => false

/-- Whether a value of this type holds an atom, whose word stands for a name
only under the atoms it crossed with. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.holdsAtom : Syntax.Type.Ty → Bool
  | .atom => true
  | .product left right | .sum left right => left.holdsAtom || right.holdsAtom
  | .tensor _ element => element.holdsAtom
  | .unit | .bool | .nat | .real _ | .index _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => false

/-- Refuse a type no typed value crosses in as lanes: a tensor that holds a
declaration, whose entries this caller does not read, and a declaration, which
crosses as an image (`encodeCarried`), in the sentence admission gives. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.codable : Syntax.Type.Ty → Except String Unit
  | .tensor shape element =>
      if element.declared then
        throw (RePPL.Choir.Writer.Written.Refusal.declaration (.tensor shape element)).describe
      else pure ()
  | .product left right | .sum left right =>
      do
        codable left
        codable right
  | .data children fields sort =>
      throw (RePPL.Choir.Writer.Written.Refusal.declaration (.data children fields sort)).describe
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .arrow _ _ | .thunk _ _ => pure ()

def _root_.RePPL.Ch.Syntax.Type.Ty.pushWord (bytes : ByteArray) (word : UInt64) : ByteArray :=
  bytes.push word.toUInt8 |>.push (word >>> 8).toUInt8 |>.push (word >>> 16).toUInt8 |>.push
            (word >>> 24).toUInt8 |>.push
          (word >>> 32).toUInt8 |>.push
        (word >>> 40).toUInt8 |>.push
      (word >>> 48).toUInt8 |>.push
    (word >>> 56).toUInt8

private def _root_.RePPL.Ch.Syntax.Type.Ty.pushZeros (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | count + 1 => pushZeros (Syntax.Type.Ty.pushWord bytes 0) count

def _root_.RePPL.Ch.Syntax.Type.Ty.readWord (bytes : ByteArray) (offset : Nat) : UInt64 :=
  (bytes.get! offset).toUInt64 |||
    (bytes.get! (offset + 1)).toUInt64 <<< 8 |||
    (bytes.get! (offset + 2)).toUInt64 <<< 16 |||
    (bytes.get! (offset + 3)).toUInt64 <<< 24 |||
    (bytes.get! (offset + 4)).toUInt64 <<< 32 |||
    (bytes.get! (offset + 5)).toUInt64 <<< 40 |||
    (bytes.get! (offset + 6)).toUInt64 <<< 48 |||
    (bytes.get! (offset + 7)).toUInt64 <<< 56

/-- Append an index's coordinates, one word per axis. -/
private def _root_.RePPL.Ch.Syntax.Type.Ty.encodeIndex :
    (shape : Syntax.Type.Shape) → Syntax.Type.Shape.Index shape → ByteArray → ByteArray
  | [], _, bytes => bytes
  | _ :: rest, coordinates, bytes =>
      encodeIndex rest coordinates.2 (Syntax.Type.Ty.pushWord bytes coordinates.1.val.toUInt64)

/-- Read an index's coordinates at byte `offset`, refusing one at or past its
extent, and the offset after them. -/
private def _root_.RePPL.Ch.Syntax.Type.Ty.decodeIndex :
    (shape : Syntax.Type.Shape) →
      ByteArray →
      Nat →
      Except String (Syntax.Type.Shape.Index shape × Nat)
  | [], _, offset => pure ((), offset)
  | extent :: rest, bytes, offset =>
      let word := Syntax.Type.Ty.readWord bytes offset
      if bounded : word.toNat < extent then do
        let (coordinates, next) ← decodeIndex rest bytes (offset + 8)
        pure ((⟨word.toNat, bounded⟩, coordinates), next)
      else throw s!"a coordinate lane holds {word} at extent {extent}"

/-- Refuse unless the `count` lanes at byte `offset` are all zero: the side of
a sum it does not hold, or a list's records past its length. -/
private def _root_.RePPL.Ch.Syntax.Type.Ty.zeros (bytes : ByteArray) (offset count : Nat) :
    Except String Unit := do
  for lane in [0 : count] do
    let word := Syntax.Type.Ty.readWord bytes (offset + 8 * lane)
    if word != 0 then
      throw s!"a sum's unheld lane {lane} holds {word}"

/-- Read a value from the lanes at byte `offset`, its atom words naming
`atoms`, and the offset after them. A Boolean or a tag word other than zero or
one is refused, and so is a coordinate at or past its extent, an atom word that
names none of `atoms`, and a lane of a sum's unheld side that is not zero. A
tensor's entries are each checked when its element has such a lane. The
caller checks that the lanes exist. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.decodeAt (atoms : Church.Native.Atoms) :
    (t : Syntax.Type.Ty) → ByteArray → Nat → Except String (t.Native × Nat)
  | .unit, _, offset => pure ((), offset)
  | .bool, bytes, offset =>
      match Syntax.Type.Ty.readWord bytes offset with
      | 0 => pure (false, offset + 8)
      | 1 => pure (true, offset + 8)
      | word => throw s!"a Boolean lane holds {word}"
  | .atom, bytes, offset =>
      let word := Syntax.Type.Ty.readWord bytes offset
      match atoms.name? word with
      | some name => pure (name, offset + 8)
      | none =>
          throw s!"an atom lane holds {word}, past the {atoms.names.size} atoms the call names"
  | .nat, bytes, offset => pure (Syntax.Type.Ty.readWord bytes offset, offset + 8)
  | .real _, bytes, offset => pure (Float.ofBits (Syntax.Type.Ty.readWord bytes offset), offset + 8)
  | .product left right, bytes, offset =>
      do
        let (first, offset) ← left.decodeAt atoms bytes offset
        let (second, offset) ← right.decodeAt atoms bytes offset
        pure ((first, second), offset)
  | .sum left right, bytes, offset =>
      match Syntax.Type.Ty.readWord bytes offset with
      | 0 =>
          do
            let (value, next) ← left.decodeAt atoms bytes (offset + 8)
            Syntax.Type.Ty.zeros bytes next (right.lanes)
            pure (.inl value, next + 8 * right.lanes)
      | 1 =>
          do
            Syntax.Type.Ty.zeros bytes (offset + 8) (left.lanes)
            let (value, next) ← right.decodeAt atoms bytes (offset + 8 + 8 * left.lanes)
            pure (.inr value, next)
      | tag => throw s!"a sum's tag lane holds {tag}"
  | .index shape, bytes, offset => Syntax.Type.Ty.decodeIndex shape bytes offset
  | .tensor shape element, bytes, offset =>
      do
        let size := 8 * (Church.Native.entries shape * element.lanes)
        let words := bytes.extract offset (offset + size)
        if element.checked then
          for entry in [0 : Church.Native.entries shape] do
            let _ ← element.decodeAt atoms words (8 * element.lanes * entry)
        pure (⟨words, if element.holdsAtom then atoms else .empty, .empty⟩, offset + size)
  | .arrow _ _, _, _ => throw "a function has no lanes"
  | .thunk _ _, _, _ => throw "a thunk has no lanes"
  | .data _ _ _, _, _ => throw "a declaration has no lanes yet"

/-- Read a value from exactly its lanes, its atom words naming `atoms`. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.decode (t : Syntax.Type.Ty) (bytes : ByteArray)
    (atoms : Church.Native.Atoms := .empty) : Except String t.Native := do
  t.codable
  unless bytes.size == 8 * t.lanes do
    throw s!"{bytes.size} bytes are not the {t.lanes} lanes of {RePPL.Choir.Dialect.typeKey t}"
  let (value, _) ← t.decodeAt atoms bytes 0
  pure value

/-- The words of a value being written, and the names its atom words stand
for. -/
structure _root_.RePPL.Ch.Syntax.Type.Ty.Words where
  bytes : ByteArray
  atoms : Church.Native.Atoms

/-- Append a value's lanes, numbering each atom it names that `out.atoms` does
not hold after them. A tensor of atoms is written entry by entry, since its
words stand for its own names. `encode` checks first what this assumes: the
type is `codable`. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.emit :
    (t : Syntax.Type.Ty) → t.Native → Syntax.Type.Ty.Words → Syntax.Type.Ty.Words
  | .unit, _, out => out
  | .bool, value, out =>
      { out with bytes := Syntax.Type.Ty.pushWord out.bytes (if value then 1 else 0) }
  | .atom, name, out =>
      let (atoms, word) := out.atoms.intern name
      { bytes := Syntax.Type.Ty.pushWord out.bytes word.toUInt64, atoms }
  | .nat, value, out => { out with bytes := Syntax.Type.Ty.pushWord out.bytes value }
  | .real _, value, out =>
      { out with bytes := Syntax.Type.Ty.pushWord out.bytes (Float.toBits value) }
  | .product left right, (first, second), out => right.emit second (left.emit first out)
  | .sum left right, .inl value, out =>
      let out := left.emit value { out with bytes := Syntax.Type.Ty.pushWord out.bytes 0 }
      { out with bytes := Syntax.Type.Ty.pushZeros out.bytes (right.lanes) }
  | .sum left right, .inr value, out =>
      right.emit value
        { out with
          bytes := Syntax.Type.Ty.pushZeros (Syntax.Type.Ty.pushWord out.bytes 1) (left.lanes) }
  | .index shape, value, out =>
      { out with bytes := Syntax.Type.Ty.encodeIndex shape value out.bytes }
  | .tensor shape element, value, out =>
      if element.holdsAtom then
        -- Every entry decodes: a tensor's words were checked when it was built.
        (List.range (Church.Native.entries shape)).foldl (init := out) fun out entry =>
          match element.decodeAt value.atoms value.words (8 * element.lanes * entry) with
          | .ok (item, _) => element.emit item out
          | .error _ => out
      else { out with bytes := out.bytes ++ value.words }
  | .arrow _ _, value, _ => nomatch value
  | .thunk _ _, value, _ => nomatch value
  -- A declaration has no lanes here: `codable` refuses one before any emit.
  | .data _ _ _, _, out => out

/-- A value's lanes, its atoms numbered after those `atoms` holds. Refused before
a byte is reserved: a type `codable` refuses, and a record past signed native
addressing. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.encode (t : Syntax.Type.Ty) (value : t.Native)
    (atoms : Church.Native.Atoms := .empty) : Except String Syntax.Type.Ty.Words := do
  t.codable
  let bytes ← t.bufferBytes (2 ^ 63)
  pure (t.emit value ⟨ByteArray.emptyWithCapacity bytes, atoms⟩)

/-- A declaration-free value's lanes, its atoms numbered in the order it names
them: the lanes for a program that names no atom. `Program.call` writes an
argument under its program's table. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.toBytes (t : Syntax.Type.Ty) (value : t.Native)
    (_ : t.declared = false := by decide) : ByteArray :=
  (t.emit value ⟨ByteArray.emptyWithCapacity (8 * t.lanes), .empty⟩).bytes

end RePPL.Ch.Ty

namespace Church.Native.Nodes

open RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type

def tagBase : Children → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | ctors :: rest, sort + 1 => ctors.length + tagBase rest sort

def untag : Children → (sort tag : Nat) → Option (Nat × Nat)
  | [], _, _ => none
  | ctors :: rest, sort, tag =>
      if tag < ctors.length then some (sort, tag) else untag rest (sort + 1) (tag - ctors.length)

def constructors (children : Children) : Nat := (children.map List.length).sum

/-- A declaration whose records a segment holds: its key, its sorts and fields,
and the first tag of its constructors in the segment's table. -/
structure Held where
  key : String
  children : Children
  fields : Fields children
  base : Nat

mutual
/-- The declarations a type reaches, appended in the order a walk first reaches
them: a product's or sum's left side, then its right, a tensor's element, and a
declaration itself, then each of its sorts' constructors' fields in order. A
declaration already held is not walked again. The table depends on the type
alone, never on a value. -/
def closeType : Ty → Array Held × Nat → Array Held × Nat
  | .product left right, table | .sum left right, table => closeType right (closeType left table)
  | .tensor _ element, table => closeType element table
  | .data children fields _, (table, tags) =>
      let key := RePPL.Choir.Dialect.typeKey (.data children fields 0)
      if table.any (·.key == key) then (table, tags)
      else
        closeFields fields (table.push ⟨key, children, fields, tags⟩, tags + constructors children)
  | .unit, table | .bool, table | .atom, table | .nat, table | .real _, table | .index _, table
  | .arrow _ _, table | .thunk _ _, table => table
def closeFields : {children : Children} → Fields children → Array Held × Nat → Array Held × Nat
  | _, .nil, table => table
  | _, .cons head tail, table => closeFields tail (closeFieldList head table)
def closeFieldList :
    {ctors : List (List Nat)} → FieldList ctors → Array Held × Nat → Array Held × Nat
  | _, .nil, table => table
  | _, .cons field rest, table => closeFieldList rest (closeType field table)
end

/-- The declarations a value of `t` crosses with, each with the first of its
tags: their constructors are numbered across the table in its order. -/
def closure (t : Ty) : Array Held := (closeType t (#[], 0)).1

mutual
/-- Refuse a type no value crosses in as lanes beside a segment: a tensor that
holds a declaration, in the sentence admission gives. A declaration crosses as
one lane, its root, and so does one in a field. -/
def carriable : Ty → Except String Unit
  | .product left right | .sum left right =>
      do
        carriable left
        carriable right
  | .data _ fields _ => Fields.check fields
  | t =>
      do
        t.codable
        unless t.carried do throw "type has no carried layout"
def Fields.check : {children : Children} → Fields children → Except String Unit
  | _, .nil => pure ()
  | _, .cons head tail =>
      do
        FieldList.check head
        Fields.check tail
def FieldList.check : {ctors : List (List Nat)} → FieldList ctors → Except String Unit
  | _, .nil => pure ()
  | _, .cons field rest =>
      do
        carriable field
        FieldList.check rest
end

def FieldList.lanesAt : {ctors : List (List Nat)} → FieldList ctors → Nat → Nat
  | _, .nil, _ => 0
  | _, .cons field _, 0 => field.lanes
  | _, .cons _ rest, ctor + 1 => FieldList.lanesAt rest ctor

def Fields.lanesAt : {children : Children} → Fields children → Nat → Nat → Nat
  | _, .nil, _, _ => 0
  | _, .cons head _, 0, ctor => FieldList.lanesAt head ctor
  | _, .cons _ tail, sort + 1, ctor => Fields.lanesAt tail sort ctor

def FieldList.typeAt : {ctors : List (List Nat)} → FieldList ctors → Nat → Ty
  | _, .nil, _ => .unit
  | _, .cons field _, 0 => field
  | _, .cons _ rest, ctor + 1 => FieldList.typeAt rest ctor

/-- The field type of a sort's constructor at a position. -/
def Fields.typeAt : {children : Children} → Fields children → Nat → Nat → Ty
  | _, .nil, _, _ => .unit
  | _, .cons head _, 0, ctor => FieldList.typeAt head ctor
  | _, .cons _ tail, sort + 1, ctor => Fields.typeAt tail sort ctor

abbrev Memo : Type := Array (Option (Σ t : Ty, t.Native))

def Memo.at? (memo : Memo) (offset : Nat) (t : Ty) : Option t.Native :=
  match memo[offset]? with
  | some (some ⟨held, value⟩) => if same : held = t then some (same ▸ value) else none
  | _ => none

/-- Read a value from the lanes at byte `offset`, a declaration's lane naming a
record `memo` already holds of its sort. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.decodeCarriedAt (atoms : Atoms) (memo : Memo) :
    (t : Ty) → ByteArray → Nat → Except String (t.Native × Nat)
  | .product left right, bytes, offset =>
      do
        let (first, offset) ← left.decodeCarriedAt atoms memo bytes offset
        let (second, offset) ← right.decodeCarriedAt atoms memo bytes offset
        pure ((first, second), offset)
  | .sum left right, bytes, offset =>
      match Ty.readWord bytes offset with
      | 0 =>
          do
            let (value, next) ← left.decodeCarriedAt atoms memo bytes (offset + 8)
            Ty.zeros bytes next (right.lanes)
            pure (.inl value, next + 8 * right.lanes)
      | 1 =>
          do
            Ty.zeros bytes (offset + 8) (left.lanes)
            let (value, next) ← right.decodeCarriedAt atoms memo bytes (offset + 8 + 8 * left.lanes)
            pure (.inr value, next)
      | tag => throw s!"a sum's tag lane holds {tag}"
  | .data children fields sort, bytes, offset =>
      let root := (Ty.readWord bytes offset).toNat
      match memo.at? root (.data children fields sort) with
      | some tree => pure (tree, offset + 8)
      | none => throw s!"a data lane holds {root}, which starts no record of sort {sort} below it"
  | t, bytes, offset => t.decodeAt atoms bytes offset

/-- The records a value's lanes at byte `offset` name: each declaration lane's
word, on a sum's held side only. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.rootsAt : (t : Ty) → ByteArray → Nat → List Nat
  | .product left right, bytes, offset =>
      left.rootsAt bytes offset ++ right.rootsAt bytes (offset + 8 * left.lanes)
  | .sum left right, bytes, offset =>
      match Ty.readWord bytes offset with
      | 0 => left.rootsAt bytes (offset + 8)
      | 1 => right.rootsAt bytes (offset + 8 + 8 * left.lanes)
      | _ => []
  | .data _ _ _, bytes, offset => [(Ty.readWord bytes offset).toNat]
  | .tensor shape element, bytes, offset =>
      (List.range (Church.Native.entries shape)).flatMap fun entry =>
        element.rootsAt bytes (offset + 8 * element.lanes * entry)
  | _, _, _ => []

/-- Append the lanes at byte `offset` again, each declaration lane's record
moved by `moved` and each atom word renamed into `out`'s atoms. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.relocateAt (source : Atoms) (moved : Nat → Nat) :
    (t : Ty) → ByteArray → Nat → Ty.Words → Ty.Words
  | .product left right, bytes, offset, out =>
      right.relocateAt source moved bytes (offset + 8 * left.lanes)
        (left.relocateAt source moved bytes offset out)
  | .sum left right, bytes, offset, out =>
      let tag := Ty.readWord bytes offset
      let out := { out with bytes := Ty.pushWord out.bytes tag }
      if tag == 0 then
        let out := left.relocateAt source moved bytes (offset + 8) out
        { out with bytes := Ty.pushZeros out.bytes right.lanes }
      else
        right.relocateAt source moved bytes (offset + 8 + 8 * left.lanes)
          { out with bytes := Ty.pushZeros out.bytes left.lanes }
  | .data _ _ _, bytes, offset, out =>
      { out with bytes := Ty.pushWord out.bytes (moved (Ty.readWord bytes offset).toNat).toUInt64 }
  | .atom, bytes, offset, out =>
      let word := Ty.readWord bytes offset
      match source.name? word with
      | some name =>
          let (atoms, renamed) := out.atoms.intern name
          { bytes := Ty.pushWord out.bytes renamed.toUInt64, atoms }
      | none => { out with bytes := Ty.pushWord out.bytes word }
  | .tensor shape element, bytes, offset, out =>
      (List.range (Church.Native.entries shape)).foldl (init := out) fun out entry =>
        element.relocateAt source moved bytes (offset + 8 * element.lanes * entry) out
  | t, bytes, offset, out =>
      { out with bytes := out.bytes ++ bytes.extract offset (offset + 8 * t.lanes) }

/-- Whether two values' lanes at byte offsets are the same value, given that the
records each pair of declaration lanes names are: those pairs, or none when the
lanes differ. Atom words are compared by the names they stand for. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.pairsAt (leftAtoms rightAtoms : Atoms) :
    (t : Ty) → ByteArray → Nat → ByteArray → Nat → Option (List (Nat × Nat))
  | .product left right, leftBytes, leftOffset, rightBytes, rightOffset =>
      do
        let first ← left.pairsAt leftAtoms rightAtoms leftBytes leftOffset rightBytes rightOffset
        let second ← right.pairsAt leftAtoms rightAtoms leftBytes (leftOffset + 8 * left.lanes)
          rightBytes (rightOffset + 8 * left.lanes)
        pure (first ++ second)
  | .sum left right, leftBytes, leftOffset, rightBytes, rightOffset =>
      do
        let tag := Ty.readWord leftBytes leftOffset
        guard (tag == Ty.readWord rightBytes rightOffset)
        if tag == 0 then
          left.pairsAt leftAtoms rightAtoms leftBytes (leftOffset + 8) rightBytes (rightOffset + 8)
        else
          right.pairsAt leftAtoms rightAtoms leftBytes (leftOffset + 8 + 8 * left.lanes) rightBytes
            (rightOffset + 8 + 8 * left.lanes)
  | .data _ _ _, leftBytes, leftOffset, rightBytes, rightOffset =>
      some [((Ty.readWord leftBytes leftOffset).toNat, (Ty.readWord rightBytes rightOffset).toNat)]
  | .atom, leftBytes, leftOffset, rightBytes, rightOffset =>
      do
        guard (leftAtoms.name? (Ty.readWord leftBytes leftOffset) ==
          rightAtoms.name? (Ty.readWord rightBytes rightOffset))
        pure []
  | .tensor shape element, leftBytes, leftOffset, rightBytes, rightOffset =>
      (List.range (Church.Native.entries shape)).foldlM (init := []) fun pairs entry => do
        let step := 8 * element.lanes * entry
        pure (pairs ++
          (← element.pairsAt leftAtoms rightAtoms leftBytes (leftOffset + step) rightBytes
            (rightOffset + step)))
  | t, leftBytes, leftOffset, rightBytes, rightOffset =>
      do
        guard ((List.range t.lanes).all fun lane =>
          Ty.readWord leftBytes (leftOffset + 8 * lane) ==
            Ty.readWord rightBytes (rightOffset + 8 * lane))
        pure []

def FieldList.readAt (atoms : Atoms) (memo : Memo) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      (ctor : Nat) →
      ByteArray →
      Nat →
      Except String (Ty.FieldListNative list ctor)
  | _, .nil, _, _, _ => pure ()
  | _, .cons field _, 0, bytes, offset => (·.1) <$> field.decodeCarriedAt atoms memo bytes offset
  | _, .cons _ rest, ctor + 1, bytes, offset => FieldList.readAt atoms memo rest ctor bytes offset

def Fields.readAt (atoms : Atoms) (memo : Memo) :
    {children : Children} →
      (fields : Fields children) →
      (sort ctor : Nat) →
      ByteArray →
      Nat →
      Except String (Ty.FieldsNative fields sort ctor)
  | _, .nil, _, _, _, _ => pure ()
  | _, .cons head _, 0, ctor, bytes, offset => FieldList.readAt atoms memo head ctor bytes offset
  | _, .cons _ tail, sort + 1, ctor, bytes, offset =>
      Fields.readAt atoms memo tail sort ctor bytes offset

def FieldList.rootsAt :
    {ctors : List (List Nat)} → FieldList ctors → Nat → ByteArray → Nat → List Nat
  | _, .nil, _, _, _ => []
  | _, .cons field _, 0, bytes, offset => field.rootsAt bytes offset
  | _, .cons _ rest, ctor + 1, bytes, offset => FieldList.rootsAt rest ctor bytes offset

def Fields.rootsAt :
    {children : Children} → Fields children → Nat → Nat → ByteArray → Nat → List Nat
  | _, .nil, _, _, _, _ => []
  | _, .cons head _, 0, ctor, bytes, offset => FieldList.rootsAt head ctor bytes offset
  | _, .cons _ tail, sort + 1, ctor, bytes, offset => Fields.rootsAt tail sort ctor bytes offset

def owner? (table : Array Held) (tag : Nat) : Option Held :=
  table.find? fun held => held.base ≤ tag && tag < held.base + constructors held.children

def byteOf (header word : Nat) : Nat := 8 * (header + word)

def readRecord (table : Array Held) (atoms : Atoms) (bytes : ByteArray) (header used offset : Nat)
    (memo : Memo) : Except String (Memo × Nat) := do
  let tag := (Ty.readWord bytes (byteOf header offset)).toNat
  let some held := owner? table tag
    | throw s!"the record at {offset} holds tag {tag}, past every declaration's constructors"
  let some (sort, position) := untag held.children 0 (tag - held.base)
    | throw s!"the record at {offset} holds tag {tag}, past its declaration's constructors"
  if inside : position < (Children.ctors held.children sort).length then
    let ctor : (Children.signature held.children).Ctor sort := ⟨position, inside⟩
    let lanes := Fields.lanesAt held.fields sort position
    let kids := (Children.signature held.children).arity sort ctor
    unless offset + 1 + lanes + kids ≤ used do
      throw s!"the record at {offset} runs past the {used} words the segment uses"
    let field ← Fields.readAt atoms memo held.fields sort position bytes
      (byteOf header (offset + 1))
    let kidAt (index : Nat) : Nat :=
      (Ty.readWord bytes (byteOf header (offset + 1 + lanes + index))).toNat
    for index in List.finRange kids do
      unless kidAt index.val < offset do
        throw s!"the record at {offset} holds a child at {kidAt index.val}, not below it"
      if (memo.at? (kidAt index.val) (.data held.children held.fields
          ((Children.signature held.children).childSort sort ctor index))).isNone then
        throw s!"the record at {offset} holds a child at {kidAt index.val}, no record of its sort"
    let some built := Probability.Fin.optionPi fun index =>
        memo.at? (kidAt index.val)
          (.data held.children held.fields ((Children.signature held.children).childSort sort ctor index))
      | throw s!"the record at {offset} holds a child that starts no record of its sort"
    let tree : Ty.Native (.data held.children held.fields sort) := .node ctor field built
    pure (memo.set! offset (some ⟨.data held.children held.fields sort, tree⟩),
      offset + 1 + lanes + kids)
  else
    throw s!"the record at {offset} holds tag {tag}, past its declaration's constructors"

def readRecords (table : Array Held) (atoms : Atoms) (bytes : ByteArray) (header used : Nat) :
    Nat → Nat → Memo → Except String Memo
  | 0, _, memo => pure memo
  | fuel + 1, offset, memo =>
      do
        if offset < used then
          let (memo, next) ← readRecord table atoms bytes header used offset memo
          readRecords table atoms bytes header used fuel next memo
        else pure memo

/-- The records a record names: those its field's lanes name, then its
children. -/
def childWords (table : Array Held) (bytes : ByteArray) (header offset : Nat) : List Nat :=
  Id.run do
    let tag := (Ty.readWord bytes (byteOf header offset)).toNat
    let some held := owner? table tag | return []
    let some (sort, position) := untag held.children 0 (tag - held.base) | return []
    let lanes := Fields.lanesAt held.fields sort position
    let kids := ((Children.ctors held.children sort)[position]?.map List.length).getD 0
    return Fields.rootsAt held.fields sort position bytes (byteOf header (offset + 1)) ++
      (List.range kids).map fun index =>
        (Ty.readWord bytes (byteOf header (offset + 1 + lanes + index))).toNat

def wordsOf (out : Ty.Words) : Nat := out.bytes.size / 8

/-- The records `roots` reach, through field lanes and children. -/
def reach (table : Array Held) (bytes : ByteArray) (header used : Nat) (memo : Memo)
    (roots : List Nat) : Array Bool := Id.run do
  let mut reached :=
    roots.foldl (fun reached root => reached.set! root true) (Array.replicate used false)
  for step in [0 : used] do
    let offset := used - 1 - step
    if (memo[offset]?.join).isSome && reached[offset]! then
      for kid in childWords table bytes header offset do
        reached := reached.set! kid true
  return reached

def unreached (table : Array Held) (bytes : ByteArray) (header used : Nat) (memo : Memo)
    (roots : List Nat) : Option Nat := Id.run do
  let reached := reach table bytes header used memo roots
  for step in [0 : used] do
    let offset := used - 1 - step
    if (memo[offset]?.join).isSome && !reached[offset]! then return some offset
  return none

/-- Append the records `roots` reach to `out`, in their order, each once: its tag
renumbered from the `source` table to the `target` table, its field's lanes and
its children's offsets moved to where they were appended. A shared record stays
shared. Answers where each reached record now starts. The records are those
`memo` read, so every tag, lane and child is already checked. -/
def relocate (source target : Array Held) (atoms : Atoms) (bytes : ByteArray) (header used : Nat)
    (memo : Memo) (roots : List Nat) (out : Ty.Words) : Except String (Ty.Words × Array Nat) := do
  let reached := reach source bytes header used memo roots
  let mut out := out
  let mut moved := Array.replicate used 0
  for offset in [0 : used] do
    if (memo[offset]?.join).isSome && reached[offset]! then
      let tag := (Ty.readWord bytes (byteOf header offset)).toNat
      let some held := owner? source tag
        | throw s!"the record at {offset} holds tag {tag}, past every declaration's constructors"
      let some into := target.find? (·.key == held.key)
        | throw s!"{held.key} is not in its value's table of declarations"
      let some (sort, position) := untag held.children 0 (tag - held.base)
        | throw s!"the record at {offset} holds tag {tag}, past its declaration's constructors"
      let field := Fields.typeAt held.fields sort position
      let kids := ((Children.ctors held.children sort)[position]?.map List.length).getD 0
      let start := wordsOf out
      out := { out with bytes := Ty.pushWord out.bytes (into.base + (tag - held.base)).toUInt64 }
      out := field.relocateAt atoms (fun offset => moved[offset]!) bytes
        (byteOf header (offset + 1)) out
      for index in [0 : kids] do
        let kid := (Ty.readWord bytes (byteOf header (offset + 1 + field.lanes + index))).toNat
        out := { out with bytes := Ty.pushWord out.bytes moved[kid]!.toUInt64 }
      moved := moved.set! offset start
  return (out, moved)

/-- Whether the records each pair names hold the same trees: the same
constructor, the same field, and children that hold the same trees, both
segments' tags numbered by `table` and without a header. -/
def sameRecords (table : Array Held) (leftAtoms rightAtoms : Atoms) (left right : ByteArray)
    (pairs : List (Nat × Nat)) : Bool := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut work := pairs
  repeat
    match work with
    | [] => return true
    | (leftOffset, rightOffset) :: rest =>
      work := rest
      if seen.contains (leftOffset, rightOffset) then continue
      seen := seen.insert (leftOffset, rightOffset)
      let tag := (Ty.readWord left (8 * leftOffset)).toNat
      unless tag == (Ty.readWord right (8 * rightOffset)).toNat do return false
      let some held := owner? table tag | return false
      let some (sort, position) := untag held.children 0 (tag - held.base) | return false
      let field := Fields.typeAt held.fields sort position
      let some fieldPairs := field.pairsAt leftAtoms rightAtoms left (8 * (leftOffset + 1))
          right (8 * (rightOffset + 1))
        | return false
      let kids := ((Children.ctors held.children sort)[position]?.map List.length).getD 0
      let kidPairs := (List.range kids).map fun index =>
        ((Ty.readWord left (8 * (leftOffset + 1 + field.lanes + index))).toNat,
          (Ty.readWord right (8 * (rightOffset + 1 + field.lanes + index))).toNat)
      work := fieldPairs ++ kidPairs ++ work
  return true

abbrev Step : Type := Ty.Words → Except String (Ty.Words × Nat)

/-- What placing a field writes: the segment so far, and the field's lanes. -/
abbrev Placed : Type := Ty.Words × ByteArray

/-- One record, in postorder: the trees its field's lanes name, then its
children, then its tag, its field's lanes and its children's offsets. -/
def writeLayer (limit base : Nat) {children : Children} (fields : Fields children)
    (placeField : (sort ctor : Nat) →
      Ty.FieldsNative fields sort ctor →
      Ty.Words →
      ByteArray →
      Except String Placed)
    (sort : Nat)
    (layer : Probability.Tree.Layer (Children.signature children)
      (fun sort ctor => Ty.FieldsNative fields sort ctor.val) (fun _ => Step) sort) : Step :=
  fun out => do
    let (out, lanes) ← placeField sort layer.1.val layer.2.1 out .empty
    let (out, offsets) ← (List.finRange ((Children.signature children).arity sort layer.1)).foldlM
      (init := (out, (#[] : Array Nat))) fun (out, offsets) index => do
        let (out, offset) ← layer.2.2 index out
        pure (out, offsets.push offset)
    let start := wordsOf out
    let tag := base + tagBase children sort + layer.1.val
    let out := { out with bytes := Ty.pushWord out.bytes tag.toUInt64 ++ lanes }
    let out :=
      { out with
        bytes := offsets.foldl (fun bytes offset => Ty.pushWord bytes offset.toUInt64) out.bytes }
    unless wordsOf out ≤ limit do
      throw s!"a segment of at least {wordsOf out} words is past the input bound {limit}"
    pure (out, start)

mutual
/-- Append a value's lanes to `lanes`, and the records its declaration lanes
name to the segment `nodes`, each declaration's tags numbered from its entry in
`table`. -/
def place (table : Array Held) (limit : Nat) :
    (t : Ty) → t.Native → Ty.Words → ByteArray → Except String Placed
  | .product left right, (first, second), nodes, lanes =>
      do
        let (nodes, lanes) ← place table limit left first nodes lanes
        place table limit right second nodes lanes
  | .sum left right, .inl value, nodes, lanes =>
      do
        let (nodes, lanes) ← place table limit left value nodes (Ty.pushWord lanes 0)
        pure (nodes, Ty.pushZeros lanes right.lanes)
  | .sum left right, .inr value, nodes, lanes =>
      place table limit right value nodes (Ty.pushZeros (Ty.pushWord lanes 1) left.lanes)
  | .data children fields _, tree, nodes, lanes =>
      do
        let key := RePPL.Choir.Dialect.typeKey (.data children fields 0)
        let some held := table.find? (·.key == key)
          | throw s!"{key} is not in its value's table of declarations"
        let (nodes, root) ← Probability.Tree.fold (Result := fun _ => Step)
          (writeLayer limit held.base fields (Fields.placeAt table limit fields)) tree nodes
        pure (nodes, Ty.pushWord lanes root.toUInt64)
  | t, value, nodes, lanes =>
      let out := t.emit value ⟨lanes, nodes.atoms⟩
      pure ({ nodes with atoms := out.atoms }, out.bytes)
def Fields.placeAt (table : Array Held) (limit : Nat) :
    {children : Children} →
      (fields : Fields children) →
      (sort ctor : Nat) →
      Ty.FieldsNative fields sort ctor →
      Ty.Words →
      ByteArray →
      Except String Placed
  | _, .nil, _, _, _, nodes, lanes => pure (nodes, lanes)
  | _, .cons head _, 0, ctor, value, nodes, lanes =>
      FieldList.placeAt table limit head ctor value nodes lanes
  | _, .cons _ tail, sort + 1, ctor, value, nodes, lanes =>
      Fields.placeAt table limit tail sort ctor value nodes lanes
def FieldList.placeAt (table : Array Held) (limit : Nat) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      (ctor : Nat) →
      Ty.FieldListNative list ctor →
      Ty.Words →
      ByteArray →
      Except String Placed
  | _, .nil, _, _, nodes, lanes => pure (nodes, lanes)
  | _, .cons field _, 0, value, nodes, lanes => place table limit field value nodes lanes
  | _, .cons _ rest, ctor + 1, value, nodes, lanes =>
      FieldList.placeAt table limit rest ctor value nodes lanes
end

abbrev SparseMemo : Type := Std.HashMap Nat (Σ t : Ty, t.Native)

def SparseMemo.at? (memo : SparseMemo) (offset : Nat) (t : Ty) : Option t.Native :=
  match memo[offset]? with
  | some ⟨held, value⟩ => if same : held = t then some (same ▸ value) else none
  | none => none

mutual

def decodeSparseAt (table : Array Held) (atoms : Atoms) (nodes : ByteArray) (used : Nat) :
    Nat → (t : Ty) → ByteArray → Nat → SparseMemo → Except String (t.Native × Nat × SparseMemo)
  | fuel, .product left right, bytes, offset, memo => do
      let (first, offset, memo) ← decodeSparseAt table atoms nodes used fuel left bytes offset memo
      let (second, offset, memo) ← decodeSparseAt table atoms nodes used fuel right bytes offset memo
      pure ((first, second), offset, memo)
  | fuel, .sum left right, bytes, offset, memo =>
      match Ty.readWord bytes offset with
      | 0 => do
          let (value, next, memo) ←
            decodeSparseAt table atoms nodes used fuel left bytes (offset + 8) memo
          Ty.zeros bytes next right.lanes
          pure (.inl value, next + 8 * right.lanes, memo)
      | 1 => do
          Ty.zeros bytes (offset + 8) left.lanes
          let (value, next, memo) ←
            decodeSparseAt table atoms nodes used fuel right bytes (offset + 8 + 8 * left.lanes) memo
          pure (.inr value, next, memo)
      | tag => throw s!"a sum's tag lane holds {tag}"
  | fuel, .data children fields sort, bytes, offset, memo => do
      let root := (Ty.readWord bytes offset).toNat
      let memo ← readRecordSparse table atoms nodes used fuel root memo
      match memo.at? root (.data children fields sort) with
      | some tree => pure (tree, offset + 8, memo)
      | none => throw s!"a data lane holds {root}, which starts no record of sort {sort} below it"
  | _, t, bytes, offset, memo => do
      let (value, next) ← t.decodeAt atoms bytes offset
      pure (value, next, memo)

def FieldList.readSparseAt (table : Array Held) (atoms : Atoms) (nodes : ByteArray) (used : Nat) :
    Nat → {ctors : List (List Nat)} → (list : FieldList ctors) → (ctor : Nat) →
      ByteArray → Nat → SparseMemo → Except String (Ty.FieldListNative list ctor × SparseMemo)
  | _, _, .nil, _, _, _, memo => pure ((), memo)
  | fuel, _, .cons field _, 0, bytes, offset, memo => do
      let (value, _, memo) ← decodeSparseAt table atoms nodes used fuel field bytes offset memo
      pure (value, memo)
  | fuel, _, .cons _ rest, ctor + 1, bytes, offset, memo =>
      FieldList.readSparseAt table atoms nodes used fuel rest ctor bytes offset memo

def Fields.readSparseAt (table : Array Held) (atoms : Atoms) (nodes : ByteArray) (used : Nat) :
    Nat → {children : Children} → (fields : Fields children) → (sort ctor : Nat) →
      ByteArray → Nat → SparseMemo → Except String (Ty.FieldsNative fields sort ctor × SparseMemo)
  | _, _, .nil, _, _, _, _, memo => pure ((), memo)
  | fuel, _, .cons head _, 0, ctor, bytes, offset, memo =>
      FieldList.readSparseAt table atoms nodes used fuel head ctor bytes offset memo
  | fuel, _, .cons _ tail, sort + 1, ctor, bytes, offset, memo =>
      Fields.readSparseAt table atoms nodes used fuel tail sort ctor bytes offset memo

def readRecordSparse (table : Array Held) (atoms : Atoms) (nodes : ByteArray) (used : Nat) :
    Nat → Nat → SparseMemo → Except String SparseMemo
  | 0, offset, _ => throw s!"record decoding exceeded depth at {offset}"
  | fuel + 1, offset, memo => do
      if memo.contains offset then return memo
      unless offset < used do
        throw s!"the record at {offset} runs past the {used} words the segment uses"
      let tag := (Ty.readWord nodes (8 * offset)).toNat
      let some held := owner? table tag
        | throw s!"the record at {offset} holds tag {tag}, past every declaration's constructors"
      let some (sort, position) := untag held.children 0 (tag - held.base)
        | throw s!"the record at {offset} holds tag {tag}, past its declaration's constructors"
      if inside : position < (Children.ctors held.children sort).length then
        let ctor : (Children.signature held.children).Ctor sort := ⟨position, inside⟩
        let lanes := Fields.lanesAt held.fields sort position
        let kids := (Children.signature held.children).arity sort ctor
        unless offset + 1 + lanes + kids ≤ used do
          throw s!"the record at {offset} runs past the {used} words the segment uses"
        let (field, memo) ← Fields.readSparseAt table atoms nodes used fuel held.fields sort
          position nodes (8 * (offset + 1)) memo
        let kidAt (index : Nat) : Nat :=
          (Ty.readWord nodes (8 * (offset + 1 + lanes + index))).toNat
        let mut memo := memo
        for index in List.finRange kids do
          let kid := kidAt index.val
          unless kid < offset do
            throw s!"the record at {offset} holds a child at {kid}, not below it"
          memo ← readRecordSparse table atoms nodes used fuel kid memo
        let some built := Probability.Fin.optionPi fun index =>
            memo.at? (kidAt index.val)
              (.data held.children held.fields ((Children.signature held.children).childSort sort ctor index))
          | throw s!"the record at {offset} holds a child that starts no record of its sort"
        let tree : Ty.Native (.data held.children held.fields sort) := .node ctor field built
        pure (memo.insert offset ⟨.data held.children held.fields sort, tree⟩)
      else
        throw s!"the record at {offset} holds tag {tag}, past its declaration's constructors"

end

/-- One entry of a tensor whose element holds a declaration, decoded on demand
from only the records it reaches. -/
def tensorEntryAt {s : Shape} {e : Ty} (tensor : Tensor s e) (pos : Nat) :
    Except String e.Native := do
  let used := tensor.nodes.size / 8
  let (value, _, _) ← decodeSparseAt (closure e) tensor.atoms tensor.nodes used (used + 1)
    e tensor.words (8 * e.lanes * pos) {}
  pure value

/-- The entries of a tensor whose element holds a declaration, read from its own
records, in row-major order. -/
def tensorEntries {s : Shape} {e : Ty} (tensor : Tensor s e) : Except String (Array e.Native) := do
  let used := tensor.nodes.size / 8
  let memo ← readRecords (closure e) tensor.atoms tensor.nodes 0 used used 0
    (Array.replicate used none)
  let stride := 8 * e.lanes
  let count := Church.Native.entries s
  let mut out := Array.emptyWithCapacity count
  for entry in [0 : count] do
    let (value, _) ← e.decodeCarriedAt tensor.atoms memo tensor.words (stride * entry)
    out := out.push value
  pure out

/-- The tensor of `entries`, in row-major order, each entry's records placed in
the tensor's own segment. -/
def tensorOf {s : Shape} {e : Ty} (entries : Array e.Native) : Except String (Tensor s e) := do
  unless entries.size == Church.Native.entries s do
    throw s!"{entries.size} entries are not the {Church.Native.entries s} of a tensor of shape {s}"
  let table := closure e
  let (nodes, lanes) ← entries.foldlM (init := ((⟨.empty, .empty⟩ : Ty.Words), ByteArray.empty))
    fun (nodes, lanes) entry => place table (2 ^ 63) e entry nodes lanes
  pure ⟨lanes, nodes.atoms, nodes.bytes⟩

/-- Whether a value of this type crosses as lanes beside a segment, where a
tensor's element may hold a declaration: `carriable`, with a tensor's element
read as a field is. A tensor of declarations inside a field or inside another
tensor's element is refused. -/
def carriableLanes : Ty → Except String Unit
  | .product left right | .sum left right =>
      do
        carriableLanes left
        carriableLanes right
  | .tensor _ element => carriable element
  | t => carriable t

/-- `place`, with a tensor of declarations written entry by entry in row-major
order: each entry's lanes, and its records in the segment. -/
def placeLanes (table : Array Held) (limit : Nat) :
    (t : Ty) → t.Native → Ty.Words → ByteArray → Except String Placed
  | .product left right, (first, second), nodes, lanes =>
      do
        let (nodes, lanes) ← placeLanes table limit left first nodes lanes
        placeLanes table limit right second nodes lanes
  | .sum left right, .inl value, nodes, lanes =>
      do
        let (nodes, lanes) ← placeLanes table limit left value nodes (Ty.pushWord lanes 0)
        pure (nodes, Ty.pushZeros lanes right.lanes)
  | .sum left right, .inr value, nodes, lanes =>
      placeLanes table limit right value nodes (Ty.pushZeros (Ty.pushWord lanes 1) left.lanes)
  | .tensor shape element, tensor, nodes, lanes =>
      if element.declared then do
        let used := tensor.nodes.size / 8
        let held := closure element
        let memo ← readRecords held tensor.atoms tensor.nodes 0 used used 0
          (Array.replicate used none)
        let roots := (Ty.tensor shape element).rootsAt tensor.words 0
        let (nodes, moved) ← relocate held table tensor.atoms tensor.nodes 0 used memo roots nodes
        unless wordsOf nodes ≤ limit do
          throw s!"a segment of at least {wordsOf nodes} words is past the input bound {limit}"
        let out := (Ty.tensor shape element).relocateAt tensor.atoms (fun offset => moved[offset]!)
          tensor.words 0 ⟨lanes, nodes.atoms⟩
        pure ({ nodes with atoms := out.atoms }, out.bytes)
      else place table limit (.tensor shape element) tensor nodes lanes
  | t, value, nodes, lanes => place table limit t value nodes lanes

/-- `decodeCarriedAt`, with a tensor of declarations given the records its
entries reach in `segment`, moved into its own, shared records still shared. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.decodeLanesAt (table : Array Held) (atoms : Atoms) (memo : Memo)
    (segment : ByteArray) (used : Nat) : (t : Ty) → ByteArray → Nat → Except String (t.Native × Nat)
  | .product left right, bytes, offset =>
      do
        let (first, offset) ← left.decodeLanesAt table atoms memo segment used bytes offset
        let (second, offset) ← right.decodeLanesAt table atoms memo segment used bytes offset
        pure ((first, second), offset)
  | .sum left right, bytes, offset =>
      match Ty.readWord bytes offset with
      | 0 =>
          do
            let (value, next) ← left.decodeLanesAt table atoms memo segment used bytes (offset + 8)
            Ty.zeros bytes next (right.lanes)
            pure (.inl value, next + 8 * right.lanes)
      | 1 =>
          do
            Ty.zeros bytes (offset + 8) (left.lanes)
            let (value, next) ← right.decodeLanesAt table atoms memo segment used bytes
              (offset + 8 + 8 * left.lanes)
            pure (.inr value, next)
      | tag => throw s!"a sum's tag lane holds {tag}"
  | .tensor shape element, bytes, offset =>
      if element.declared then do
        for entry in [0 : Church.Native.entries shape] do
          let _ ← element.decodeCarriedAt atoms memo bytes (offset + 8 * element.lanes * entry)
        let roots := (Ty.tensor shape element).rootsAt bytes offset
        let (nodes, moved) ← relocate table (closure element) atoms segment 1 used memo roots
          ⟨.empty, .empty⟩
        let out := (Ty.tensor shape element).relocateAt atoms (fun offset => moved[offset]!) bytes
          offset ⟨.empty, nodes.atoms⟩
        pure (⟨out.bytes, out.atoms, nodes.bytes⟩,
          offset + 8 * (Church.Native.entries shape * element.lanes))
      else (Ty.tensor shape element).decodeCarriedAt atoms memo bytes offset
  | t, bytes, offset => t.decodeCarriedAt atoms memo bytes offset

end Church.Native.Nodes

namespace RePPL.Ch.Ty

open Church.Native.Nodes

def _root_.RePPL.Ch.Syntax.Type.Ty.segmentOf (nodes : Syntax.Type.Ty.Words) : ByteArray :=
  Syntax.Type.Ty.pushWord .empty (nodes.bytes.size / 8).toUInt64 ++ nodes.bytes

/-- A value's lanes and the segment of records they name, its tags numbered by
the closure of its type. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.encodeCarried (t : Syntax.Type.Ty) (value : t.Native)
    (data : Option RePPL.Choir.Dialect.Limits.DataPolicy) (atoms : Church.Native.Atoms := .empty) :
    Except String (Syntax.Type.Ty.Words × ByteArray) := do
  carriableLanes t
  let limit ← if t.declared then
    match data with
    | none => throw RePPL.Choir.Dialect.Limits.DataRefusal.missing.describe
    | some declared =>
        match declared.inputWords with
        | none => throw RePPL.Choir.Dialect.Limits.DataRefusal.unbounded.describe
        | some bound => pure bound
  else pure 0
  let bytes := 8 * t.lanes
  unless bytes < 2 ^ 63 do throw "value exceeds signed native addressing"
  let (nodes, lanes) ← placeLanes (closure t) limit t value ⟨.empty, atoms⟩
    (ByteArray.emptyWithCapacity bytes)
  pure (⟨lanes, nodes.atoms⟩, Syntax.Type.Ty.segmentOf nodes)

def _root_.RePPL.Ch.Syntax.Type.Ty.decodeCarried (t : Syntax.Type.Ty) (lanes segment : ByteArray)
    (data : Option RePPL.Choir.Dialect.Limits.DataPolicy) (atoms : Church.Native.Atoms := .empty) :
    Except String t.Native := do
  carriableLanes t
  let limit ← if t.declared then
    match data with
    | none => throw RePPL.Choir.Dialect.Limits.DataRefusal.missing.describe
    | some declared => pure declared.words
  else pure 0
  unless lanes.size == 8 * t.lanes do
    throw s!"{lanes.size} bytes are not the {t.lanes} lanes of {RePPL.Choir.Dialect.typeKey t}"
  unless 8 ≤ segment.size do throw s!"{segment.size} bytes hold no segment's header word"
  let used := (Syntax.Type.Ty.readWord segment 0).toNat
  unless used ≤ limit do throw s!"a segment of {used} words is past the input bound {limit}"
  unless segment.size == 8 * (1 + used) do
    throw s!"{segment.size} bytes are not a segment of {used} words"
  let table := closure t
  let memo ← readRecords table atoms segment 1 used used 0 (Array.replicate used none)
  let roots := t.rootsAt lanes 0
  if let some offset := unreached table segment 1 used memo roots then
    throw s!"the record at {offset} is reached by nothing"
  let (value, _) ← t.decodeLanesAt table atoms memo segment used lanes 0
  pure value

end RePPL.Ch.Ty

namespace Church.Native

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits RePPL.Choir.Writer.KeySpan RePPL.Choir.Writer

namespace Tensor

/-- An index's entry, counted in row-major order. -/
def position : (shape : Shape) → Shape.Index shape → Nat
  | [], _ => 0
  | _ :: rest, index => index.1.val * entries rest + position rest index.2

/-- The entry at an index. The default is never answered: every tensor's words
were checked when it was built. An entry that holds a declaration is read from
the tensor's own records. -/
def get {s : Shape} {e : Ty} [Inhabited e.Native] (tensor : Tensor s e) (index : Shape.Index s) :
    e.Native :=
  let pos := position s index
  if e.declared then
    match Nodes.tensorEntryAt tensor pos with
    | .ok value => value
    | .error _ => default
  else
    match e.decodeAt tensor.atoms tensor.words (8 * e.lanes * pos) with
    | .ok (value, _) => value
    | .error _ => default

/-- The words of `ofFn`. -/
private def fill {s : Shape} {e : Ty} (entry : Shape.Index s → e.Native) : Tensor s e :=
  let out := (Shape.enumerate s).foldl (fun out index => e.emit (entry index) out)
    ⟨ByteArray.emptyWithCapacity (8 * (entries s * e.lanes)), .empty⟩
  ⟨out.bytes, out.atoms, .empty⟩

/-- The tensor whose entry at each index is `entry` there, its atoms numbered
in the order its entries name them. Its element holds no declaration. -/
def ofFn {s : Shape} {e : Ty} (entry : Shape.Index s → e.Native)
    (_ : e.declared = false := by decide) : Tensor s e :=
  fill entry

/-- The tensor whose entry at each index is `entry` there, its element's
declarations' records in its own segment. Refused when an entry's type is not
`Nodes.carriable`, which is to say a tensor of declarations inside it. -/
def ofEntries {s : Shape} {e : Ty} (entry : Shape.Index s → e.Native) :
    Except String (Tensor s e) := do
  Nodes.carriable e
  Nodes.tensorOf ((Shape.enumerate s).map entry).toArray

/-- A tensor's entries written again, its atoms numbered in the order its
entries name them, so two tensors of the same entries write the same words. -/
private def renumbered {s : Shape} {e : Ty} (tensor : Tensor s e) : Ty.Words :=
  (Ty.tensor s e).emit tensor ⟨ByteArray.emptyWithCapacity tensor.words.size, .empty⟩

/-- Two tensors are equal when their entries are: their words bit for bit,
a tensor of atoms its names, each renumbered as its entries name them, and a
tensor of declarations the trees its records hold and the names its atoms
stand for. -/
@[no_expose] instance {s : Shape} {e : Ty} : BEq (Tensor s e) where
  beq left right :=
    if e.declared then
      match (Ty.tensor s e).pairsAt left.atoms right.atoms left.words 0 right.words 0 with
      | some pairs =>
          Nodes.sameRecords (Nodes.closure e) left.atoms right.atoms left.nodes right.nodes pairs
      | none => false
    else if e.holdsAtom then
      let left := renumbered left
      let right := renumbered right
      left.bytes == right.bytes && left.atoms.names == right.atoms.names
    else left.words == right.words && left.nodes == right.nodes

/-- A default tensor encodes a valid default entry at each position. A zero
word could select an empty side of a sum, so zeros alone are not a value. -/
@[no_expose] instance {s : Shape} {e : Ty} [Inhabited e.Native] : Inhabited (Tensor s e) :=
  ⟨if e.declared then (ofEntries fun _ => default).toOption.getD (fill fun _ => default)
    else fill fun _ => default⟩

/-- A tensor as a function of its index. -/
def toFn {s : Shape} {e : Ty} [Inhabited e.Native] (tensor : Tensor s e) :
    Shape.Index s → e.Native :=
  if e.declared then
    match Nodes.tensorEntries tensor with
    | .ok entries => fun index => entries[position s index]?.getD default
    | .error _ => fun _ => default
  else
    let stride := 8 * e.lanes
    fun index =>
      match e.decodeAt tensor.atoms tensor.words (stride * position s index) with
      | .ok (value, _) => value
      | .error _ => default

/-- The real tensor whose entries are `values` in row-major order, when there
are exactly `entries s` of them. -/
def ofFloatArray? {s : Shape} (values : FloatArray) : Option (Tensor s (.real .all)) :=
  if values.size == entries s then
    some
      ⟨values.foldl (fun bytes value => Ty.pushWord bytes value.toBits)
          (ByteArray.emptyWithCapacity (8 * values.size)),
        .empty, .empty⟩
  else none

/-- A real tensor's entries in row-major order. -/
def toFloatArray {s : Shape} (tensor : Tensor s (.real .all)) : FloatArray := Id.run do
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
  handle : ChurchRuntime.ProgramHandle
  /-- The bytes of workspace each call needs, fixed at compile. A program
  without a tensor needs none. -/
  workspaceBytes : Nat
  /-- The names its atom words stand for: its module's table of atoms. -/
  atoms : Atoms
  /-- The data policy the runtime reports it compiled under, or none. Its
  declared arguments are written and its declared answers read under it. -/
  data : Option DataPolicy
  /-- The words the program holds outside its code, bound to its handle when
  it was compiled. A call passes none of them. -/
  heldWords : Nat

/-- Compile a written module that the caller states has signature `s`, and
whose table of atoms is `atoms`. The native side derives the signature again
from the bytes and refuses another, and refuses a program whose argument,
answer, or workspace needs more than `budget` bytes. A module that names atoms
compiles through `Written`, which derives its table: under the empty table
here, an answer's atom is refused when it is read. -/
private def programOfCompiled (s : Signature) (atoms : Array String)
    (compiled : Except ChurchRuntime.Refusal ChurchRuntime.ProgramHandle) :
    IO (Except ChurchRuntime.Refusal (Program s)) := do
  match compiled with
  | .error refusal => return .error refusal
  | .ok handle =>
      let needs ← ChurchRuntime.needsHandle handle
      return .ok ⟨handle, needs.workspaceBytes.toNat, .ofTable atoms,
        needs.dataWords.map fun words =>
          ⟨words.toNat, needs.dataInputWords.map (·.toNat)⟩, 0⟩

/-- Compile `bytes` on the CPU by `route`. `automatic` takes words there;
a check of what the lanes do asks for `lanes`. -/
def compileBytesRefusing (bytes : ByteArray) (s : Signature)
    (budget : UInt64 := defaultWorkspaceBudget) (atoms : Array String := #[])
    (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Except ChurchRuntime.Refusal (Program s)) := do
  programOfCompiled s atoms
    (← ChurchRuntime.compileRouteHandle route .cpu bytes (typeKey s.argument) (typeKey s.answer) budget)

def compileBytes (bytes : ByteArray) (s : Signature) (budget : UInt64 := defaultWorkspaceBudget)
    (atoms : Array String := #[]) : IO (Program s) := do
  match ← compileBytesRefusing bytes s budget atoms with
  | .ok program => return program
  | .error refusal => throw refusal.toIOError

/-- The bounds a module must fit, as the runtime states them. -/
def _root_.ChurchRuntime.Capacity.limits (capacity : ChurchRuntime.Capacity) : Limits where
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
def _root_.RePPL.Choir.Dialect.Limits.Bound.outcome : Bound → UInt32
  | .nestingDepth => ChurchRuntime.Outcome.nestingDepthExceeded
  | .atoms => ChurchRuntime.Outcome.atomsExceeded
  | .lanes => ChurchRuntime.Outcome.valueLanesExceeded
  | .loopLanes => ChurchRuntime.Outcome.loopLanesExceeded
  | .typeNodes => ChurchRuntime.Outcome.typeNodesExceeded
  | .typeBytes => ChurchRuntime.Outcome.typeKeyTooLong
  | .rank => ChurchRuntime.Outcome.rankExceeded
  | .literalLanes => ChurchRuntime.Outcome.literalLanesExceeded
  | .literalBytes => ChurchRuntime.Outcome.literalBytesExceeded
  | .literalNodes => ChurchRuntime.Outcome.literalNodesExceeded
  | .literalDepth => ChurchRuntime.Outcome.literalDepthExceeded
  | .literalOperations => ChurchRuntime.Outcome.literalOperationsExceeded

/-- The refusal as an IO error. A bound's, a data policy's and the runtime's carry
the runtime's outcome as their code, so a caller that reads codes reads the same
one either way. -/
def _root_.RePPL.Choir.Writer.Written.Refusal.toIOError : Written.Refusal → IO.Error
  | .bound refusal => .otherError refusal.bound.outcome refusal.describe
  | .data refusal =>
      .otherError (match refusal with
        | .missing | .unbounded => ChurchRuntime.Outcome.dataPolicyMissing
        | .words _ => ChurchRuntime.Outcome.dataArenaLimitExceeded
        | .inputWords _ _ => ChurchRuntime.Outcome.dataInputBoundExceeded) refusal.describe
  | .native outcome message => .otherError outcome message
  | refusal => .userError refusal.describe

/-- Check `module` against `s`, the bounds the running church runtime reports
and the data policy, then write it, once (`Written.admit`). -/
def _root_.RePPL.Choir.Writer.Written.of (s : Signature) (module : Module)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : IO (Except Written.Refusal (Written s)) := do
  return Written.admit (← ChurchRuntime.capacity).limits s module data [] closureFrameBytes closureHeapBytes

def _root_.RePPL.Choir.Writer.Written.nativeRefusal {s : Signature} (written : Written s)
    (refusal : ChurchRuntime.Refusal) : Written.Refusal :=
  match refusal.uncarried with
  | some term =>
      if refusal.outcome == ChurchRuntime.Outcome.resultTypeNotCarried then
        .native refusal.outcome (uncarriedMessage written.types term.key term.start term.stop term.bytes)
      else .native refusal.outcome refusal.message
  | none => .native refusal.outcome refusal.message

def _root_.RePPL.Choir.Writer.Written.compileRefusing {s : Signature} (written : Written s)
    (budget : UInt64 := defaultWorkspaceBudget) (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Except ChurchRuntime.Refusal (Program s)) :=
  compileBytesRefusing written.bytes s budget written.atoms route

def _root_.RePPL.Choir.Writer.Written.checkedCompiled {s : Signature} (written : Written s)
    (compiled : Except ChurchRuntime.Refusal (Program s)) : Except Written.Refusal (Program s) := do
  let program ← compiled.mapError written.nativeRefusal
  written.agreesData program.data
  return program

def _root_.RePPL.Choir.Writer.Written.compile {s : Signature} (written : Written s)
    (budget : UInt64 := defaultWorkspaceBudget) (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Except Written.Refusal (Program s)) := do
  return written.checkedCompiled (← written.compileRefusing budget route)

/-- Check, write, and compile a lowered module as a program of signature `s`. -/
def compileModule (s : Signature) (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) : IO (Except Written.Refusal (Program s)) := do
  match ← Written.of s module data closureFrameBytes closureHeapBytes with
  | .ok written => written.compile budget route
  | .error refusal => return .error refusal

/-- Check, write, and compile a lowered module as a program of signature `s`,
throwing its refusal. -/
def compileAs (s : Signature) (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) : IO (Program s) := do
  match ← compileModule s module budget data closureFrameBytes closureHeapBytes route with
  | .ok program => return program
  | .error refusal => throw refusal.toIOError

/-- Compile a previously written module whose argument is a pair, bind `held` as
the words of the pair's first part, and answer a program of signature `s`, whose
calls pass the second part alone. -/
def compileHoldingWritten (first second : Ty) (s : Signature)
    (written : Written ⟨.product first second, s.answer⟩) (held : ByteArray)
    (budget : UInt64 := defaultWorkspaceBudget) : IO (Program s) := do
  unless second.lanes = s.argument.lanes do
    throw (IO.userError
      s!"the lanes of {typeKey second} are not the lanes of {typeKey s.argument}")
  let whole : Signature := ⟨.product first second, s.answer⟩
  let compiled ← programOfCompiled whole written.atoms
    (← ChurchRuntime.compileHoldingHandle written.bytes (typeKey whole.argument)
      (typeKey whole.answer) budget)
  let program ← match written.checkedCompiled compiled with
    | .ok program => pure program
    | .error refusal => throw refusal.toIOError
  ChurchRuntime.holdHandle program.handle held
  return ⟨program.handle, program.workspaceBytes, program.atoms, program.data, held.size / 8⟩

/-- Check, write, and compile a lowered module whose argument is a pair, bind
`held` as the words of the pair's first part, and answer a program of signature
`s`, whose calls pass the second part alone. `first` and `second` are the two
parts' types, and the second crosses in the lanes of `s`'s argument. The words
are admitted once, here, and the runtime keeps them until the program is
released, so a call's time does not depend on them. The program is converted
word by word and runs on the CPU backend. The caller states that the words are
the values the module's law is read at. -/
def compileHolding (first second : Ty) (s : Signature) (module : Module) (held : ByteArray)
    (budget : UInt64 := defaultWorkspaceBudget) (data : Option DataPolicy := none)
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : IO (Program s) := do
  unless second.lanes = s.argument.lanes do
    throw (IO.userError
      s!"the lanes of {typeKey second} are not the lanes of {typeKey s.argument}")
  let whole : Signature := ⟨.product first second, s.answer⟩
  let written ← match ← Written.of whole module data closureFrameBytes closureHeapBytes with
    | .ok written => pure written
    | .error refusal => throw refusal.toIOError
  compileHoldingWritten first second s written held budget

/-- Check, write, and compile a lowered module at its own signature. -/
def compile (module : Module) (budget : UInt64 := defaultWorkspaceBudget)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : IO (Program module.signature) :=
  compileAs module.signature module budget data closureFrameBytes closureHeapBytes

/-- A zeroed workspace of exactly the bytes each call of `program` needs. -/
def Program.workspace {s : Signature} (program : Program s) : IO ByteArray :=
  if program.workspaceBytes == 0 then pure .empty else ChurchRuntime.workspaceHandle program.handle

/-- Workspace for an encoded argument. A declared argument needs room for
the records in its segment in addition to the program's fixed storage. -/
def Program.workspaceFor {s : Signature} (program : Program s) (segment : ByteArray) : IO ByteArray :=
  if s.argument.declared then
    ChurchRuntime.dataWorkspaceHandle program.handle (segment.size / 8).toUInt64
  else program.workspace

/-- Call a program over caller-owned words, one per lane, and answer the
answer's words and the workspace. `answer` and `workspace` are written in
place when the caller holds their only references, so a caller in a loop
passes back what the last call answered and allocates neither again. A
workspace smaller than `program.workspaceBytes` is refused. -/
def Program.callBuffers {s : Signature} (program : Program s)
    (arguments answer workspace : ByteArray) : IO (ByteArray × ByteArray) :=
  ChurchRuntime.callHandle program.handle arguments answer workspace

/-- Call with the words and segment from `Program.carried`. A declaration in
the argument selects the data entry. Otherwise the segment is unused.
Start with `program.workspaceFor segment`, then pass the answer and workspace
back as in `callBuffers`. Read a declared result with `readCarried` or
`readCarriedWords` before reusing the workspace. -/
def Program.callCarriedBuffers {s : Signature} (program : Program s)
    (arguments segment answer workspace : ByteArray) : IO (ByteArray × ByteArray) :=
  if s.argument.declared then
    ChurchRuntime.callDataHandle program.handle arguments segment answer workspace
  else program.callBuffers arguments answer workspace

/-- Call a program over caller-owned words, one per lane, and answer the
answer's words. `answer` is written in place when the caller holds its only
reference. Each call allocates the workspace the program needs; a caller that
reuses one calls `callBuffers`. -/
def Program.callLanes {s : Signature} (program : Program s) (arguments : ByteArray)
    (answer : ByteArray := .empty) : IO ByteArray := do
  let (answer, _) ← program.callBuffers arguments answer (← program.workspace)
  return answer

/-- The data arena's used words in the workspace a call of `program` left. -/
def Program.arenaUsed {s : Signature} (program : Program s) (workspace : ByteArray) : IO UInt64 :=
  ChurchRuntime.arenaUsedHandle program.handle workspace

/-- What one completed call of a program answering a declaration came to. -/
inductive Completed where
  /-- The arena or a loop bound ran out, which is missing mass. No image was read. -/
  | missing
  /-- The image of the answer's root, `[used, root, nodes]`, which `Church.Image`
  reads. It is the holder's own and survives the workspace's next call. -/
  | held (image : ByteArray)
  /-- The answer could not be read. This is an observation failure, never mass. -/
  | unobserved (why : IO.Error)

/-- Call a program once and read what that call left, under the declaration `key`
that its answer names. A call refused before or during its run throws, so no read
sees the workspace an earlier call left. It answers the answer's words and the
workspace for the next call, as `callBuffers` does. The loop a benchmark times
never enters Lean, so this holds no clock. -/
def Program.complete {s : Signature} (program : Program s) (key : Ty)
    (narrowing : ChurchRuntime.Narrowing) (arguments answer workspace : ByteArray) :
    IO (Completed × ByteArray × ByteArray) := do
  let (read, answer, workspace) ← ChurchRuntime.completeHandle program.handle (typeKey key)
    narrowing arguments answer workspace
  let completed := match read with
    | .ok none => .missing
    | .ok (some image) => .held image
    | .error why => .unobserved why
  return (completed, answer, workspace)

/-- Encode an argument for `callCarriedBuffers`. Keep the returned words'
atom table for decoding answers. -/
def Program.carried {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO (Ty.Words × ByteArray) :=
  match s.argument.encodeCarried argument program.data program.atoms with
  | .ok carried => pure carried
  | .error message => throw (IO.userError s!"the argument was refused before the call: {message}")

/-- Save a successful call's answer, including any records in its workspace.
The resulting lanes and segment survive later calls. -/
def Program.readCarriedWords {s : Signature} (program : Program s) (bytes workspace : ByteArray)
    (narrowing : ChurchRuntime.Narrowing := .rounded) : IO (ByteArray × ByteArray) :=
  if s.answer.declared then ChurchRuntime.captureSegmentHandle program.handle narrowing bytes workspace
  else pure (bytes, Ty.pushWord .empty 0)

def Program.readCarried {s : Signature} (program : Program s) (bytes workspace : ByteArray)
    (atoms : Atoms) : IO s.answer.Native := do
  let (lanes, segment) ← program.readCarriedWords bytes workspace
  match s.answer.decodeCarried lanes segment program.data atoms with
  | .ok value => pure value
  | .error message => throw (IO.userError s!"the church runtime answered {message}")

/-- An argument's words under the program's table of atoms, refused here, before
any call, when its type crosses as no typed value. -/
def Program.words {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO Ty.Words :=
  match s.argument.encode argument program.atoms with
  | .ok words => pure words
  | .error message => throw (IO.userError s!"the argument was refused before the call: {message}")

/-- Execute a compiled `Program s` once on `argument`, encoding input atoms
under the program's atom table and decoding the returned answer using the
process RNG.

**Obligations.** Raises an `IO.userError` if argument encoding fails, the
native runtime refuses the call, or answer decoding fails; for parallel or
reproducible independent streams prefer `Program.callChain` or `Program.foldChain`.

**Surface spelling.** `let draw ← prog.call arg`. -/
def Program.call {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO s.answer.Native := do
  if s.argument.declared || s.answer.declared then
    let (words, segment) ← program.carried argument
    let workspace ← program.workspaceFor segment
    let (bytes, workspace) ← program.callCarriedBuffers words.bytes segment .empty workspace
    program.readCarried bytes workspace words.atoms
  else
    let words ← program.words argument
    let bytes ← program.callLanes words.bytes
    match s.answer.decode bytes words.atoms with
    | .ok value => pure value
    | .error message => throw (IO.userError s!"the church runtime answered {message}")

/-- The data arena words one call of `program` on `argument` uses. -/
def Program.usedOn {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO UInt64 := do
  let (words, segment) ← program.carried argument
  let (_, workspace) ← program.callCarriedBuffers words.bytes segment .empty (← program.workspaceFor segment)
  program.arenaUsed workspace

/-- One chain's generator state: 32 bytes a call draws from and advances. A
chain's draws are a function of its seed and index alone, so calls on distinct
chains may run on any threads, each with its own workspace. Two chains that
share one state are one chain: each call copies a shared state and advances the
copy, and the caller keeps the state the call answers. -/
structure ChainState where
  private mk ::
  bytes : ByteArray

/-- Construct an explicit, isolated `ChainState` at jump stream `index` of
`seed`: stream `0` matches `reseed seed`, and stream `k` jumps `k × 2^128`
steps ahead so distinct chains draw non-overlapping random sequences.

**Obligations.** Refuses `index ≥ 65536` with an `IO` error; callers must thread
the returned `ChainState` forward to advance the stream.

**Surface spelling.** `let chain ← Church.Native.seedChain 42 0`. -/
def seedChain (seed : UInt64) (index : UInt64 := 0) : IO ChainState :=
  return ⟨← ChurchRuntime.seedChainBytes seed index⟩

/-- The chain one jump past `chain`, as `seedChain` places chain `k + 1` past
chain `k`. -/
def ChainState.next (chain : ChainState) : IO ChainState :=
  return ⟨← ChurchRuntime.nextChainBytes chain.bytes⟩

def ChainState.wordOn (chain : ChainState) : IO (UInt64 × ChainState) := do
  let (word, after) ← ChurchRuntime.wordOnBytes chain.bytes
  return (word, ⟨after⟩)

/-- Continue from the exact generator state left by an interrupted call. -/
def _root_.ChurchRuntime.ChainStop.chain (stop : ChurchRuntime.ChainStop) : ChainState :=
  ⟨stop.bytes⟩

/-- Encode once and allocate the workspace for calls with reusable buffers.
A scalar call needs no segment. -/
def Program.prepare {s : Signature} (program : Program s) (argument : s.argument.Native) :
    IO (Ty.Words × ByteArray × ByteArray) := do
  let (words, segment) ← if s.argument.declared || s.answer.declared then
    program.carried argument
  else
    pure (← program.words argument, ByteArray.empty)
  return (words, segment, ← program.workspaceFor segment)

/-- Keep the completed call's state if reading or consuming its answer fails. -/
@[inline] def ChainState.observe {α : Type} (chain : ChainState) (answer workspace : ByteArray)
    (action : IO α) : ChurchRuntime.ChainIO α :=
  EIO.adapt (fun reason => .stopped ⟨reason, answer, workspace, chain.bytes⟩) action

/-- Call a program over caller-owned words drawing from `chain`, and answer the
answer's words, the workspace, and the chain where the call left it. Each is
written in place when the caller holds its only reference. -/
def Program.callChainBuffers {s : Signature} (program : Program s)
    (arguments answer workspace : ByteArray) (chain : ChainState) :
    ChurchRuntime.ChainIO (ByteArray × ByteArray × ChainState) := do
  let (answer, workspace, bytes) ← ChurchRuntime.callChainHandle program.handle arguments answer
    workspace chain.bytes
  return (answer, workspace, ⟨bytes⟩)

/-- Call a program taking declared data over caller-owned words and segment
drawing from `chain`, reusing `answer`, `workspace`, and `chain` in place. -/
def Program.callChainDataBuffers {s : Signature} (program : Program s)
    (arguments segment answer workspace : ByteArray) (chain : ChainState) :
    ChurchRuntime.ChainIO (ByteArray × ByteArray × ChainState) := do
  let (answer, workspace, bytes) ← ChurchRuntime.callChainDataHandle program.handle arguments
    segment answer workspace chain.bytes
  return (answer, workspace, ⟨bytes⟩)

/-- Call with the same buffers as `callCarriedBuffers`, drawing from `chain`.
Pass the returned chain to the next call to advance the stream. -/
def Program.callChainCarriedBuffers {s : Signature} (program : Program s)
    (arguments segment answer workspace : ByteArray) (chain : ChainState) :
    ChurchRuntime.ChainIO (ByteArray × ByteArray × ChainState) :=
  if s.argument.declared then program.callChainDataBuffers arguments segment answer workspace chain
  else program.callChainBuffers arguments answer workspace chain

/-- Execute a compiled `Program s` once drawing exclusively from explicit
`chain : ChainState`, returning both the decoded answer and the updated chain
state without touching global RNG state.

**Obligations.** Thread the returned `ChainState` into subsequent calls (reusing
the same `ChainState` replays identical draws). To resume after failure, match
`← (prog.callChain arg chain).toBaseIO`. A `.refused` error precedes entry.
A `.stopped stop` error supplies `stop.reason`, `stop.chain`, `stop.answer`
and `stop.workspace`. Binding directly in `IO` throws the reason.

**Surface spelling.** `let (draw, chain) ← prog.callChain arg chain`. -/
def Program.callChain {s : Signature} (program : Program s) (argument : s.argument.Native)
    (chain : ChainState) : ChurchRuntime.ChainIO (s.answer.Native × ChainState) := do
  let (words, segment, workspace) ← ChurchRuntime.ChainIO.before (program.prepare argument)
  let (bytes, workspace, after) ← program.callChainCarriedBuffers words.bytes segment .empty workspace chain
  let value ← after.observe bytes workspace do
    if s.argument.declared || s.answer.declared then
      program.readCarried bytes workspace words.atoms
    else
      match s.answer.decode bytes words.atoms with
      | .ok value => pure value
      | .error message => throw (IO.userError s!"the church runtime answered {message}")
  return (value, after)

end Church.Native

namespace Church.Native

def compileBytesRouteRefusing (route : ChurchRuntime.CompileRoute)
    (backend : ChurchRuntime.CompileBackend) (bytes : ByteArray) (s : RePPL.Choir.Dialect.Signature)
    (budget : UInt64 := defaultWorkspaceBudget) (atoms : Array String := #[]) :
    IO (Except ChurchRuntime.Refusal (Program s)) := do
  programOfCompiled s atoms
    (← ChurchRuntime.compileRouteHandle route backend bytes (RePPL.Choir.Dialect.typeKey s.argument)
      (RePPL.Choir.Dialect.typeKey s.answer) budget)

def compileBytesProfileRefusing (route : ChurchRuntime.CompileRoute)
    (backend : ChurchRuntime.CompileBackend)
    (precision : ChurchRuntime.CompilePrecision := .default)
    (held stateful : Bool := false)
    (bytes : ByteArray) (s : RePPL.Choir.Dialect.Signature)
    (budget : UInt64 := defaultWorkspaceBudget) (atoms : Array String := #[]) :
    IO (Except ChurchRuntime.Refusal (Program s)) := do
  programOfCompiled s atoms
    (← ChurchRuntime.compileProfileHandle route backend precision held stateful bytes
      (RePPL.Choir.Dialect.typeKey s.argument) (RePPL.Choir.Dialect.typeKey s.answer) budget)

def _root_.RePPL.Choir.Writer.Written.compileRouteRefusing {s : RePPL.Choir.Dialect.Signature}
    (written : RePPL.Choir.Writer.Written s) (route : ChurchRuntime.CompileRoute)
    (backend : ChurchRuntime.CompileBackend) (budget : UInt64 := defaultWorkspaceBudget) :
    IO (Except ChurchRuntime.Refusal (Program s)) :=
  compileBytesRouteRefusing route backend written.bytes s budget written.atoms

def _root_.RePPL.Choir.Writer.Written.compileProfileRefusing {s : RePPL.Choir.Dialect.Signature}
    (written : RePPL.Choir.Writer.Written s) (route : ChurchRuntime.CompileRoute)
    (backend : ChurchRuntime.CompileBackend)
    (precision : ChurchRuntime.CompilePrecision := .default)
    (held stateful : Bool := false) (budget : UInt64 := defaultWorkspaceBudget) :
    IO (Except ChurchRuntime.Refusal (Program s)) :=
  compileBytesProfileRefusing route backend precision held stateful written.bytes s budget
    written.atoms

def compileHoldingProfileWritten (first second : RePPL.Ch.Syntax.Type.Ty)
    (s : RePPL.Choir.Dialect.Signature)
    (written : RePPL.Choir.Writer.Written ⟨.product first second, s.answer⟩) (held : ByteArray)
    (route : ChurchRuntime.CompileRoute := .automatic)
    (backend : ChurchRuntime.CompileBackend := .cpu)
    (precision : ChurchRuntime.CompilePrecision := .default)
    (budget : UInt64 := defaultWorkspaceBudget) : IO (Program s) := do
  unless second.lanes = s.argument.lanes do
    throw (IO.userError
      s!"the lanes of {RePPL.Choir.Dialect.typeKey second} are not the lanes of {RePPL.Choir.Dialect.typeKey s.argument}")
  let whole : RePPL.Choir.Dialect.Signature := ⟨.product first second, s.answer⟩
  let compiled ← programOfCompiled whole written.atoms
    (← ChurchRuntime.compileProfileHandle route backend precision true false written.bytes
      (RePPL.Choir.Dialect.typeKey whole.argument) (RePPL.Choir.Dialect.typeKey whole.answer)
      budget)
  let program ← match written.checkedCompiled compiled with
    | .ok program => pure program
    | .error refusal => throw refusal.toIOError
  ChurchRuntime.holdHandle program.handle held
  return ⟨program.handle, program.workspaceBytes, program.atoms, program.data, held.size / 8⟩

def compileStateProfileWritten (stateTy argumentTy stepAnswerTy : RePPL.Ch.Syntax.Type.Ty)
    (written : RePPL.Choir.Writer.Written ⟨.product stateTy argumentTy, .product stateTy stepAnswerTy⟩)
    (initialState : ByteArray)
    (route : ChurchRuntime.CompileRoute := .automatic)
    (backend : ChurchRuntime.CompileBackend := .cpu)
    (precision : ChurchRuntime.CompilePrecision := .default)
    (budget : UInt64 := defaultWorkspaceBudget) :
    IO (Program ⟨argumentTy, stepAnswerTy⟩) := do
  let whole : RePPL.Choir.Dialect.Signature :=
    ⟨.product stateTy argumentTy, .product stateTy stepAnswerTy⟩
  let compiled ← programOfCompiled whole written.atoms
    (← ChurchRuntime.compileProfileHandle route backend precision true true written.bytes
      (RePPL.Choir.Dialect.typeKey whole.argument) (RePPL.Choir.Dialect.typeKey whole.answer)
      budget)
  let program ← match written.checkedCompiled compiled with
    | .ok program => pure program
    | .error refusal => throw refusal.toIOError
  ChurchRuntime.holdHandle program.handle initialState
  return ⟨program.handle, program.workspaceBytes, program.atoms, program.data, initialState.size / 8⟩

def Program.rebindState {s : RePPL.Choir.Dialect.Signature} (program : Program s)
    (words : ByteArray) : IO Unit :=
  ChurchRuntime.rebindStateHandle program.handle words

def Program.readState {s : RePPL.Choir.Dialect.Signature} (program : Program s)
    (wordsCapacity : UInt64) : IO ByteArray :=
  ChurchRuntime.readStateHandle program.handle wordsCapacity

def Program.stateSlotCount {s : RePPL.Choir.Dialect.Signature} (program : Program s) : IO UInt64 :=
  ChurchRuntime.stateSlotCountHandle program.handle

def Program.stateSlotWords {s : RePPL.Choir.Dialect.Signature} (program : Program s)
    (slotIndex : UInt64) : IO UInt64 :=
  ChurchRuntime.stateSlotWordsHandle program.handle slotIndex

def Program.rebindStateSlot {s : RePPL.Choir.Dialect.Signature} (program : Program s)
    (slotIndex : UInt64) (words : ByteArray) : IO Unit :=
  ChurchRuntime.rebindStateSlotHandle program.handle slotIndex words

def Program.readStateSlot {s : RePPL.Choir.Dialect.Signature} (program : Program s)
    (slotIndex wordsCapacity : UInt64) : IO ByteArray :=
  ChurchRuntime.readStateSlotHandle program.handle slotIndex wordsCapacity

end Church.Native

attribute [api execution]
  ChurchRuntime.randomProfileHandle
  Church.Native.Program.call
  Church.Native.seedChain
  Church.Native.Program.callChain
