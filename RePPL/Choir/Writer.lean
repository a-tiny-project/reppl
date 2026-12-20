module
public import RePPL.Choir.Dialect.Limits
public import RePPL.Choir.Dialect

import RePPL.Choir.Lower
meta import Trust.Claim
public import Std.Data.HashMap
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.DocString.Links
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.DocString.Links
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! A writer for Choir's bytecode container, version 13.

The format is `lib/compiler/choir/src/bytecode/bytecode.zig`, not the generic primitive
codec under `lib/compiler/choir/src/serialization/binary/`, which defines no container
and carries no version. A container is a 40-byte header, a section table of
24-byte entries, and the sections themselves:

    magic "SLIRBC1\0"      8 bytes
    version               u32 little-endian, 13
    endianness            u8, 1
    pointer size          u8, 8
    flags                 u16, 0
    section table offset  u64, 40
    section count         u64, 6
    file hash             u64, 0

Choir writes the file hash as zero and never reads it back, so a writer that
also writes zero is not skipping a checksum it owes. `minimum_readable_version`
and `maximum_readable_version` are both 13, so version 13 is the only version
any Choir reader in the tree accepts, and there is no compatibility matrix to
mirror.

Six sections follow, in this order and identified by kind: strings (1),
dialects (2), types (3), attributes (4), locations (5), and the module itself
(6). Choir writes a seventh, resources (7), only when there are resources; a
lowered program has none.

## Why the tables have to be built in Choir's order

Ids into the string, dialect, type, and attribute tables are positions. Each
reference must use the position its writer assigned to the intended entry.
Choir's `collectOperationTables` and `collect` below visit entries in the same
order so their canonical containers can be compared byte for byte. That check
establishes representation stability. It does not establish semantic equality:
a consistently permuted table and its references may preserve the program,
while matching bytes alone cannot validate a reader's interpretation.

One consequence worth naming: interning a type interns strings, because a
dialect type's dialect name, type name, and parameter key are all strings. So
the string table's contents depend on the order types are first seen in, and
the walk below cannot be reordered for convenience.
-/

set_option autoImplicit false

namespace RePPL.Choir.Writer

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- The version this writer produces, and the only version Choir reads. -/
def formatVersion : Nat := 13

/-! ### Two sinks

The writer emits `Bytes`, the free sink: pieces of bytes and their appends.
Two interpretations read it. `Bytes.toList` gives the `List UInt8` the
runtime compiles. `Bytes.toNat` gives a `NatBytes`, a length beside a
little-endian `Nat`, whose append is one shift and one addition, which the
kernel computes with GMP. A kernel check of the written bytes runs the second;
`writeNat_eq` relates it to the first once, for every module. -/

/-- Bytes as the writer emits them, before either interpretation. -/
inductive Bytes where
  | list (values : List UInt8)
  | append (left right : Bytes)
  deriving Inhabited

namespace Bytes

def empty : Bytes := .list []

instance : Append Bytes := ⟨.append⟩

/-- Flatten onto `rest`, right to left, so each byte is copied once however
the appends nest. -/
def toListOnto : Bytes → List UInt8 → List UInt8
  | .list values, rest => values ++ rest
  | .append left right, rest => left.toListOnto (right.toListOnto rest)

def toList (bytes : Bytes) : List UInt8 := bytes.toListOnto []

theorem toListOnto_eq (bytes : Bytes) (rest : List UInt8) :
    bytes.toListOnto rest = bytes.toList ++ rest := by
  induction bytes generalizing rest with
  | list values => simp [toListOnto, toList]
  | append left right ihl ihr =>
      show left.toListOnto (right.toListOnto rest) = left.toListOnto (right.toListOnto []) ++ rest
      rw [ihl, ihl (right.toListOnto []), ihr, ihr []]
      simp

@[simp] theorem toList_list (values : List UInt8) : (Bytes.list values).toList = values := by
  simp [toList, toListOnto]

@[simp] theorem toList_append (left right : Bytes) :
    (left.append right).toList = left.toList ++ right.toList := by
  show left.toListOnto (right.toListOnto []) = _
  rw [toListOnto_eq]
  rfl

def flatMap {α : Type} (piece : α → Bytes) : List α → Bytes
  | [] => empty
  | item :: rest => piece item ++ flatMap piece rest

end Bytes

/-- Bytes as a count and a little-endian `Nat`. -/
structure NatBytes where
  length : Nat
  value : Nat
  deriving DecidableEq, Repr

namespace NatBytes

def append (left right : NatBytes) : NatBytes :=
  ⟨left.length + right.length, left.value + (right.value <<< (8 * left.length))⟩

instance : Append NatBytes := ⟨append⟩

def ofListAux : List UInt8 → Nat → Nat → NatBytes
  | [], length, value => ⟨length, value⟩
  | byte :: rest, length, value =>
      ofListAux rest (length + 1) (value + (byte.toNat <<< (8 * length)))

/-- The bytes of a list, tail-recursively, so that the kernel can relate a
long literal without deep recursion. -/
def ofList (values : List UInt8) : NatBytes := ofListAux values 0 0

theorem append_assoc (a b c : NatBytes) : a ++ b ++ c = a ++ (b ++ c) := by
  show append (append a b) c = append a (append b c)
  simp only [append, mk.injEq, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add, Nat.add_mul]
  constructor
  · omega
  · ac_rfl

theorem nil_append (bytes : NatBytes) : ⟨0, 0⟩ ++ bytes = bytes := by
  cases bytes
  show append _ _ = _
  simp [append]

theorem ofListAux_eq (values : List UInt8) (length value : Nat) :
    ofListAux values length value = ⟨length, value⟩ ++ ofListAux values 0 0 := by
  induction values generalizing length value with
  | nil => show _ = append _ _; simp [ofListAux, append]
  | cons byte rest ih =>
      simp only [ofListAux, Nat.zero_add, Nat.mul_zero, Nat.shiftLeft_zero]
      rw [ih (length + 1), ih 1, ← append_assoc]
      rfl

theorem ofList_cons (byte : UInt8) (values : List UInt8) :
    ofList (byte :: values) = ⟨1, byte.toNat⟩ ++ ofList values := by
  simp only [ofList, ofListAux, Nat.zero_add, Nat.mul_zero, Nat.shiftLeft_zero]
  exact ofListAux_eq values 1 byte.toNat

theorem ofList_append (left right : List UInt8) :
    ofList (left ++ right) = ofList left ++ ofList right := by
  induction left with
  | nil => exact (nil_append _).symm
  | cons byte rest ih => rw [List.cons_append, ofList_cons, ih, ofList_cons, append_assoc]

theorem length_ofList (values : List UInt8) : (ofList values).length = values.length := by
  induction values with
  | nil => rfl
  | cons byte rest ih => rw [ofList_cons]; show 1 + _ = _; simp [ih, Nat.add_comm]

/-- A `NatBytes` names one list, so a check of it speaks for the list. -/
theorem ofList_injective {left right : List UInt8} (same : ofList left = ofList right) :
    left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons _ _ => simpa [length_ofList] using congrArg length same
  | cons byte rest ih =>
      cases right with
      | nil => simpa [length_ofList] using congrArg length same
      | cons byte' rest' =>
          rw [ofList_cons, ofList_cons] at same
          have lengths := congrArg length same
          have values := congrArg value same
          simp only [HAppend.hAppend, Append.append, append, Nat.shiftLeft_eq,
            Nat.mul_one] at lengths values
          have low := byte.toNat_lt
          have low' := byte'.toNat_lt
          have bytes : byte.toNat = byte'.toNat := by omega
          have tails : ofList rest = ofList rest' := by
            cases tail : ofList rest; cases tail' : ofList rest'
            simp only [tail, tail'] at lengths values
            simp only [mk.injEq]; constructor <;> omega
          rw [UInt8.toNat_inj.mp bytes, ih tails]

end NatBytes

/-- The second interpretation, a homomorphism from the free sink. -/
def Bytes.toNat : Bytes → NatBytes
  | .list values => NatBytes.ofList values
  | .append left right => left.toNat ++ right.toNat

/-- `NatBytes.ofList` is a homomorphism of sinks, so the two interpretations agree. -/
theorem Bytes.toNat_eq (bytes : Bytes) : NatBytes.ofList bytes.toList = bytes.toNat := by
  induction bytes with
  | list values => simp [toNat]
  | append left right ihl ihr => rw [toList_append, NatBytes.ofList_append, ihl, ihr, toNat]

/-- The count of bytes, which the container's offsets need. The kernel reads it
off the Nat reading, which it computes anyway; compiled code counts the pieces. -/
def Bytes.size (bytes : Bytes) : Nat := bytes.toNat.length

def Bytes.count : Bytes → Nat
  | .list values => values.length
  | .append left right => left.count + right.count

theorem Bytes.size_eq_length (bytes : Bytes) : bytes.size = bytes.toList.length := by
  rw [size, ← toNat_eq, NatBytes.length_ofList]

@[csimp] theorem Bytes.size_eq_count : @Bytes.size = @Bytes.count := by
  funext bytes
  rw [size_eq_length]
  induction bytes <;> simp_all [count]

/-- Push the bytes after `out`, left to right, each once. -/
def Bytes.writeInto : Bytes → ByteArray → ByteArray
  | .list values, out => values.foldl ByteArray.push out
  | .append left right, out => right.writeInto (left.writeInto out)

/-- The bytes as one flat array, reserved at their count, with no list of all
of them in between. This is the reading the runtime compiles; `toList` is the
one proofs read, and `toByteArray_eq` says they agree. -/
def Bytes.toByteArray (bytes : Bytes) : ByteArray :=
  bytes.writeInto (ByteArray.emptyWithCapacity bytes.count)

theorem Bytes.foldl_push_data (values : List UInt8) (out : ByteArray) :
    (values.foldl ByteArray.push out).data = out.data ++ values.toArray := by
  induction values generalizing out with
  | nil => simp
  | cons value rest ih =>
      rw [List.foldl_cons, ih]
      cases out
      simp [ByteArray.push]

theorem Bytes.writeInto_data (bytes : Bytes) (out : ByteArray) :
    (bytes.writeInto out).data = out.data ++ bytes.toList.toArray := by
  induction bytes generalizing out with
  | list values => simp [writeInto, foldl_push_data]
  | append left right ihl ihr =>
      show (right.writeInto (left.writeInto out)).data = _
      rw [ihr, ihl, toList_append]
      simp [Array.append_assoc]

theorem Bytes.toByteArray_data (bytes : Bytes) : bytes.toByteArray.data = bytes.toList.toArray := by
  simp [toByteArray, writeInto_data, ByteArray.emptyWithCapacity] <;> rfl

/-- The flat array holds exactly the bytes the list reading gives. -/
theorem Bytes.toByteArray_eq (bytes : Bytes) : bytes.toByteArray = ⟨bytes.toList.toArray⟩ := by
  rw [← bytes.toByteArray_data]

/-! ### Variable-length integers -/

/-- Unsigned LEB128, seven bits per byte, high bit set on every byte but the
last. `fuel` bounds the recursion; the value shrinks by a factor of 128 each
step, so `value + 1` is always enough. -/
def ulebAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
      let byte := value % 128
      let rest := value / 128
      if rest == 0 then [UInt8.ofNat byte] else UInt8.ofNat (byte + 128) :: ulebAux fuel rest

/-- Unsigned LEB128. -/
def uleb (value : Nat) : Bytes := .list (ulebAux (value + 1) value)

/-- Signed LEB128, in Choir's formulation: stop when the remaining value is
the sign extension of the byte just written. Euclidean division gives a
remainder in `[0, 128)` and a quotient that arithmetic-shifts correctly for
negative values, so `-1` writes as the single byte `0x7f`. -/
def slebAux : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
      let byte := (value.emod 128).toNat
      let rest := value.ediv 128
      let signBit := byte &&& 64 != 0
      if (rest == 0 && !signBit) || (rest == -1 && signBit) then [UInt8.ofNat byte]
      else UInt8.ofNat (byte + 128) :: slebAux fuel rest

/-- Signed LEB128. Ten bytes carry the whole of a 64-bit value. -/
def sleb (value : Int) : Bytes := .list (slebAux 10 value)

/-- Little-endian fixed-width integers, as the header and section table use
them. -/
def fixedAux (width : Nat) (value : Nat) : List UInt8 :=
  match width with
  | 0 => []
  | next + 1 => UInt8.ofNat (value % 256) :: fixedAux next (value / 256)

def fixed (width : Nat) (value : Nat) : Bytes := .list (fixedAux width value)

/-- A length-prefixed byte string, which is how Choir writes every name. -/
def bytes (value : String) : Bytes :=
  let encoded := value.toByteArray.toList
  uleb encoded.length ++ Bytes.list encoded

/-! ### Real literals as doubles

The IR keeps each real literal exact, as the numerator and denominator the
semantics reads back. The code generator computes with doubles, so the
container carries the double nearest each literal, and this is the one place
it rounds. The rounding is integer arithmetic on the exact rational: no float
operation runs, so it is the same on every host. -/

/-- The quotient and remainder of `n · 2^shift / d`, for a shift of either sign. -/
def scaledDiv (n d : Nat) (shift : Int) : Nat × Nat :=
  let top := if 0 ≤ shift then n <<< shift.toNat else n
  let bottom := if 0 ≤ shift then d else d <<< (-shift).toNat
  (top / bottom, top % bottom)

/-- Round a quotient half to even, given its remainder and divisor. -/
def roundEven (quotient remainder divisor : Nat) : Nat :=
  if 2 * remainder < divisor then quotient
  else if divisor < 2 * remainder then quotient + 1
  else if quotient % 2 == 0 then quotient
  else quotient + 1

/-- The number of bits of `n`, the least `k` with `n < 2^k`. Doubling finds a
power of two past `n`, then halving the window between it and the last one
below finds `k`: each phase takes at most 64 steps, which covers any `n` of
fewer than 2^64 bits. -/
def bitLength (n : Nat) : Nat :=
  let rec grow : Nat → Nat → Nat
    | 0, bound => bound
    | fuel + 1, bound => if n >>> bound = 0 then bound else grow fuel (2 * bound)
  let rec narrow : Nat → Nat → Nat → Nat
    | 0, _, high => high
    | fuel + 1, low, high =>
        if high ≤ low + 1 then high
        else
          let middle := (low + high) / 2
          if n >>> middle = 0 then narrow fuel low middle else narrow fuel middle high
  if n = 0 then 0 else
    let high := grow 64 1
    narrow 64 (high / 2) high

/-- Round a rational number with positive denominator to binary64 and return
its bits. Break ties toward an even significand and return `none` on overflow.

Let `e` be the difference between the bit lengths of the absolute numerator
and denominator. The magnitude of a nonzero quotient lies between `2^(e-1)`
and `2^(e+1)`, so a normal result needs a shift of `52 - e` or one more for a
53-bit significand. For a subnormal result we count units of `2^-1074`.
Rounding up to `2^52` such units gives the smallest normal number, whose bit
pattern is precisely `2^52`. -/
def doubleBits (num : Int) (den : Nat) : Option UInt64 :=
  let n := num.natAbs
  let d := den
  let sign : Nat := if num < 0 then 2 ^ 63 else 0
  if n = 0 then some 0
  else
    let estimate : Int := (bitLength n : Int) - (bitLength d : Int)
    let first := 52 - estimate
    let shift := if (scaledDiv n d first).1 < 2 ^ 52 then first + 1 else first
    let exponent := 52 - shift
    if exponent < -1022 then
      let (quotient, remainder) := scaledDiv n d 1074
      some (UInt64.ofNat (sign + roundEven quotient remainder d))
    else
      let (quotient, remainder) := scaledDiv n d shift
      let bottom := if 0 ≤ shift then d else d <<< (-shift).toNat
      let rounded := roundEven quotient remainder bottom
      let (significand, exponent) :=
        if rounded = 2 ^ 53 then (2 ^ 52, exponent + 1) else (rounded, exponent)
      if 1023 < exponent then none
      else some (UInt64.ofNat (sign + (exponent + 1023).toNat * 2 ^ 52 + (significand - 2 ^ 52)))

/-! ### The wire

Choir's float attribute holds a double's bits beside the four kinds the
dialect uses, so the writer carries its own attribute type. An operation's
attributes cross as they are, except that a scalar real literal's `num` and
`den` cross as one `value`, and a real tensor's `[num, den]` entries as
doubles. -/

/-- An attribute as the container carries it. -/
inductive WireAttr where
  | int (value : Int)
  | bool (value : Bool)
  | string (value : String)
  | array (values : List WireAttr)
  | float (bits : UInt64)
  deriving Inhabited

mutual

/-- Attribute equality, item by item through arrays. It is written out, as
`Attr.decEq` is, so that it reduces in the kernel, where the pinned
containers decide it. -/
def WireAttr.beq : WireAttr → WireAttr → Bool
  | .int left, .int right => left == right
  | .bool left, .bool right => left == right
  | .string left, .string right => left == right
  | .float left, .float right => left == right
  | .array left, .array right => WireAttr.beqAll left right
  | _, _ => false

def WireAttr.beqAll : List WireAttr → List WireAttr → Bool
  | [], [] => true
  | left :: lefts, right :: rights => left.beq right && WireAttr.beqAll lefts rights
  | _, _ => false

end

instance : BEq WireAttr := ⟨WireAttr.beq⟩

mutual

/-- An attribute that holds no real literal crosses as it is. -/
def _root_.RePPL.Choir.Dialect.Attr.wire : Dialect.Attr → WireAttr
  | .int value => .int value
  | .bool value => .bool value
  | .string value => .string value
  | .array items => .array (Dialect.Attr.wireAll items)

def _root_.RePPL.Choir.Dialect.Attr.wireAll : List Dialect.Attr → List WireAttr
  | [] => []
  | item :: rest => item.wire :: Dialect.Attr.wireAll rest

end

/-- A numerator and a positive denominator as the float of their double, or
`none` when that is past the largest finite double. -/
def wireRational (num den : Int) : Option WireAttr :=
  if 0 < den then (doubleBits num den.toNat).map .float else none

/-- Typed tensor arrays retain their axis lengths on the wire. -/
def _root_.RePPL.Choir.Dialect.Attr.wireTensor (leaf : Dialect.Attr → Option WireAttr) :
    Shape → Dialect.Attr → Option WireAttr
  | [], attr => leaf attr
  | extent :: rest, .array items =>
      if items.length = extent then (items.mapM (Dialect.Attr.wireTensor leaf rest)).map .array
      else none
  | _ :: _, _ => none

/-- Round only real carriers, recursively under products and tensors.
Coordinate arrays and product pairs retain their own typed spelling. -/
def _root_.RePPL.Choir.Dialect.Attr.wireLiteral : Ty → Dialect.Attr → Option WireAttr
  | .real _, .array [.int num, .int den] => wireRational num den
  | .bool, .bool value => some (.bool value)
  | .nat, .int value => if 0 ≤ value then some (.int value) else none
  | .index shape, .array items =>
      if items.length = shape.length &&
          (shape.zip items).all (fun pair =>
            match pair.2 with
            | .int n => 0 ≤ n && n < pair.1
            | _ => false) then
        some (.array (Dialect.Attr.wireAll items))
      else none
  | .product left right, .array [first, second] =>
      do
        let a ← first.wireLiteral left
        let b ← second.wireLiteral right
        some (.array [a, b])
  | .tensor shape element, attr =>
      Dialect.Attr.wireTensor (Dialect.Attr.wireLiteral element) shape attr
  | .real _, _ | .bool, _ | .nat, _ | .index _, _
  | .product _ _, _ | .unit, _ | .atom, _ | .sum _ _, _
  | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => none

/-- The scalar literals whose value is a real. -/
def realLiteral : Dialect.Mnemonic → Bool
  | .real | .nonnegative | .positive | .interval => true
  | _ => false

/-- The integer an operation's attribute of this name holds, if any. -/
def intAttribute (attributes : List (String × Dialect.Attr)) (name : String) : Option Int :=
  match attributes.lookup name with
  | some (.int value) => some value
  | _ => none

/-- An operation's attributes as the container carries them, or `none` when a
real literal has no finite double. -/
def wireAttributes (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) : Option (List (String × WireAttr)) :=
  if mnemonic == .tensor then
    match result, attributes with
    | ty@(.tensor _ _), [("entries", entries)] =>
        (Dialect.Attr.wireLiteral ty entries).map fun entries => [("entries", entries)]
    | _, _ => none
  else if realLiteral mnemonic then
    match intAttribute attributes "num", intAttribute attributes "den" with
    | some num, some den => (wireRational num den).map fun value => [("value", value)]
    | _, _ => none
  else
    some (attributes.map fun entry => (entry.1, entry.2.wire))

/-! ### Capacity

Choir's signed LEB128 attribute fields decode into `i64`, so an integer
literal outside that range has no image in the container, and neither has a
real literal past the largest finite double. The writer refuses such a module
by name rather than truncating it. -/

/-- The exclusive bound on an integer literal Choir's attribute table holds. -/
def integerLiteralBound : Int := 9223372036854775808

/-- Whether an integer literal fits Choir's attribute table: `n` for `.ofNat n`,
and `-(n + 1)` for `.negSucc n`, each exactly when `n` is below the bound. The
test reads the literal's constructor and compares its payload with the bound,
so the kernel decides it in the literal's bit length. On a literal that reads a
binder it stops at the binder, never counting toward the bound. -/
def fitsLiteral : Int → Bool
  | .ofNat magnitude => Nat.blt magnitude integerLiteralBound.toNat
  | .negSucc magnitude => Nat.blt magnitude integerLiteralBound.toNat

mutual

/-- Whether every integer in an attribute fits, an array's items included. -/
def WireAttr.fits : WireAttr → Bool
  | .int value => fitsLiteral value
  | .array items => WireAttr.allFit items
  | _ => true

def WireAttr.allFit : List WireAttr → Bool
  | [] => true
  | item :: rest => item.fits && WireAttr.allFit rest

end

mutual

/-- Whether an operation's attributes have an image in the container. -/
def _root_.RePPL.Choir.Dialect.Op.encodable : Dialect.Op → Bool
  | .mk mnemonic _ result attributes regions =>
      (match wireAttributes mnemonic result attributes with
        | some wired => wired.all (fun entry => entry.2.fits)
        | none => false) && Dialect.Region.allEncodable regions

def _root_.RePPL.Choir.Dialect.Region.encodable : Dialect.Region → Bool
  | .mk _ body _ => Dialect.Op.allEncodable body

def _root_.RePPL.Choir.Dialect.Op.allEncodable : List Dialect.Op → Bool
  | [] => true
  | op :: rest => op.encodable && Dialect.Op.allEncodable rest

def _root_.RePPL.Choir.Dialect.Region.allEncodable : List Dialect.Region → Bool
  | [] => true
  | region :: rest => region.encodable && Dialect.Region.allEncodable rest

end

/-- Whether a module's literals all fit. -/
def _root_.RePPL.Choir.Dialect.Module.encodable (module : Dialect.Module) : Bool :=
  if module.entry.literalCost.fits Dialect.Limits.executing then module.entry.encodable else false

/-! ### The tables

`strings`, `dialects`, `types`, and `attributes` are lists in intern order, so
an entry's id is its position. `levels` is not a table Choir writes; it counts
the SSA values defined so far. Choir interns the type of every operand as it
reaches it, and the mirror stores an operand as a level rather than as a type,
but the walk interns each value's type when it defines the value, so an
operand's type is already in the table and interning it again changes nothing.
Only a level not yet defined would add a type, the `unit` the walk reads it as.

There is only ever one location. Every operation a lowering emits carries
`unknown`, Choir interns that first, and so the locations section is the
constant two bytes "one entry, of kind unknown". -/
/-- The short name Choir gives each builtin attribute kind. Choir spells them
`builtin.integer`, `builtin.bool`, `builtin.string`, `builtin.array`, and
`builtin.float`; the dialect half is interned as a dialect and this half as a
string. -/
def attrKindName : WireAttr → String
  | .int _ => "integer"
  | .bool _ => "bool"
  | .string _ => "string"
  | .array _ => "array"
  | .float _ => "float"

structure Tables where
  strings : List String := []
  dialects : List Nat := []
  types : List Ty := []
  attributes : List WireAttr := []
  levels : Nat := 0
  deriving Inhabited

namespace Tables

/-- The position of `value` in `table`, appending it when it is new. -/
def internIn {α : Type} [BEq α] (table : List α) (value : α) : Nat × List α :=
  match table.findIdx? (· == value) with
  | some index => (index, table)
  | none => (table.length, table ++ [value])

def internString (tables : Tables) (value : String) : Nat × Tables :=
  let (id, strings) := internIn tables.strings value
  (id, { tables with strings })

/-- Interning a dialect interns its name first, which is why the string table
holds `church` before it holds `ty`. -/
def internDialect (tables : Tables) (name : String) : Nat × Tables :=
  let (nameId, tables) := tables.internString name
  let (id, dialects) := internIn tables.dialects nameId
  (id, { tables with dialects })

/-- Interning a `church.ty` interns the dialect, the type name, and the
parameter key, in that order, and only when the type is new. -/
def internType (tables : Tables) (ty : Ty) : Nat × Tables :=
  match tables.types.findIdx? (· == ty) with
  | some index => (index, tables)
  | none =>
      let (_, tables) := tables.internDialect Dialect.Mnemonic.dialect
      let (_, tables) := tables.internString Dialect.typeName
      let (_, tables) := tables.internString (Dialect.typeKey ty)
      (tables.types.length, { tables with types := tables.types ++ [ty] })

mutual

/-- Interning an attribute interns the `builtin` dialect and the attribute
kind's short name, so a module carrying one integer attribute has `builtin`
and `integer` in its string table. A new array interns its items after its
kind's name and before itself, as Choir's table builder does, so every item's
id is below its array's. -/
def internAttribute (tables : Tables) : WireAttr → Nat × Tables
  | .array items =>
      match tables.attributes.findIdx? (· == .array items) with
      | some index => (index, tables)
      | none =>
          let (_, tables) := tables.internDialect "builtin"
          let (_, tables) := tables.internString "array"
          let tables := tables.internItems items
          (tables.attributes.length,
            { tables with attributes := tables.attributes ++ [.array items] })
  | attr =>
      match tables.attributes.findIdx? (· == attr) with
      | some index => (index, tables)
      | none =>
          let (_, tables) := tables.internDialect "builtin"
          let (_, tables) := tables.internString (attrKindName attr)
          (tables.attributes.length, { tables with attributes := tables.attributes ++ [attr] })

/-- Intern an array's items in order. -/
def internItems (tables : Tables) : List WireAttr → Tables
  | [] => tables
  | item :: rest => (tables.internAttribute item).2.internItems rest

end

/-- Define the next SSA level. Every caller has just interned its type. -/
def define (tables : Tables) : Tables := { tables with levels := tables.levels + 1 }

/-- Intern the type of the value at a level. A defined level's type is in the
table already, so only a level not yet defined, which reads as `unit`, can
add one. A well-formed module never names such a level. -/
def internLevel (tables : Tables) (level : Nat) : Tables :=
  if level < tables.levels then tables else (tables.internType .unit).2

/-- The position of a string that the walk has already interned. -/
def stringId (tables : Tables) (value : String) : Nat :=
  (tables.strings.findIdx? (· == value)).getD 0

/-- The position of a dialect the walk has already interned. -/
def dialectId (tables : Tables) (name : String) : Nat :=
  (tables.dialects.findIdx? (· == tables.stringId name)).getD 0

def typeId (tables : Tables) (ty : Ty) : Nat := (tables.types.findIdx? (· == ty)).getD 0

def attributeId (tables : Tables) (attr : WireAttr) : Nat :=
  (tables.attributes.findIdx? (· == attr)).getD 0

end Tables

/-- The ids the module section writes: the position of each string, dialect,
type, and attribute the walk has interned. -/
structure Ids where
  string : String → Nat
  dialect : String → Nat
  type : Ty → Nat
  attr : WireAttr → Nat

/-- The ids as the list tables give them, by search. -/
def Tables.ids (tables : Tables) : Ids where
  string := tables.stringId
  dialect := tables.dialectId
  type := tables.typeId
  attr := tables.attributeId

/-! ### Attribute order

Choir's `NamedAttributeList` is a sorted map, not an insertion-ordered list:
`findIndexOrInsertPos` binary-searches with `std.mem.order` on the name, so an
operation's attributes reach the wire in byte-lexicographic order by name
whatever order they were set in. A writer that emits them in the mirror's
order produces a container that decodes correctly and then re-encodes to
different bytes, which is what a round trip against Choir's own encoder
catches and nothing else does.

Lean's order on `String` is lexicographic by code point, and UTF-8 preserves
code point order, so it agrees with Choir's byte order. Choir's map also
replaces a repeated name rather than keeping both; the lowering never emits a
repeated name, so sorting is the whole of the difference. -/

/-- Insert into a list already sorted by name. -/
def insertAttribute {α : Type} (entry : String × α) : List (String × α) → List (String × α)
  | [] => [entry]
  | head :: rest =>
      if entry.1 < head.1 then entry :: head :: rest else head :: insertAttribute entry rest

/-- An operation's attributes in the order Choir holds them. -/
def sortAttributes {α : Type} : List (String × α) → List (String × α)
  | [] => []
  | entry :: rest => insertAttribute entry (sortAttributes rest)

/-! ### The interning walk

This reproduces `collectOperationTables`. For each operation, in order: its
name, its dialect, its location, the types of its results, the types of its operands, then
each attribute's name and value. Its own result is given a level next, before
its regions, and each region's block argument is given a level on entry to
that block.

The walk is written once over the steps it takes, so that the list tables
below and the indexed tables compiled code builds take the same walk. -/

/-- The steps of the interning walk, over any state that can take them. -/
structure Interner (σ : Type) where
  string : σ → String → σ
  dialect : σ → String → σ
  type : σ → Ty → σ
  attr : σ → WireAttr → σ
  define : σ → σ
  level : σ → Nat → σ

namespace Walk

variable {σ : Type}

def operands (steps : Interner σ) (state : σ) : List Nat → σ
  | [] => state
  | level :: rest => operands steps (steps.level state level) rest

def attributes (steps : Interner σ) (state : σ) : List (String × WireAttr) → σ
  | [] => state
  | (name, value) :: rest => attributes steps (steps.attr (steps.string state name) value) rest

mutual

/-- Intern everything one operation names, then everything its regions do. -/
def op (steps : Interner σ) (state : σ) : Dialect.Op → σ
  | .mk mnemonic operands result attributes regions =>
      let state := steps.string state mnemonic.name
      let state := steps.dialect state Dialect.Mnemonic.dialect
      let state := steps.type state result
      let state := Walk.operands steps state operands
      let state := Walk.attributes steps state
        (sortAttributes ((wireAttributes mnemonic result attributes).getD []))
      let state := steps.define state
      Walk.regions steps state regions

/-- A region's block argument takes the next level, then the body, then the
`church.yield` the writer appends to carry the region's result. -/
def region (steps : Interner σ) (state : σ) : Dialect.Region → σ
  | .mk argument body result =>
      let state := match argument with
        | none => state
        | some ty => steps.define (steps.type state ty)
      let state := Walk.ops steps state body
      let state := steps.string state (Dialect.Mnemonic.yield).name
      let state := steps.dialect state Dialect.Mnemonic.dialect
      steps.level state result

def ops (steps : Interner σ) (state : σ) : List Dialect.Op → σ
  | [] => state
  | op :: rest => Walk.ops steps (Walk.op steps state op) rest

def regions (steps : Interner σ) (state : σ) : List Dialect.Region → σ
  | [] => state
  | region :: rest => Walk.regions steps (Walk.region steps state region) rest

end

/-- Intern a whole module, starting from the wrapper Choir needs: a
`builtin.module` holding one `church.program` whose single region is the
lowered computation. -/
def module (steps : Interner σ) (state : σ) (module : Dialect.Module)
    (programAttributes : List (String × WireAttr)) : σ :=
  let state := steps.string state "builtin.module"
  let state := steps.dialect state "builtin"
  let state := steps.string state (Dialect.Mnemonic.program).name
  let state := steps.dialect state Dialect.Mnemonic.dialect
  let state := steps.type state module.result
  let state := steps.define state
  let state := attributes steps state (sortAttributes programAttributes)
  region steps state module.entry

/-- Steps that keep two states related keep them related through a walk. -/
structure Simulates {τ : Type} (fast : Interner σ) (slow : Interner τ)
    (related : σ → τ → Prop) : Prop where
  string : ∀ {a b} value, related a b → related (fast.string a value) (slow.string b value)
  dialect : ∀ {a b} value, related a b → related (fast.dialect a value) (slow.dialect b value)
  type : ∀ {a b} ty, related a b → related (fast.type a ty) (slow.type b ty)
  attr : ∀ {a b} attr, related a b → related (fast.attr a attr) (slow.attr b attr)
  define : ∀ {a b}, related a b → related (fast.define a) (slow.define b)
  level : ∀ {a b} level, related a b → related (fast.level a level) (slow.level b level)

variable {τ : Type} {fast : Interner σ} {slow : Interner τ} {related : σ → τ → Prop}

theorem operands_sim (sim : Simulates fast slow related) :
    ∀ (levels : List Nat) {a b},
      related a b → related (operands fast a levels) (operands slow b levels)
  | [], _, _, same => same
  | level :: rest, _, _, same => operands_sim sim rest (sim.level level same)

theorem attributes_sim (sim : Simulates fast slow related) :
    ∀ (entries : List (String × WireAttr)) {a b},
      related a b → related (attributes fast a entries) (attributes slow b entries)
  | [], _, _, same => same
  | (name, value) :: rest, _, _, same =>
      attributes_sim sim rest (sim.attr value (sim.string name same))

mutual

theorem op_sim (sim : Simulates fast slow related) :
    ∀ (op : Dialect.Op) {a b}, related a b → related (Walk.op fast a op) (Walk.op slow b op)
  | .mk mnemonic levels result attrs nested, _, _, same => by
      simp only [Walk.op]
      exact regions_sim sim nested
        (sim.define (attributes_sim sim _
          (operands_sim sim levels
            (sim.type result (sim.dialect Dialect.Mnemonic.dialect (sim.string _ same))))))

theorem region_sim (sim : Simulates fast slow related) :
    ∀ (region : Dialect.Region) {a b},
      related a b → related (Walk.region fast a region) (Walk.region slow b region)
  | .mk argument body result, a, b, same => by
      simp only [Walk.region]
      have entered : related (match argument with
          | none => a
          | some ty => fast.define (fast.type a ty)) (match argument with
          | none => b
          | some ty => slow.define (slow.type b ty)) := by
        cases argument with
        | none => exact same
        | some ty => exact sim.define (sim.type ty same)
      exact sim.level result
        (sim.dialect Dialect.Mnemonic.dialect (sim.string _ (ops_sim sim body entered)))

theorem ops_sim (sim : Simulates fast slow related) :
    ∀ (body : List Dialect.Op) {a b},
      related a b → related (Walk.ops fast a body) (Walk.ops slow b body)
  | [], _, _, same => same
  | op :: rest, _, _, same => ops_sim sim rest (op_sim sim op same)

theorem regions_sim (sim : Simulates fast slow related) :
    ∀ (nested : List Dialect.Region) {a b},
      related a b → related (Walk.regions fast a nested) (Walk.regions slow b nested)
  | [], _, _, same => same
  | region :: rest, _, _, same => regions_sim sim rest (region_sim sim region same)

end

theorem module_sim (sim : Simulates fast slow related) (module : Dialect.Module)
    (programAttributes : List (String × WireAttr)) {a b} (same : related a b) :
    related (Walk.module fast a module programAttributes)
      (Walk.module slow b module programAttributes) :=
  region_sim sim module.entry
    (attributes_sim sim _
      (sim.define (sim.type module.result
        (sim.dialect Dialect.Mnemonic.dialect
          (sim.string _ (sim.dialect "builtin" (sim.string _ same)))))))

end Walk

/-- The list tables' steps. -/
def Tables.steps : Interner Tables where
  string tables value := (tables.internString value).2
  dialect tables value := (tables.internDialect value).2
  type tables ty := (tables.internType ty).2
  attr tables attr := (tables.internAttribute attr).2
  define := Tables.define
  level := Tables.internLevel

/-- Intern a whole module into the list tables. -/
def collect (module : Dialect.Module) (programAttributes : List (String × WireAttr) := []) :
    Tables :=
  Walk.module Tables.steps {} module programAttributes

/-! ### The module section

An operation record is: name id, location id, result count and result type
ids, operand count and operand value ids, attribute count and name/value id
pairs, a byte saying whether properties follow, successor count, and region
count. Then, per region: block count, and per block the argument count with a
type and location id each, the operation count, and the operations. -/

/-- The terminator: no results, one operand, no attributes, no regions. -/
def writeYield (ids : Ids) (result : Nat) : Bytes :=
  uleb (ids.string (Dialect.Mnemonic.yield).name) ++
    uleb 0 ++
    uleb 0 ++
    uleb 1 ++
    uleb result ++
    uleb 0 ++
    Bytes.list [0] ++
    uleb 0 ++
    uleb 0

mutual

/-- One operation's record. -/
def writeOp (ids : Ids) : Dialect.Op → Bytes
  | .mk mnemonic operands result attributes regions =>
      let wired := (wireAttributes mnemonic result attributes).getD []
      uleb (ids.string mnemonic.name) ++
        uleb 0 ++
        uleb 1 ++
        uleb (ids.type result) ++
        uleb operands.length ++
        Bytes.flatMap uleb operands ++
        uleb wired.length ++
        Bytes.flatMap (fun entry => uleb (ids.string entry.1) ++ uleb (ids.attr entry.2))
          (sortAttributes wired) ++
        Bytes.list [0] ++
        uleb 0 ++
        uleb regions.length ++
        writeRegions ids regions

/-- One region: one block, its argument if it has one, then its body followed
by the `church.yield` that carries its result. -/
def writeRegion (ids : Ids) : Dialect.Region → Bytes
  | .mk argument body result =>
      uleb 1 ++
        (match argument with
        | none => uleb 0
        | some ty => uleb 1 ++ uleb (ids.type ty) ++ uleb 0) ++
        uleb (body.length + 1) ++
        writeOps ids body ++
        writeYield ids result

def writeOps (ids : Ids) : List Dialect.Op → Bytes
  | [] => .empty
  | op :: rest => writeOp ids op ++ writeOps ids rest

def writeRegions (ids : Ids) : List Dialect.Region → Bytes
  | [] => .empty
  | region :: rest => writeRegion ids region ++ writeRegions ids rest

end

/-! ### Sections -/

def stringsSection (tables : Tables) : Bytes :=
  uleb tables.strings.length ++ Bytes.flatMap bytes tables.strings

def dialectsSection (tables : Tables) : Bytes :=
  uleb tables.dialects.length ++
    Bytes.flatMap (fun nameId => uleb nameId ++ uleb 0 ++ uleb 0) tables.dialects

/-- Every `church` type is a dialect type with a parameter key, so every
record is kind 0, the dialect id, the type name id, the byte 1, and the key
id. -/
def typesSection (tables : Tables) (ids : Ids) : Bytes :=
  uleb tables.types.length ++
    Bytes.flatMap
      (fun ty =>
        Bytes.list [0] ++
          uleb (ids.dialect Dialect.Mnemonic.dialect) ++
          uleb (ids.string Dialect.typeName) ++
          Bytes.list [1] ++
          uleb (ids.string (Dialect.typeKey ty)))
      tables.types

/-- Integer attributes carry a signed LEB128 value, a width, and a sign flag;
Choir's decoder rebuilds the attribute from exactly those, so the width the
writer picks round-trips. An array carries its item count and each item's id,
and every item precedes it in the table. A float carries its eight bytes,
little-endian, and its width, 64. -/
def attributesSection (tables : Tables) (ids : Ids) : Bytes :=
  uleb tables.attributes.length ++
    Bytes.flatMap (fun attr =>
        match attr with
        | .int value => Bytes.list [1] ++ sleb value ++ Bytes.list [64, 1]
        | .bool value => Bytes.list [3, if value then 1 else 0]
        | .string value => Bytes.list [4] ++ bytes value
        | .array items =>
            Bytes.list [8] ++
              uleb items.length ++
              Bytes.flatMap (fun item => uleb (ids.attr item)) items
        | .float bits => Bytes.list [2] ++ fixed 8 bits.toNat ++ Bytes.list [64]) tables.attributes

/-- One location, `unknown`. -/
def locationsSection : Bytes := uleb 1 ++ Bytes.list [0]

/-- The module section: `builtin.module` holding one `church.program`. -/
def moduleSection (module : Dialect.Module) (ids : Ids)
    (programAttributes : List (String × WireAttr) := []) : Bytes :=
  uleb (ids.string "builtin.module") ++
    uleb 0 ++
    uleb 0 ++
    uleb 0 ++
    uleb 0 ++
    Bytes.list [0] ++
    uleb 0 ++
    uleb 1 ++
    uleb 1 ++
    uleb 0 ++
    uleb 1 ++
    (uleb (ids.string (Dialect.Mnemonic.program).name) ++
      uleb 0 ++
      uleb 1 ++
      uleb (ids.type module.result) ++
      uleb 0 ++
      uleb programAttributes.length ++
      Bytes.flatMap (fun entry => uleb (ids.string entry.1) ++ uleb (ids.attr entry.2))
        (sortAttributes programAttributes) ++
      Bytes.list [0] ++
      uleb 0 ++
      uleb 1 ++
      writeRegion ids module.entry)

/-! ### The container -/

/-- The section kinds, in the order Choir writes them. -/
def sectionKinds : List Nat := [1, 2, 3, 4, 5, 6]

/-- The header is 40 bytes and each section table entry is 24. -/
def headerBytes : Nat := 40

def sectionEntryBytes : Nat := 24

/-- Lay the sections out end to end after the header and the table, and write
each entry's kind, flags, offset, and size. -/
def container (sections : List Bytes) : Bytes :=
  let tableBytes := sections.length * sectionEntryBytes
  let start := headerBytes + tableBytes
  let offsets :=
    sections.foldl (fun (acc : List Nat × Nat) piece => (acc.1 ++ [acc.2], acc.2 + piece.size))
      ([], start) |>.1
  let header := Bytes.list ("SLIRBC1".toByteArray.toList ++ [0]) ++
    fixed 4 formatVersion ++
    Bytes.list [1, 8] ++
    fixed 2 0 ++
    fixed 8 headerBytes ++
    fixed 8 sections.length ++
    fixed 8 0
  let table := Bytes.flatMap
    (fun entry => fixed 4 entry.1 ++ fixed 4 0 ++ fixed 8 entry.2.1 ++ fixed 8 entry.2.2.size)
    (sectionKinds.zip (offsets.zip sections))
  header ++ table ++ Bytes.flatMap id sections

/-- The bytes of a module, as Choir's version 13 container, in the free sink. -/
def encodeBytes (module : Dialect.Module) (programAttributes : List (String × WireAttr) := []) :
    Bytes :=
  let tables := collect module programAttributes
  container [stringsSection tables, dialectsSection tables, typesSection tables tables.ids,
    attributesSection tables tables.ids, locationsSection,
    moduleSection module tables.ids programAttributes]

/-! ### Indexed tables, for compiled code

`collect` finds each value by searching its list and appends a new one at the
end, so a module with T distinct entries makes about T^2/2 comparisons, and
the module section searches again for every id it writes. Compiled code builds
the same tables as arrays in first-seen order beside maps from each value to
its first position. `encodeBytes_eq_fast` shows that it writes the same bytes;
the kernel still reduces the list tables. -/

/-- A type hashes through its key, so equal types hash alike. Local, so no other
module sees a hash of `Ty`. -/
local instance : Hashable Ty := ⟨fun ty => hash (Dialect.typeKey ty)⟩

mutual

def WireAttr.hashOf : WireAttr → UInt64
  | .int value => mixHash 1 (hash value)
  | .bool value => mixHash 2 (hash value)
  | .string value => mixHash 3 (hash value)
  | .float bits => mixHash 4 (hash bits)
  | .array items => mixHash 5 (WireAttr.hashAll items)

def WireAttr.hashAll : List WireAttr → UInt64
  | [] => 7
  | item :: rest => mixHash item.hashOf (WireAttr.hashAll rest)

end

local instance : Hashable WireAttr := ⟨WireAttr.hashOf⟩

mutual

theorem WireAttr.beq_iff : (left right : WireAttr) → left.beq right = true ↔ left = right
  | .int _, right => by cases right <;> simp [WireAttr.beq]
  | .bool _, right => by cases right <;> simp [WireAttr.beq]
  | .string _, right => by cases right <;> simp [WireAttr.beq]
  | .float _, right => by cases right <;> simp [WireAttr.beq]
  | .array items, right => by
      cases right with
      | array others =>
          simp only [WireAttr.beq]
          rw [WireAttr.beqAll_iff items others]
          simp
      | _ => simp [WireAttr.beq]

theorem WireAttr.beqAll_iff :
    (left right : List WireAttr) → WireAttr.beqAll left right = true ↔ left = right
  | [], right => by cases right <;> simp [WireAttr.beqAll]
  | item :: rest, right => by
      cases right with
      | nil => simp [WireAttr.beqAll]
      | cons other others =>
          simp only [WireAttr.beqAll, Bool.and_eq_true]
          rw [WireAttr.beq_iff item other, WireAttr.beqAll_iff rest others]
          simp

end

/-- Attribute equality is equality, so a map keyed by attributes finds the
position `findIdx?` finds. -/
instance : LawfulBEq WireAttr where
  eq_of_beq {left right} same := (WireAttr.beq_iff left right).mp same
  rfl {attr} := (WireAttr.beq_iff attr attr).mpr rfl

/-- One table: its values in first-seen order, and each value's first
position. -/
structure Indexed (α : Type) [BEq α] [Hashable α] where
  values : Array α := #[]
  ids : Std.HashMap α Nat := {}

namespace Indexed

variable {α : Type} [BEq α] [Hashable α]

/-- Append `value`, keeping the first position of a value already present, as
`++ [value]` leaves `findIdx?` at the first. -/
def push (table : Indexed α) (value : α) : Indexed α where
  values := table.values.push value
  ids := table.ids.insertIfNew value table.values.size

/-- The position of `value`, pushing it when it is new, as `internIn` answers. -/
def intern (table : Indexed α) (value : α) : Nat × Indexed α :=
  match table.ids[value]? with
  | some id => (id, table)
  | none => (table.values.size, table.push value)

/-- The position of a value already interned, as `Tables.stringId` answers. -/
def find (table : Indexed α) (value : α) : Nat := table.ids[value]?.getD 0

/-- Each value maps to its first position in the array, or to nothing. -/
def Sound (table : Indexed α) : Prop :=
  ∀ value, table.ids[value]? = table.values.toList.findIdx? (· == value)

@[simp] theorem push_values (table : Indexed α) (value : α) :
    (table.push value).values.toList = table.values.toList ++ [value] := by
  simp [push]

theorem find_spec (table : Indexed α) (value : α) (sound : table.Sound) :
    table.find value = (table.values.toList.findIdx? (· == value)).getD 0 := by
  simp [find, sound value]

variable [LawfulBEq α]

theorem sound_empty : Sound ({} : Indexed α) := by
  intro value
  simp

theorem push_sound (table : Indexed α) (value : α) (sound : table.Sound) :
    (table.push value).Sound := by
  intro other
  simp only [push, Std.HashMap.getElem?_insertIfNew, Array.toList_push, List.findIdx?_append]
  by_cases same : value = other
  · subst same
    cases found : table.ids[value]? with
    | some id =>
        have present : value ∈ table.ids := by simp [Std.HashMap.mem_iff_isSome_getElem?, found]
        have known := Std.HashMap.getElem?_eq_some_getElem present
        simp [present, ← sound value]
        exact Option.some.inj (found.symm.trans known)
    | none => simp [Std.HashMap.mem_iff_isSome_getElem?, found, ← sound value]
  · have differ : (value == other) = false := by simpa using same
    simp [differ, sound other]

theorem intern_spec (table : Indexed α) (value : α) (sound : table.Sound) :
    Tables.internIn table.values.toList value =
        ((table.intern value).1, (table.intern value).2.values.toList) ∧
      (table.intern value).2.Sound := by
  have known := sound value
  unfold intern Tables.internIn
  rw [← known]
  cases table.ids[value]? with
  | some id => exact ⟨rfl, sound⟩
  | none => exact ⟨by simp, table.push_sound value sound⟩

end Indexed

/-- The four tables, indexed. -/
structure Index where
  strings : Indexed String := {}
  dialects : Indexed Nat := {}
  types : Indexed Ty := {}
  attributes : Indexed WireAttr := {}
  levels : Nat := 0

namespace Index

/-- The list tables an index holds. -/
def view (index : Index) : Tables where
  strings := index.strings.values.toList
  dialects := index.dialects.values.toList
  types := index.types.values.toList
  attributes := index.attributes.values.toList
  levels := index.levels

/-- Every map of the index is sound. -/
def Valid (index : Index) : Prop :=
  index.strings.Sound ∧ index.dialects.Sound ∧ index.types.Sound ∧ index.attributes.Sound

theorem valid_empty : Valid {} :=
  ⟨Indexed.sound_empty, Indexed.sound_empty, Indexed.sound_empty, Indexed.sound_empty⟩

def internString (index : Index) (value : String) : Nat × Index :=
  let interned := index.strings.intern value
  (interned.1, { index with strings := interned.2 })

theorem internString_spec (index : Index) (value : String) (valid : index.Valid) :
    index.view.internString value =
        ((index.internString value).1, (index.internString value).2.view) ∧
      (index.internString value).2.Valid := by
  obtain ⟨same, kept⟩ := index.strings.intern_spec value valid.1
  refine ⟨?_, kept, valid.2⟩
  simp only [Tables.internString, internString, view]
  rw [same]

def internDialect (index : Index) (name : String) : Nat × Index :=
  let named := index.internString name
  let interned := named.2.dialects.intern named.1
  (interned.1, { named.2 with dialects := interned.2 })

theorem internDialect_spec (index : Index) (name : String) (valid : index.Valid) :
    index.view.internDialect name =
        ((index.internDialect name).1, (index.internDialect name).2.view) ∧
      (index.internDialect name).2.Valid := by
  obtain ⟨named, valid⟩ := index.internString_spec name valid
  obtain ⟨same, kept⟩ := (index.internString name).2.dialects.intern_spec
    (index.internString name).1 valid.2.1
  refine ⟨?_, valid.1, kept, valid.2.2⟩
  unfold Tables.internDialect internDialect
  rw [named]
  simp only [view] at same ⊢
  rw [same]

def internType (index : Index) (ty : Ty) : Nat × Index :=
  match index.types.ids[ty]? with
  | some id => (id, index)
  | none =>
      let index := (index.internDialect Dialect.Mnemonic.dialect).2
      let index := (index.internString Dialect.typeName).2
      let index := (index.internString (Dialect.typeKey ty)).2
      (index.types.values.size, { index with types := index.types.push ty })

theorem internType_spec (index : Index) (ty : Ty) (valid : index.Valid) :
    index.view.internType ty = ((index.internType ty).1, (index.internType ty).2.view) ∧
      (index.internType ty).2.Valid := by
  have searched : index.view.types.findIdx? (· == ty) = index.types.ids[ty]? :=
    (valid.2.2.1 ty).symm
  unfold Tables.internType internType
  rw [searched]
  cases index.types.ids[ty]? with
  | some id => exact ⟨rfl, valid⟩
  | none =>
      obtain ⟨dialect, valid1⟩ := index.internDialect_spec Dialect.Mnemonic.dialect valid
      obtain ⟨named, valid2⟩ := (index.internDialect Dialect.Mnemonic.dialect).2.internString_spec
        Dialect.typeName valid1
      obtain ⟨keyed, valid3⟩ := ((index.internDialect Dialect.Mnemonic.dialect).2.internString
        Dialect.typeName).2.internString_spec (Dialect.typeKey ty) valid2
      refine ⟨?_, valid3.1, valid3.2.1, Indexed.push_sound _ ty valid3.2.2.1, valid3.2.2.2⟩
      simp only [dialect, named, keyed]
      simp [view]

/-- The non-array attributes intern as `Tables.internAttribute`'s second arm. -/
def internScalar (index : Index) (attr : WireAttr) : Nat × Index :=
  match index.attributes.ids[attr]? with
  | some id => (id, index)
  | none =>
      let index := (index.internDialect "builtin").2
      let index := (index.internString (attrKindName attr)).2
      (index.attributes.values.size, { index with attributes := index.attributes.push attr })

mutual

def internAttribute (index : Index) : WireAttr → Nat × Index
  | .array items =>
      match index.attributes.ids[WireAttr.array items]? with
      | some id => (id, index)
      | none =>
          let index := (index.internDialect "builtin").2
          let index := (index.internString "array").2
          let index := index.internItems items
          (index.attributes.values.size,
            { index with attributes := index.attributes.push (.array items) })
  | .int value => index.internScalar (.int value)
  | .bool value => index.internScalar (.bool value)
  | .string value => index.internScalar (.string value)
  | .float bits => index.internScalar (.float bits)

def internItems (index : Index) : List WireAttr → Index
  | [] => index
  | item :: rest => (index.internAttribute item).2.internItems rest

end

theorem internScalar_spec (index : Index) (attr : WireAttr) (valid : index.Valid)
    (scalar : ∀ items, attr ≠ .array items) :
    index.view.internAttribute attr =
        ((index.internScalar attr).1, (index.internScalar attr).2.view) ∧
      (index.internScalar attr).2.Valid := by
  have searched : index.view.attributes.findIdx? (· == attr) = index.attributes.ids[attr]? :=
    (valid.2.2.2 attr).symm
  have arm : index.view.internAttribute attr =
      match index.view.attributes.findIdx? (· == attr) with
      | some found => (found, index.view)
      | none =>
          let (_, tables) := index.view.internDialect "builtin"
          let (_, tables) := tables.internString (attrKindName attr)
          (tables.attributes.length,
            { tables with attributes := tables.attributes ++ [attr] }) := by
    cases attr with
    | array items => exact absurd rfl (scalar items)
    | _ => rfl
  rw [arm, searched]
  unfold internScalar
  cases index.attributes.ids[attr]? with
  | some id => exact ⟨rfl, valid⟩
  | none =>
      obtain ⟨dialect, valid1⟩ := index.internDialect_spec "builtin" valid
      obtain ⟨named, valid2⟩ := (index.internDialect "builtin").2.internString_spec
        (attrKindName attr) valid1
      refine ⟨?_, valid2.1, valid2.2.1, valid2.2.2.1, Indexed.push_sound _ attr valid2.2.2.2⟩
      simp only [dialect, named]
      simp [view]

mutual

theorem internAttribute_spec (index : Index) (valid : index.Valid) :
    (attr : WireAttr) →
      index.view.internAttribute attr =
          ((index.internAttribute attr).1, (index.internAttribute attr).2.view) ∧
        (index.internAttribute attr).2.Valid
  | .array items => by
      have searched : index.view.attributes.findIdx? (· == WireAttr.array items) =
          index.attributes.ids[WireAttr.array items]? := (valid.2.2.2 (.array items)).symm
      unfold Tables.internAttribute internAttribute
      rw [searched]
      cases index.attributes.ids[WireAttr.array items]? with
      | some id => exact ⟨rfl, valid⟩
      | none =>
          obtain ⟨dialect, valid1⟩ := index.internDialect_spec "builtin" valid
          obtain ⟨named, valid2⟩ := (index.internDialect "builtin").2.internString_spec
            "array" valid1
          obtain ⟨itemized, valid3⟩ := internItems_spec
            ((index.internDialect "builtin").2.internString "array").2 valid2 items
          refine ⟨?_, valid3.1, valid3.2.1, valid3.2.2.1,
            Indexed.push_sound _ (.array items) valid3.2.2.2⟩
          simp only [dialect, named, itemized]
          simp [view]
  | .int value => by
      simpa [internAttribute] using index.internScalar_spec (.int value) valid (by simp)
  | .bool value => by
      simpa [internAttribute] using index.internScalar_spec (.bool value) valid (by simp)
  | .string value => by
      simpa [internAttribute] using index.internScalar_spec (.string value) valid (by simp)
  | .float bits => by
      simpa [internAttribute] using index.internScalar_spec (.float bits) valid (by simp)

theorem internItems_spec (index : Index) (valid : index.Valid) :
    (items : List WireAttr) →
      index.view.internItems items = (index.internItems items).view ∧
        (index.internItems items).Valid
  | [] => ⟨rfl, valid⟩
  | item :: rest => by
      obtain ⟨same, valid1⟩ := internAttribute_spec index valid item
      obtain ⟨tail, valid2⟩ := internItems_spec (index.internAttribute item).2 valid1 rest
      refine ⟨?_, valid2⟩
      simp only [Tables.internItems, internItems, same, tail]

end

def define (index : Index) : Index := { index with levels := index.levels + 1 }

def internLevel (index : Index) (level : Nat) : Index :=
  if level < index.levels then index else (index.internType .unit).2

theorem internLevel_spec (index : Index) (level : Nat) (valid : index.Valid) :
    index.view.internLevel level = (index.internLevel level).view ∧
      (index.internLevel level).Valid := by
  unfold Tables.internLevel internLevel
  by_cases defined : level < index.levels
  · simp [view, defined, valid]
  · obtain ⟨same, kept⟩ := index.internType_spec .unit valid
    have : ¬ level < index.view.levels := defined
    simp [this, defined, same, kept]

/-- The lookups the module section reads, from the maps. -/
def find (index : Index) : Ids where
  string := index.strings.find
  dialect := fun name => index.dialects.find (index.strings.find name)
  type := index.types.find
  attr := index.attributes.find

theorem find_eq (index : Index) (valid : index.Valid) : index.find = index.view.ids := by
  simp only [find, Tables.ids, view]
  congr <;>
    funext value <;>
    simp [Tables.stringId, Tables.dialectId, Tables.typeId, Tables.attributeId,
      Indexed.find_spec _ _ valid.1, Indexed.find_spec _ _ valid.2.1,
      Indexed.find_spec _ _ valid.2.2.1, Indexed.find_spec _ _ valid.2.2.2]

end Index

namespace Index

/-- The indexed tables' steps. -/
def steps : Interner Index where
  string index value := (index.internString value).2
  dialect index value := (index.internDialect value).2
  type index ty := (index.internType ty).2
  attr index attr := (index.internAttribute attr).2
  define := Index.define
  level := Index.internLevel

/-- Each step keeps the indexed tables viewing as the list tables, and sound. -/
theorem simulates :
    Walk.Simulates steps Tables.steps fun index tables => index.view = tables ∧ index.Valid where
  string value := by
    rintro ⟨rfl, valid⟩
    obtain ⟨same, kept⟩ := internString_spec _ value valid
    exact ⟨by simp only [steps, Tables.steps, same], kept⟩
  dialect value := by
    rintro ⟨rfl, valid⟩
    obtain ⟨same, kept⟩ := internDialect_spec _ value valid
    exact ⟨by simp only [steps, Tables.steps, same], kept⟩
  type ty := by
    rintro ⟨rfl, valid⟩
    obtain ⟨same, kept⟩ := internType_spec _ ty valid
    exact ⟨by simp only [steps, Tables.steps, same], kept⟩
  attr attr := by
    rintro ⟨rfl, valid⟩
    obtain ⟨same, kept⟩ := internAttribute_spec _ valid attr
    exact ⟨by simp only [steps, Tables.steps, same], kept⟩
  define := by
    rintro _ _ ⟨rfl, valid⟩
    exact ⟨rfl, valid⟩
  level level := by
    rintro ⟨rfl, valid⟩
    obtain ⟨same, kept⟩ := internLevel_spec _ level valid
    exact ⟨by simp only [steps, Tables.steps, same], kept⟩

/-- Intern a whole module into indexed tables. -/
def collect (module : Dialect.Module) (programAttributes : List (String × WireAttr)) : Index :=
  Walk.module steps {} module programAttributes

theorem collect_spec (module : Dialect.Module) (programAttributes : List (String × WireAttr)) :
    (collect module programAttributes).view = Writer.collect module programAttributes ∧
      (collect module programAttributes).Valid :=
  Walk.module_sim simulates module programAttributes ⟨rfl, valid_empty⟩

end Index

/-- `encodeBytes`, interning through the indexed tables. -/
def encodeBytesFast (module : Dialect.Module) (programAttributes : List (String × WireAttr) := []) :
    Bytes :=
  let index := Index.collect module programAttributes
  let tables := index.view
  let ids := index.find
  container [stringsSection tables, dialectsSection tables, typesSection tables ids,
    attributesSection tables ids, locationsSection, moduleSection module ids programAttributes]

@[csimp] theorem encodeBytes_eq_fast : @encodeBytes = @encodeBytesFast := by
  funext module programAttributes
  obtain ⟨same, valid⟩ := Index.collect_spec module programAttributes
  simp only [encodeBytes, encodeBytesFast, Index.find_eq _ valid, same]

/-- The bytes of a module, as Choir's version 13 container. -/
def encode (module : Dialect.Module) (programAttributes : List (String × WireAttr) := []) :
    List UInt8 :=
  (encodeBytes module programAttributes).toList

/-- Write a module, or refuse it because a literal has no image in the container. -/
def write (module : Dialect.Module) : Option (List UInt8) :=
  if module.encodable then some (encode module) else none

def resultFieldsAttribute (fields : List (List Nat × String)) : List (String × WireAttr) :=
  if fields.isEmpty then []
  else
    [("result_fields",
        .array (fields.map fun (path, name) =>
          .array [.array (path.map fun step => .int (Int.ofNat step)), .string name]))]

def closureFrameAttributes (bytes : Option Nat) : List (String × WireAttr) :=
  bytes.toList.map fun value => ("closure_frame_bytes", .int (Int.ofNat value))

def closureHeapAttributes (bytes : Option Nat) : List (String × WireAttr) :=
  bytes.toList.map fun value => ("closure_heap_bytes", .int (Int.ofNat value))

def closureFramesEncodable (bytes : Option Nat) : Bool :=
  bytes.all fun value => value < integerLiteralBound.toNat && value % 8 == 0

/-- `write`'s bytes as the flat array the runtime compiles, written from the
rope directly. -/
def writeArray (module : Dialect.Module) (fields : List (List Nat × String) := [])
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : Option ByteArray :=
  if module.encodable && closureFramesEncodable closureFrameBytes && closureFramesEncodable closureHeapBytes then
    some (encodeBytes module (resultFieldsAttribute fields ++ closureFrameAttributes closureFrameBytes ++ closureHeapAttributes closureHeapBytes)).toByteArray
  else none

def writeDataArray (module : Dialect.Module) (words : Nat) (inputWords : Option Nat)
    (fields : List (List Nat × String) := []) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : Option ByteArray :=
  if words < integerLiteralBound.toNat && inputWords.getD 0 ≤ words && module.encodable && closureFramesEncodable closureFrameBytes && closureFramesEncodable closureHeapBytes then
    let attributes := [("data_arena_words", WireAttr.int (Int.ofNat words))] ++
      inputWords.toList.map (fun bound => ("data_input_words", WireAttr.int (Int.ofNat bound)))
    some (encodeBytes module (attributes ++ resultFieldsAttribute fields ++ closureFrameAttributes closureFrameBytes ++ closureHeapAttributes closureHeapBytes)).toByteArray
  else none

/-- A module whose literals fit has bytes. -/
@[trust_claim] theorem write_encodable (module : Dialect.Module) (fits : module.encodable = true) :
    (write module).isSome = true := by
  simp [write, fits]

/-- `write`'s bytes as a `NatBytes`, for a kernel check that runs no list. -/
def writeNat (module : Dialect.Module) : Option NatBytes :=
  if module.encodable then some (encodeBytes module).toNat else none

/-- The kernel check of `writeNat` speaks for `write`. -/
theorem writeNat_eq (module : Dialect.Module) :
    writeNat module = (write module).map NatBytes.ofList := by
  by_cases fits : module.encodable = true <;> simp [writeNat, write, encode, fits, Bytes.toNat_eq]

/-- So a kernel check of `writeNat` against `ofList bytes` gives `write`'s bytes. -/
theorem write_of_writeNat {modules : Option Dialect.Module} {bytes : List UInt8}
    (checked : modules.bind writeNat = some (NatBytes.ofList bytes)) :
    modules.bind write = some bytes := by
  cases modules with
  | none => simp at checked
  | some module =>
      obtain ⟨written, wrote, same⟩ := Option.map_eq_some_iff.mp ((writeNat_eq module).symm.trans checked)
      simpa [NatBytes.ofList_injective same] using wrote

end RePPL.Choir.Writer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
