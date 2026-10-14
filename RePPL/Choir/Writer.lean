import RePPL.Choir.Lower
import Trust.Claim

/-! A writer for Choir's bytecode container, version 12.

The format is `lib/compiler/choir/src/bytecode/bytecode.zig`, not the generic primitive
codec under `lib/compiler/choir/src/serialization/binary/`, which defines no container
and carries no version. A container is a 40-byte header, a section table of
24-byte entries, and the sections themselves:

    magic "SLIRBC1\0"      8 bytes
    version               u32 little-endian, 12
    endianness            u8, 1
    pointer size          u8, 8
    flags                 u16, 0
    section table offset  u64, 40
    section count         u64, 6
    file hash             u64, 0

Choir writes the file hash as zero and never reads it back, so a writer that
also writes zero is not skipping a checksum it owes. `minimum_readable_version`
and `maximum_readable_version` are both 12, so version 12 is the only version
any Choir reader in the tree accepts, and there is no compatibility matrix to
mirror.

Six sections follow, in this order and identified by kind: strings (1),
dialects (2), types (3), attributes (4), locations (5), and the module itself
(6). Choir writes a seventh, resources (7), only when there are resources; a
lowered program has none.

## Why the tables have to be built in Choir's order

Ids into the string, dialect, type, and attribute tables are positions, so a
reader cannot recover a name the writer interned in a different order. The
order is not arbitrary: it is the order `collectOperationTables` walks the
module in, and `collect` below reproduces that walk step for step. Getting it
wrong produces a container that decodes without error into the wrong program,
which is the failure a round-trip test against Choir's own encoder catches.

One consequence worth naming: interning a type interns strings, because a
dialect type's dialect name, type name, and parameter key are all strings. So
the string table's contents depend on the order types are first seen in, and
the walk below cannot be reordered for convenience.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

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
  | byte :: rest, length, value => ofListAux rest (length + 1) (value + (byte.toNat <<< (8 * length)))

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
  | nil => cases right with
    | nil => rfl
    | cons _ _ => simpa [length_ofList] using congrArg length same
  | cons byte rest ih => cases right with
    | nil => simpa [length_ofList] using congrArg length same
    | cons byte' rest' =>
        rw [ofList_cons, ofList_cons] at same
        have lengths := congrArg length same
        have values := congrArg value same
        simp only [HAppend.hAppend, Append.append, append, Nat.shiftLeft_eq, Nat.mul_one]
          at lengths values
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

/-! ### Variable-length integers -/

/-- Unsigned LEB128, seven bits per byte, high bit set on every byte but the
last. `fuel` bounds the recursion; the value shrinks by a factor of 128 each
step, so `value + 1` is always enough. -/
def ulebAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
      let byte := value % 128
      let rest := value / 128
      if rest == 0 then
        [UInt8.ofNat byte]
      else
        UInt8.ofNat (byte + 128) :: ulebAux fuel rest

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
      if (rest == 0 && !signBit) || (rest == -1 && signBit) then
        [UInt8.ofNat byte]
      else
        UInt8.ofNat (byte + 128) :: slebAux fuel rest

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
  let encoded := value.toUTF8.toList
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
  else if quotient % 2 == 0 then quotient else quotient + 1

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

/-- The bits of the binary64 nearest `value`, ties to even, or `none` when
that is past the largest finite double. `den` is positive. -/
def doubleBits (num : Int) (den : Nat) : Option UInt64 :=
  let n := num.natAbs
  let d := den
  let sign : Nat := if num < 0 then 2 ^ 63 else 0
  if n = 0 then some 0 else
  -- `n / d` lies in `(2^(e-1), 2^(e+1))` for `e` the difference of their bit lengths, so the
  -- 53-bit significand needs a shift of `52 - e` or one more.
  let estimate : Int := (bitLength n : Int) - (bitLength d : Int)
  let first := 52 - estimate
  let shift := if (scaledDiv n d first).1 < 2 ^ 52 then first + 1 else first
  let exponent := 52 - shift
  if exponent < -1022 then
    -- Subnormal: the significand counts units of 2^-1074. A carry into 2^52
    -- is the least normal double, whose bits are that same number.
    let (quotient, remainder) := scaledDiv n d 1074
    some (UInt64.ofNat (sign + roundEven quotient remainder d))
  else
    let (quotient, remainder) := scaledDiv n d shift
    let bottom := if 0 ≤ shift then d else d <<< (-shift).toNat
    let rounded := roundEven quotient remainder bottom
    let (significand, exponent) :=
      if rounded = 2 ^ 53 then (2 ^ 52, exponent + 1) else (rounded, exponent)
    if 1023 < exponent then none
    else some (UInt64.ofNat
      (sign + (exponent + 1023).toNat * 2 ^ 52 + (significand - 2 ^ 52)))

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
def Attr.wire : Attr → WireAttr
  | .int value => .int value
  | .bool value => .bool value
  | .string value => .string value
  | .array items => .array (Attr.wireAll items)

def Attr.wireAll : List Attr → List WireAttr
  | [] => []
  | item :: rest => item.wire :: Attr.wireAll rest

end

/-- A numerator and a positive denominator as the float of their double, or
`none` when that is past the largest finite double. -/
def wireRational (num den : Int) : Option WireAttr :=
  if 0 < den then (doubleBits num den.toNat).map .float else none

/-- Typed tensor arrays retain their axis lengths on the wire. -/
def Attr.wireTensor (leaf : Attr → Option WireAttr) : Shape → Attr → Option WireAttr
  | [], attr => leaf attr
  | extent :: rest, .array items =>
      if items.length = extent then (items.mapM (Attr.wireTensor leaf rest)).map .array else none
  | _ :: _, _ => none

/-- Round only real carriers, recursively under products and tensors.
Coordinate arrays and product pairs retain their own typed spelling. -/
def Attr.wireLiteral : Ty → Attr → Option WireAttr
  | .real, .array [.int num, .int den] | .nnreal, .array [.int num, .int den]
  | .positive, .array [.int num, .int den] | .unitInterval, .array [.int num, .int den] =>
      wireRational num den
  | .bool, .bool value => some (.bool value)
  | .nat, .int value => if 0 ≤ value then some (.int value) else none
  | .index shape, .array items =>
      if items.length = shape.length && (shape.zip items).all (fun pair =>
          match pair.2 with | .int n => 0 ≤ n && n < pair.1 | _ => false) then
        some (.array (Attr.wireAll items))
      else none
  | .product left right, .array [first, second] => do
      let a ← first.wireLiteral left
      let b ← second.wireLiteral right
      some (.array [a, b])
  | .tensor shape element, attr => Attr.wireTensor (Attr.wireLiteral element) shape attr
  | _, _ => none

/-- The scalar literals whose value is a real. -/
def realLiteral : Mnemonic → Bool
  | .real | .nonnegative | .positive | .interval => true
  | _ => false

/-- The integer an operation's attribute of this name holds, if any. -/
def intAttribute (attributes : List (String × Attr)) (name : String) : Option Int :=
  match attributes.lookup name with
  | some (.int value) => some value
  | _ => none

/-- An operation's attributes as the container carries them, or `none` when a
real literal has no finite double. -/
def wireAttributes (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr)) :
    Option (List (String × WireAttr)) :=
  if mnemonic == .tensor then
    match result, attributes with
    | ty@(.tensor _ _), [("entries", entries)] =>
        (Attr.wireLiteral ty entries).map fun entries => [("entries", entries)]
    | _, _ => none
  else if realLiteral mnemonic then
    match intAttribute attributes "num", intAttribute attributes "den" with
    | some num, some den => (wireRational num den).map fun value => [("value", value)]
    | _, _ => none
  else
    match result, attributes with
    | ty@(.tensor _ _), [(name, entries)] =>
        (Attr.wireLiteral ty entries).map fun entries => [(name, entries)]
    | _, _ => some (attributes.map fun entry => (entry.1, entry.2.wire))

/-! ### Capacity

Choir's signed LEB128 attribute fields decode into `i64`, so an integer
literal outside that range has no image in the container, and neither has a
real literal past the largest finite double. The writer refuses such a module
by name rather than truncating it. -/

/-- The exclusive bound on an integer literal Choir's attribute table holds. -/
def integerLiteralBound : Int := 9223372036854775808

/-- Whether an integer literal fits Choir's attribute table. -/
def fitsLiteral (value : Int) : Bool :=
  -integerLiteralBound ≤ value && value < integerLiteralBound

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
def Op.encodable : Op → Bool
  | .mk mnemonic _ result attributes regions =>
      (match wireAttributes mnemonic result attributes with
        | some wired => wired.all (fun entry => entry.2.fits)
        | none => false)
        && Region.allEncodable regions

def Region.encodable : Region → Bool
  | .mk _ body _ => Op.allEncodable body

def Op.allEncodable : List Op → Bool
  | [] => true
  | op :: rest => op.encodable && Op.allEncodable rest

def Region.allEncodable : List Region → Bool
  | [] => true
  | region :: rest => region.encodable && Region.allEncodable rest

end

/-- Whether a module's literals all fit. -/
def Module.encodable (module : Module) : Bool :=
  if module.entry.literalCost.fits Limits.executing then module.entry.encodable else false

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
private def internIn {α : Type} [BEq α] (table : List α) (value : α) : Nat × List α :=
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
      let (_, tables) := tables.internDialect Mnemonic.dialect
      let (_, tables) := tables.internString typeName
      let (_, tables) := tables.internString (typeKey ty)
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
def define (tables : Tables) : Tables :=
  { tables with levels := tables.levels + 1 }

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

def typeId (tables : Tables) (ty : Ty) : Nat :=
  (tables.types.findIdx? (· == ty)).getD 0

def attributeId (tables : Tables) (attr : WireAttr) : Nat :=
  (tables.attributes.findIdx? (· == attr)).getD 0

end Tables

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
def insertAttribute {α : Type} (entry : String × α) :
    List (String × α) → List (String × α)
  | [] => [entry]
  | head :: rest =>
      if entry.1 < head.1 then entry :: head :: rest
      else head :: insertAttribute entry rest

/-- An operation's attributes in the order Choir holds them. -/
def sortAttributes {α : Type} : List (String × α) → List (String × α)
  | [] => []
  | entry :: rest => insertAttribute entry (sortAttributes rest)

/-! ### The interning walk

This reproduces `collectOperationTables`. For each operation, in order: its
name, its location, the types of its results, the types of its operands, then
each attribute's name and value. Its own result is given a level next, before
its regions, and each region's block argument is given a level on entry to
that block. -/

mutual

/-- Intern everything one operation names, then everything its regions do. -/
def collectOp (tables : Tables) : Op → Tables
  | .mk mnemonic operands result attributes regions =>
      let (_, tables) := tables.internString mnemonic.name
      let (_, tables) := tables.internType result
      let tables := collectOperands tables operands
      let tables :=
        collectAttributes tables
          (sortAttributes ((wireAttributes mnemonic result attributes).getD []))
      let tables := tables.define
      collectRegions tables regions

def collectOperands (tables : Tables) : List Nat → Tables
  | [] => tables
  | level :: rest => collectOperands (tables.internLevel level) rest

def collectAttributes (tables : Tables) : List (String × WireAttr) → Tables
  | [] => tables
  | (name, value) :: rest =>
      let (_, tables) := tables.internString name
      let (_, tables) := tables.internAttribute value
      collectAttributes tables rest

/-- A region's block argument takes the next level, then the body, then the
`church.yield` the writer appends to carry the region's result. -/
def collectRegion (tables : Tables) : Region → Tables
  | .mk argument body result =>
      let tables :=
        match argument with
        | none => tables
        | some ty =>
            let (_, tables) := tables.internType ty
            tables.define
      let tables := collectOps tables body
      let (_, tables) := tables.internString (Mnemonic.yield).name
      tables.internLevel result

def collectOps (tables : Tables) : List Op → Tables
  | [] => tables
  | op :: rest => collectOps (collectOp tables op) rest

def collectRegions (tables : Tables) : List Region → Tables
  | [] => tables
  | region :: rest => collectRegions (collectRegion tables region) rest

end

/-- Intern a whole module, starting from the wrapper Choir needs: a
`builtin.module` holding one `church.program` whose single region is the
lowered computation. -/
def collect (module : Module) (programAttributes : List (String × WireAttr) := []) : Tables :=
  let tables : Tables := {}
  let (_, tables) := tables.internString "builtin.module"
  let (_, tables) := tables.internString (Mnemonic.program).name
  let (_, tables) := tables.internType module.result
  let tables := tables.define
  let tables := collectAttributes tables (sortAttributes programAttributes)
  collectRegion tables module.entry

/-! ### The module section

An operation record is: name id, location id, result count and result type
ids, operand count and operand value ids, attribute count and name/value id
pairs, a byte saying whether properties follow, successor count, and region
count. Then, per region: block count, and per block the argument count with a
type and location id each, the operation count, and the operations. -/

/-- The terminator: no results, one operand, no attributes, no regions. -/
def writeYield (tables : Tables) (result : Nat) : Bytes :=
  uleb (tables.stringId (Mnemonic.yield).name)
    ++ uleb 0
    ++ uleb 0
    ++ uleb 1 ++ uleb result
    ++ uleb 0
    ++ Bytes.list [0]
    ++ uleb 0
    ++ uleb 0

mutual

/-- One operation's record. -/
def writeOp (tables : Tables) : Op → Bytes
  | .mk mnemonic operands result attributes regions =>
      let wired := (wireAttributes mnemonic result attributes).getD []
      uleb (tables.stringId mnemonic.name)
        ++ uleb 0
        ++ uleb 1 ++ uleb (tables.typeId result)
        ++ uleb operands.length ++ Bytes.flatMap uleb operands
        ++ uleb wired.length
        ++ Bytes.flatMap (fun entry =>
              uleb (tables.stringId entry.1) ++ uleb (tables.attributeId entry.2))
            (sortAttributes wired)
        ++ Bytes.list [0]
        ++ uleb 0
        ++ uleb regions.length
        ++ writeRegions tables regions

/-- One region: one block, its argument if it has one, then its body followed
by the `church.yield` that carries its result. -/
def writeRegion (tables : Tables) : Region → Bytes
  | .mk argument body result =>
      uleb 1
        ++ (match argument with
            | none => uleb 0
            | some ty => uleb 1 ++ uleb (tables.typeId ty) ++ uleb 0)
        ++ uleb (body.length + 1)
        ++ writeOps tables body
        ++ writeYield tables result

def writeOps (tables : Tables) : List Op → Bytes
  | [] => .empty
  | op :: rest => writeOp tables op ++ writeOps tables rest

def writeRegions (tables : Tables) : List Region → Bytes
  | [] => .empty
  | region :: rest => writeRegion tables region ++ writeRegions tables rest

end

/-! ### Sections -/

def stringsSection (tables : Tables) : Bytes :=
  uleb tables.strings.length ++ Bytes.flatMap bytes tables.strings

def dialectsSection (tables : Tables) : Bytes :=
  uleb tables.dialects.length
    ++ Bytes.flatMap (fun nameId => uleb nameId ++ uleb 0 ++ uleb 0) tables.dialects

/-- Every `church` type is a dialect type with a parameter key, so every
record is kind 0, the dialect id, the type name id, the byte 1, and the key
id. -/
def typesSection (tables : Tables) : Bytes :=
  uleb tables.types.length
    ++ Bytes.flatMap (fun ty =>
         Bytes.list [0] ++ uleb (tables.dialectId Mnemonic.dialect)
           ++ uleb (tables.stringId typeName)
           ++ Bytes.list [1] ++ uleb (tables.stringId (typeKey ty))) tables.types

/-- Integer attributes carry a signed LEB128 value, a width, and a sign flag;
Choir's decoder rebuilds the attribute from exactly those, so the width the
writer picks round-trips. An array carries its item count and each item's id,
and every item precedes it in the table. A float carries its eight bytes,
little-endian, and its width, 64. -/
def attributesSection (tables : Tables) : Bytes :=
  uleb tables.attributes.length
    ++ Bytes.flatMap (fun attr =>
         match attr with
         | .int value => Bytes.list [1] ++ sleb value ++ Bytes.list [64, 1]
         | .bool value => Bytes.list [3, if value then 1 else 0]
         | .string value => Bytes.list [4] ++ bytes value
         | .array items =>
             Bytes.list [8] ++ uleb items.length
               ++ Bytes.flatMap (fun item => uleb (tables.attributeId item)) items
         | .float bits => Bytes.list [2] ++ fixed 8 bits.toNat ++ Bytes.list [64])
       tables.attributes

/-- One location, `unknown`. -/
def locationsSection : Bytes := uleb 1 ++ Bytes.list [0]

/-- The module section: `builtin.module` holding one `church.program`. -/
def moduleSection (module : Module) (tables : Tables)
    (programAttributes : List (String × WireAttr) := []) : Bytes :=
  uleb (tables.stringId "builtin.module")
    ++ uleb 0 ++ uleb 0 ++ uleb 0 ++ uleb 0 ++ Bytes.list [0] ++ uleb 0
    ++ uleb 1
    ++ uleb 1 ++ uleb 0 ++ uleb 1
    ++ (uleb (tables.stringId (Mnemonic.program).name)
        ++ uleb 0
        ++ uleb 1 ++ uleb (tables.typeId module.result)
        ++ uleb 0 ++ uleb programAttributes.length
        ++ Bytes.flatMap (fun entry =>
            uleb (tables.stringId entry.1) ++ uleb (tables.attributeId entry.2))
            (sortAttributes programAttributes)
        ++ Bytes.list [0] ++ uleb 0
        ++ uleb 1
        ++ writeRegion tables module.entry)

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
  let offsets := sections.foldl (fun (acc : List Nat × Nat) piece =>
      (acc.1 ++ [acc.2], acc.2 + piece.size)) ([], start) |>.1
  let header :=
    Bytes.list ("SLIRBC1".toUTF8.toList ++ [0])
      ++ fixed 4 12
      ++ Bytes.list [1, 8]
      ++ fixed 2 0
      ++ fixed 8 headerBytes
      ++ fixed 8 sections.length
      ++ fixed 8 0
  let table :=
    Bytes.flatMap (fun entry =>
      fixed 4 entry.1 ++ fixed 4 0 ++ fixed 8 entry.2.1 ++ fixed 8 entry.2.2.size)
      (sectionKinds.zip (offsets.zip sections))
  header ++ table ++ Bytes.flatMap id sections

/-- The bytes of a module, as Choir's version 12 container, in the free sink. -/
def encodeBytes (module : Module) (programAttributes : List (String × WireAttr) := []) : Bytes :=
  let tables := collect module programAttributes
  container
    [stringsSection tables, dialectsSection tables, typesSection tables,
      attributesSection tables, locationsSection, moduleSection module tables programAttributes]

/-- The bytes of a module, as Choir's version 12 container. -/
def encode (module : Module) (programAttributes : List (String × WireAttr) := []) : List UInt8 :=
  (encodeBytes module programAttributes).toList

/-- Write a module, or refuse it because a literal has no image in the container. -/
def write (module : Module) : Option (List UInt8) :=
  if module.encodable then some (encode module) else none

/-- Declare capacity and, optionally, an input bound. Neither is a growth
certificate: the native mirror still checks the actual producer graph.
Native ingress later owes each active length <= inputBound <= capacity. -/
def writeLists (module : Module) (capacity : Nat) (inputBound : Option Nat := none) :
    Option (List UInt8) :=
  if capacity < integerLiteralBound.toNat && inputBound.getD 0 ≤ capacity && module.encodable then
    let attributes := [("list_capacity", WireAttr.int (Int.ofNat capacity))] ++
      inputBound.toList.map (fun bound => ("list_input_bound", WireAttr.int (Int.ofNat bound)))
    some (encode module attributes)
  else none

/-- A module whose literals fit has bytes. -/
@[trust_claim] theorem write_encodable (module : Module) (fits : module.encodable = true) :
    (write module).isSome = true := by
  simp [write, fits]

/-- `write`'s bytes as a `NatBytes`, for a kernel check that runs no list. -/
def writeNat (module : Module) : Option NatBytes :=
  if module.encodable then some (encodeBytes module).toNat else none

/-- The kernel check of `writeNat` speaks for `write`. -/
theorem writeNat_eq (module : Module) : writeNat module = (write module).map NatBytes.ofList := by
  by_cases fits : module.encodable = true <;>
    simp [writeNat, write, encode, fits, Bytes.toNat_eq]

/-- So a kernel check of `writeNat` against `ofList bytes` gives `write`'s bytes. -/
theorem write_of_writeNat {modules : Option Module} {bytes : List UInt8}
    (checked : modules.bind writeNat = some (NatBytes.ofList bytes)) :
    modules.bind write = some bytes := by
  cases modules with
  | none => simp at checked
  | some module =>
      obtain ⟨written, wrote, same⟩ := Option.map_eq_some_iff.mp ((writeNat_eq module).symm.trans checked)
      simpa [NatBytes.ofList_injective same] using wrote

/-- The version this writer produces, and the only version Choir reads. -/
def formatVersion : Nat := 12

end RePPL.Choir
