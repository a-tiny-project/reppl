module

public import RePPL.Api
public import RePPL.Choir.Dialect.Signature
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section



set_option autoImplicit false

namespace RePPL.Choir.Dialect.Limits

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- Memory budget for dynamic data structures (such as lists of observations
`List ℝ` or trees) during a single compiled sampler call, measured in 64-bit
words so execution stays inside a predictable, bounded arena.

`words` caps total arena storage for both imported inputs and data allocated
during the call, while `inputWords` bounds the size of incoming declared-data
arguments. This budget is separate from state-loop iteration limits (`Loops`)
and the native workspace byte budget.

**Obligations.** Required whenever a lowered module uses declared data: `words`
must be at most `2^63 - 1`, and `inputWords` must be `some k` with `k ≤ words`
whenever the program's argument contains declared data (`none` supplies no
input bound, rather than an unlimited one).

**Surface spelling.** Passed via `(data := some ⟨1 <<< 16, none⟩)` or
`(data := some { words := 1 <<< 16, inputWords := some (listWords .real 8) })`
to `compileClosed`, `compileOpen`, or `compileAt`. -/
@[api execution]
structure DataPolicy where
  /-- Total arena capacity in 64-bit words, at most `2^63 - 1`. Zero is valid
  when execution needs no stored data. -/
  words : Nat
  /-- Maximum input-data words. Required for declared-data arguments and at
  most `words`. `none` supplies no input bound, rather than an unlimited one. -/
  inputWords : Option Nat
  deriving DecidableEq, Repr

def DataPolicy.wordBound : Nat := 2 ^ 63 - 1

/-- Reason why Choir declined to emit a compiled module before running it
because the supplied `DataPolicy` did not cover the program's declared-data
memory needs (`missing`, `unbounded`, or out-of-range word counts).

Catching missing or undersized policies statically avoids silent truncation and
keeps compile-time configuration errors distinct from runtime arena exhaustion.

**Obligations.** Resolved before compilation by supplying a valid `DataPolicy`
covering both total arena capacity and any declared-data input size.

**Surface spelling.** Returned inside module-writing errors or surfaced by
`compileClosed`, `compileOpen`, or `compileAt` as an `IO` error message. -/
@[api execution]
inductive DataRefusal where
  /-- The module contains declared data but no `DataPolicy` was supplied. -/
  | missing
  /-- The argument contains declared data but the supplied policy has no
  `inputWords` bound. -/
  | unbounded
  /-- The declared arena capacity exceeds `DataPolicy.wordBound` (`2^63 - 1`).
  `declared` is the requested number of 64-bit words. -/
  | words (declared : Nat)
  /-- The input-data bound exceeds the arena capacity. `bound` and `arena`
  are counts of 64-bit words from the supplied policy. -/
  | inputWords (bound arena : Nat)
  deriving DecidableEq, Repr

def DataRefusal.describe : DataRefusal → String
  | .missing => "the module holds declared data and declares no data arena"
  | .unbounded => "the module takes declared data and its data policy declares no input bound"
  | .words declared => s!"the data arena of {declared} words is past signed native addressing"
  | .inputWords bound arena => s!"the data input bound {bound} is past the arena's {arena} words"

def DataPolicy.check (policy : DataPolicy) : Except DataRefusal Unit := do
  unless policy.words ≤ wordBound do throw (.words policy.words)
  if let some bound := policy.inputWords then
    unless bound ≤ policy.words do throw (.inputWords bound policy.words)

def entries (shape : Shape) : Nat := shape.foldr (· * ·) 1

def scalarRegisters : Nat := 16

end RePPL.Choir.Dialect.Limits

namespace RePPL.Ch.Ty

/-- The lanes a value of this type crosses in, by the rule `signature.zig`
opens with. `unit` has none. A scalar is one, an atom among them, as its index
in the program's table of atoms. An index is one per axis. A product is its
two sides' lanes, a sum a tag and both sides' lanes, and a tensor its entries'
lanes. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.lanes (ty : Syntax.Type.Ty) : Nat :=
  match ty with
  | .unit => 0
  | .bool | .atom | .nat | .real _ => 1
  | .index shape => shape.length
  | .product left right => left.lanes + right.lanes
  | .sum left right => 1 + left.lanes + right.lanes
  | .tensor shape element => RePPL.Choir.Dialect.Limits.entries shape * element.lanes
  | .arrow _ _ | .thunk _ _ => 0
  | .data _ _ _ => 1

/-- Whether a declaration lies anywhere in this type, in a function's argument
or result and a suspension's result included. The runtime has no layout for
one yet. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.declared : Syntax.Type.Ty → Bool
  | .data _ _ _ => true
  | .product left right | .sum left right | .arrow left right => left.declared || right.declared
  | .tensor _ element | .thunk _ element => element.declared
  | .unit | .bool | .atom | .nat | .real _ | .index _ => false

/-- Whether the runtime carries this type. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.carried (ty : Syntax.Type.Ty) : Bool :=
  match ty with
  | .unit | .bool | .atom | .nat | .real _ | .index _ => true
  | .product left right | .sum left right => left.carried && right.carried
  | .tensor _ element => element.carried
  | .arrow _ _ | .thunk _ _ | .data _ _ _ => false

/-- Derive a carried value's bytes before allocation. Arbitrary-precision
counts are compared before conversion to native offsets or buffer lengths. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.bufferBytes (ty : Syntax.Type.Ty) (budget : Nat) :
    Except String Nat := do
  unless ty.carried do throw "type has no carried layout"
  let bytes := 8 * ty.lanes
  unless bytes < 2 ^ 63 do throw "value exceeds signed native addressing"
  unless bytes ≤ budget do throw "value exceeds the caller's byte budget"
  return bytes

/-- Whether a value of this type holds a tensor, so that conversion keeps it in
the caller's workspace rather than as scalars. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.bearing : Syntax.Type.Ty → Bool
  | .tensor _ _ => true
  | .product left right | .sum left right => left.bearing || right.bearing
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .arrow _ _ | .thunk _ _ | .data _ _ _ =>
      false

def _root_.RePPL.Ch.Syntax.Type.Ty.registerWidthAlgebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun _ => Nat) (fun _ => Unit) (fun _ => Unit) where
  unit := 0
  bool := 1
  atom := 1
  nat := 1
  real := fun domain => if domain == .nonneg || domain == .positive then 2 else 1
  index := fun shape => shape.length
  product := fun _ _ left right => left () + right ()
  sum := fun _ _ left right => 1 + left () + right ()
  arrow := fun _ _ _ _ => 0
  tensor := fun shape _ element => RePPL.Choir.Dialect.Limits.entries shape * element ()
  thunk := fun _ _ _ => 0
  data := fun _ _ _ _ => 1
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def _root_.RePPL.Ch.Syntax.Type.Ty.registerWidth (ty : Syntax.Type.Ty) : Nat :=
  Syntax.Type.Fold.TyFold.Lazy.walk Syntax.Type.Ty.registerWidthAlgebra ty

def _root_.RePPL.Ch.Syntax.Type.Ty.aggregate (ty : Syntax.Type.Ty) : Bool :=
  ty.bearing || decide (RePPL.Choir.Dialect.Limits.scalarRegisters < ty.registerWidth)

/-- The nodes the runtime lays a type out as: one per scalar, product, sum,
and tensor, and an index as a right-nested product of one coordinate per axis,
or a unit at no axes. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.nodes : Syntax.Type.Ty → Nat
  | .index [] => 1
  | .index shape => 2 * shape.length - 1
  | .product left right | .sum left right => 1 + left.nodes + right.nodes
  | .tensor _ element => 1 + element.nodes
  | .unit | .bool | .atom | .nat | .real _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => 1

/-- The most axes of any shape in a type. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.rank : Syntax.Type.Ty → Nat
  | .index shape => shape.length
  | .tensor shape element => max shape.length element.rank
  | .product left right | .sum left right => max left.rank right.rank
  | .unit | .bool | .atom | .nat | .real _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => 0

end RePPL.Ch.Ty

namespace RePPL.Choir.Dialect.Limits

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- The bounds of the church runtime's `Limits` that a module's shape decides.
Each field is named as the runtime's capacity names it. -/
structure _root_.RePPL.Choir.Dialect.Limits where
  /-- Regions open inside one another, the program's own first. -/
  nestingDepth : Nat
  /-- Distinct atoms one program names. -/
  atoms : Nat
  /-- Lanes in one value that holds no tensor. -/
  lanes : Nat
  /-- Lanes in a loop's value that holds no tensor. -/
  loopLanes : Nat
  /-- Nodes in one type. -/
  typeNodes : Nat
  /-- Bytes in one type key. -/
  typeBytes : Nat
  /-- Axes in one shape. -/
  rank : Nat
  /-- Capacity claim: 1024 lanes bound literal buffers to 8192 bytes; count all
  entries recursively. Operations stop a table at 1023 lanes, nodes a real one at 682. -/
  literalLanes : Nat
  /-- Capacity claim: 12288 pre-rounding payload bytes bound integer magnitudes
  and attribute tags independently of buffer lanes. Real/natural/index leaves
  cost at least a native word plus tags; bool costs two payload bytes but an
  eight-byte lane. Aggregate lanes, not payload bytes, bound native tables.
  Naturals below 2^55 fit at eleven bytes plus tags; larger magnitudes reach
  this cap before the lanes. -/
  literalBytes : Nat
  /-- Capacity claim: 2048 nodes have at most 2047 array edges, whose native handles fit in 48 KiB. -/
  literalNodes : Nat
  /-- Capacity claim: 64 frames of slice and cursor use 1536 native compile-stack bytes. -/
  literalDepth : Nat
  /-- Capacity claim: 4096 core operations; empty literals spend one origin, nonempty
  literals at least eleven table-copy operations or four per lane plus one, per visit. -/
  literalOperations : Nat
  deriving DecidableEq, Repr

/-- The runtime's figures where it executes programs, which today is x86_64
Linux. Choir's aarch64 emitter carries the same figures, though the church
runtime does not execute there yet. A loop's value has 14 lanes because the
target's `scf.while` carries 16 values and a loop spends two on its attempt
count and its tag. -/
def executing : Limits where
  nestingDepth := 0
  atoms := 0
  lanes := scalarRegisters
  loopLanes := 14
  typeNodes := 0
  typeBytes := 65535
  rank := 0
  literalLanes := 1024
  literalBytes := 12288
  literalNodes := 2048
  literalDepth := 64
  literalOperations := 4096

/-- A bound of `Limits`. -/
inductive Bound where
  | nestingDepth
  | atoms
  | lanes
  | loopLanes
  | typeNodes
  | typeBytes
  | rank
  | literalLanes
  | literalBytes
  | literalNodes
  | literalDepth
  | literalOperations
  deriving DecidableEq, Repr

/-- What a bound counts, for a message. -/
def Bound.counts : Bound → String
  | .nestingDepth => "nested regions"
  | .atoms => "distinct atoms"
  | .lanes => "lanes in a value that holds no tensor"
  | .loopLanes => "lanes in a loop's value"
  | .typeNodes => "nodes in a type"
  | .typeBytes => "bytes in a type key"
  | .rank => "axes in a shape"
  | .literalLanes => "literal lanes"
  | .literalBytes => "literal bytes"
  | .literalNodes => "literal attribute nodes"
  | .literalDepth => "literal attribute depth"
  | .literalOperations => "expanded literal operations"

/-- A bound a module does not fit: the bound, its limit, and the module's
count. -/
structure Refusal where
  bound : Bound
  limit : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- What the module needs and what the runtime holds. -/
def Refusal.describe (refusal : Refusal) : String :=
  s!"the module needs {refusal.count} {refusal.bound.counts} and the church runtime holds \
    {refusal.limit}"

/-- Why a module is not admitted: a bound, or a tensor literal with a
noncanonical attribute list. -/
inductive Admission where
  | bound (refusal : Refusal)
  | tensorAttributes
  deriving DecidableEq

/-- Literal costs before enumeration or wire rounding. Rational leaves spend
three attribute nodes, even though their wire spelling is one float. -/
structure LiteralCost where
  lanes : Nat := 0
  bytes : Nat := 0
  nodes : Nat := 0
  depth : Nat := 0
  operations : Nat := 0
  deriving DecidableEq, Repr

/-- Add simultaneous costs; depth is the greatest nesting, not their sum. -/
def LiteralCost.add (a b : LiteralCost) : LiteralCost :=
  ⟨a.lanes + b.lanes, a.bytes + b.bytes, a.nodes + b.nodes, max a.depth b.depth,
    a.operations + b.operations⟩

/-- Seven payload bits per LEB byte. This counts without constructing bytes. -/
def literalUlebBytes (value : Nat) : Nat := max 1 ((value.log2 + 7) / 7)

/-- Signed LEB counts its sign bit, including negative sign extension. -/
def literalSlebBytes (value : Int) : Nat :=
  let magnitude := if value < 0 then (-value - 1).toNat else value.toNat
  max 1 ((magnitude.log2 + 8) / 7)

/-- Strip rank-zero tensor wrappers, which add no attribute wrapper. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.literalLeaf : Ty → Ty
  | .tensor [] element => element.literalLeaf
  | ty => ty

/-- The least pre-rounding payload, with scalar word floors and tags. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.literalPayloadFloor : Ty → Nat
  | .bool => 2
  | .nat => 11
  | .real _ => 10
  | .index shape => 1 + literalUlebBytes shape.length + 11 * shape.length
  | .product left right => 2 + left.literalPayloadFloor + right.literalPayloadFloor
  | .tensor shape element =>
      shape.foldr (fun extent rest => 1 + literalUlebBytes extent + extent * rest)
        element.literalPayloadFloor
  | .unit | .atom | .sum _ _ | .arrow _ _ | .thunk _ _
  | .data _ _ _ => 0

/-- Array wrappers are charged even when their entries have no lanes. A zero
extent cuts off all deeper attributes. -/
def literalArrayCost (shape : Shape) (leaf : Nat × Nat) : Nat × Nat :=
  shape.foldr (fun extent rest => (1 + extent * rest.1, if extent = 0 then 1 else 1 + rest.2)) leaf

/-- The literal attribute tree's nodes and depth, decided from its type. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.literalAttributes : Ty → Nat × Nat
  | .real _ => (3, 2)
  | .bool | .nat => (1, 1)
  | .index shape => (1 + shape.length, if shape.isEmpty then 1 else 2)
  | .product left right =>
      let a := left.literalAttributes
      let b := right.literalAttributes
      (1 + a.1 + b.1, 1 + max a.2 b.2)
  | .tensor shape element => literalArrayCost shape element.literalAttributes
  | .unit | .atom | .sum _ _ | .arrow _ _ | .thunk _ _
  | .data _ _ _ => (0, 0)

/-- A tensor's workspace words and a conservative operation bound: one view
origin for an empty literal; otherwise at least eleven table-copy operations
or four per lane plus one. Count each visited literal again when conversion inlines it. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.literalCost (ty : Ty) : LiteralCost :=
  let tree := ty.literalAttributes
  ⟨ty.lanes, ty.literalPayloadFloor, tree.1, tree.2,
    if ty.lanes = 0 then 1 else max 11 (1 + 4 * ty.lanes)⟩

/-- The literal fits every independently named budget. -/
@[trust_claim] def LiteralCost.fits (limits : Limits) (cost : LiteralCost) : Bool :=
  decide (cost.lanes ≤ limits.literalLanes ∧
    cost.bytes ≤ limits.literalBytes ∧
    cost.nodes ≤ limits.literalNodes ∧
    cost.depth ≤ limits.literalDepth ∧
    cost.operations ≤ limits.literalOperations)

namespace Limits

/-- Refuse a count past its bound. -/
def _root_.RePPL.Choir.Dialect.Limits.check (bound : Bound) (limit count : Nat) :
    Except Admission Unit :=
  if count ≤ limit then pure () else throw (.bound ⟨bound, limit, count⟩)

def _root_.RePPL.Choir.Dialect.Limits.checkOptional (bound : Bound) (limit count : Nat) :
    Except Admission Unit :=
  if limit = 0 then pure () else check bound limit count

/-- Check a type: where the runtime lays it out, its key's bytes, the axes of
each shape in it, and its nodes. A type with no layout is not counted. A declaration's own limits and its
arena are the runtime's to check. -/
def _root_.RePPL.Choir.Dialect.Limits.admitType (limits : Limits) (ty : Ty) :
    Except Admission Unit := do
  unless ty.carried do return
  check .typeBytes limits.typeBytes (typeKey ty).utf8ByteSize
  checkOptional .rank limits.rank ty.rank
  checkOptional .typeNodes limits.typeNodes ty.nodes

/-- Check a scalar value's lanes: a loop's against the loop bound, and any
other against the scalar bound. Aggregates cross in workspace memory. -/
def _root_.RePPL.Choir.Dialect.Limits.admitValue (limits : Limits) (loop : Bool) (ty : Ty) :
    Except Admission Unit := do
  unless ty.carried && !ty.aggregate do return
  if loop then check .loopLanes limits.loopLanes ty.lanes else check .lanes limits.lanes ty.lanes

/-- Check a state loop's lanes: its `scf.while` carries the state's lanes
beside the result's, so the two together are a loop's value. A result that
holds a tensor crosses in a buffer and is not counted. -/
def _root_.RePPL.Choir.Dialect.Limits.admitStateLoop (limits : Limits) (state result : Ty) :
    Except Admission Unit := do
  unless result.carried && !result.bearing do return
  check .loopLanes limits.loopLanes (state.lanes + result.lanes)

/-- Refuse before encoding or native staging spends this literal's costs. -/
@[trust_claim] def _root_.RePPL.Choir.Dialect.Limits.admitLiteral (limits : Limits)
    (cost : LiteralCost) : Except Admission Unit := do
  check .literalLanes limits.literalLanes cost.lanes
  check .literalBytes limits.literalBytes cost.bytes
  check .literalNodes limits.literalNodes cost.nodes
  check .literalDepth limits.literalDepth cost.depth
  check .literalOperations limits.literalOperations cost.operations

end Limits

mutual

/-- How deep an operation's regions nest. -/
def _root_.RePPL.Choir.Dialect.Op.depth : Op → Nat
  | .mk _ _ _ _ regions => Region.depths regions

/-- How deep a region and the regions in it nest, itself counted. -/
def _root_.RePPL.Choir.Dialect.Region.depth : Region → Nat
  | .mk _ body _ => 1 + Op.depths body

def _root_.RePPL.Choir.Dialect.Op.depths : List Op → Nat
  | [] => 0
  | op :: rest => max op.depth (Op.depths rest)

def _root_.RePPL.Choir.Dialect.Region.depths : List Region → Nat
  | [] => 0
  | region :: rest => max region.depth (Region.depths rest)

end

/-- The complete attribute schema of a tensor literal. -/
def canonicalTensorAttributes : List (String × Attr) → Bool
  | [("entries", _)] => true
  | _ => false

mutual

/-- Check the type of an operation's value and its lanes, then its regions. -/
def _root_.RePPL.Choir.Dialect.Op.admit (limits : Limits) : Op → Except Admission Unit
  | .mk mnemonic _ result attrs regions =>
      do
        if mnemonic == .tensor && !canonicalTensorAttributes attrs then throw .tensorAttributes
        limits.admitType result
        match mnemonic, regions with
        | .stateLoop, [.mk (some state) _ _] => limits.admitStateLoop state result
        | _, _ => limits.admitValue false result
        Region.admitAll limits regions

/-- Check a region's argument, as a type and as a value, then its
operations. -/
def _root_.RePPL.Choir.Dialect.Region.admit (limits : Limits) : Region → Except Admission Unit
  | .mk argument body _ =>
      do
        if let some ty := argument then
          limits.admitType ty
          limits.admitValue false ty
        Op.admitAll limits body

def _root_.RePPL.Choir.Dialect.Op.admitAll (limits : Limits) : List Op → Except Admission Unit
  | [] => pure ()
  | op :: rest =>
      do
        Op.admit limits op
        Op.admitAll limits rest

def _root_.RePPL.Choir.Dialect.Region.admitAll (limits : Limits) :
    List Region → Except Admission Unit
  | [] => pure ()
  | region :: rest =>
      do
        Region.admit limits region
        Region.admitAll limits rest

end

mutual

/-- Count an existing attribute without making its wire spelling. -/
def _root_.RePPL.Choir.Dialect.Attr.literalTree : Attr → Nat × Nat
  | .array items => let tree := Attr.literalTrees items; (1 + tree.1, 1 + tree.2)
  | _ => (1, 1)

def _root_.RePPL.Choir.Dialect.Attr.literalTrees : List Attr → Nat × Nat
  | [] => (0, 0)
  | item :: rest =>
      let a := item.literalTree
      let b := Attr.literalTrees rest
      (a.1 + b.1, max a.2 b.2)

end

mutual

/-- Count exact integer payloads before rounding. Real leaves have the same
10-byte floor as their native float; coordinate and natural leaves include
at least their eight-byte lane plus tag, width and signedness. -/
def _root_.RePPL.Choir.Dialect.Attr.literalPayload (ty : Ty) : Attr → Nat
  | .int value => if ty.literalLeaf == .nat then 3 + max 8 (literalSlebBytes value) else 4097
  | .bool _ => if ty.literalLeaf == .bool then 2 else 4097
  | .string _ => 4097
  | .array items =>
      match ty.literalLeaf with
      | .real _ =>
          match items with
          | [.int num, .int den] => max 10 (8 + literalSlebBytes num + literalSlebBytes den)
          | _ => 4097
      | .product left right =>
          match items with
          | [first, second] => 2 + first.literalPayload left + second.literalPayload right
          | _ => 4097
      | .index _ => 1 + literalUlebBytes items.length + Attr.literalPayloads .nat items
      | .tensor (_ :: rest) element =>
          1 + literalUlebBytes items.length + Attr.literalPayloads (.tensor rest element) items
      | _ => 4097
termination_by attr => sizeOf attr

def _root_.RePPL.Choir.Dialect.Attr.literalPayloads (ty : Ty) : List Attr → Nat
  | [] => 0
  | item :: rest => item.literalPayload ty + Attr.literalPayloads ty rest
termination_by items => sizeOf items

end

mutual

/-- Aggregate literal expansion. Admission requires the canonical entries
attribute, so its typed tree accounts for the complete tensor payload. -/
def _root_.RePPL.Choir.Dialect.Op.literalCost : Op → LiteralCost
  | .mk mnemonic _ result attrs regions =>
      let child := Region.literalCosts regions
      if mnemonic == .tensor then
        let cost := result.literalCost
        let entries := attrs.lookup "entries"
        let tree := (entries.map Attr.literalTree).getD (0, 0)
        let payload := (entries.map (Attr.literalPayload result)).getD 0
        child.add
          { cost with
            bytes := max cost.bytes payload
            nodes := max cost.nodes tree.1
            depth := max cost.depth tree.2 }
      else child

def _root_.RePPL.Choir.Dialect.Region.literalCost : Region → LiteralCost
  | .mk _ body _ => Op.literalCosts body

def _root_.RePPL.Choir.Dialect.Op.literalCosts : List Op → LiteralCost
  | [] => {}
  | op :: rest => op.literalCost.add (Op.literalCosts rest)

def _root_.RePPL.Choir.Dialect.Region.literalCosts : List Region → LiteralCost
  | [] => {}
  | region :: rest => region.literalCost.add (Region.literalCosts rest)

end

/-- Check a module against `limits` in a fixed order, the order the runtime
reads its parts: the longer of its signature's keys, which the caller hands it
with the module; its nesting, then its atoms; the key of
the program's value and the types it reads the signature from; then each
operation in turn. A module past several bounds is refused for the first in
this order. This admits a layout; a declaration's arena is the data
policy's. -/
def _root_.RePPL.Choir.Dialect.Module.admit (limits : Limits) (module : Module) :
    Except Admission Unit := do
  let signature := module.signature
  Limits.check .typeBytes limits.typeBytes
    (max (typeKey signature.argument).utf8ByteSize (typeKey signature.answer).utf8ByteSize)
  Limits.checkOptional .nestingDepth limits.nestingDepth module.entry.depth
  Limits.checkOptional .atoms limits.atoms module.atoms.size
  Limits.check .typeBytes limits.typeBytes (typeKey module.result).utf8ByteSize
  let (argument, value) := module.parts
  limits.admitType argument
  limits.admitValue false argument
  limits.admitType value
  Region.admit limits module.entry
  limits.admitLiteral module.entry.literalCost

/-- The checks of `Module.admit` that read no string's size: its nesting, the
types it reads the signature from, and each operation in turn. -/
def _root_.RePPL.Choir.Dialect.Module.admitShape (limits : Limits) (module : Module) :
    Except Admission Unit := do
  Limits.checkOptional .nestingDepth limits.nestingDepth module.entry.depth
  let (argument, value) := module.parts
  limits.admitType argument
  limits.admitValue false argument
  limits.admitType value
  Region.admit limits module.entry
  limits.admitLiteral module.entry.literalCost

theorem check_bind_eq_ok (bound : Bound) (limit count : Nat) (rest : Unit → Except Admission Unit) :
    (Limits.check bound limit count >>= rest) = .ok () ↔ count ≤ limit ∧ rest () = .ok () := by
  by_cases within : count ≤ limit
  · simp only [Limits.check, within, ↓reduceIte, true_and]
    exact Iff.rfl
  · simp only [Limits.check, within, ↓reduceIte, false_and, iff_false]
    exact fun refused => by cases refused

theorem checkOptional_bind_eq_ok (bound : Bound) (limit count : Nat)
    (rest : Unit → Except Admission Unit) :
    (Limits.checkOptional bound limit count >>= rest) = .ok () ↔
      (limit = 0 ∨ count ≤ limit) ∧ rest () = .ok () := by
  by_cases unlimited : limit = 0
  · simp [Limits.checkOptional, unlimited]
  · simp [Limits.checkOptional, unlimited, Limits.check_bind_eq_ok]

/-- A module is admitted exactly when its keys and its atoms fit and its shape
is admitted. The kernel reads the shape; the bounds on string sizes are stated
apart so each can be proved by its own count. -/
theorem _root_.RePPL.Choir.Dialect.Module.admit_eq_ok_iff (limits : Limits) (module : Module) :
    module.admit limits = .ok () ↔
      max (typeKey module.signature.argument).utf8ByteSize
            (typeKey module.signature.answer).utf8ByteSize ≤ limits.typeBytes ∧
        (limits.atoms = 0 ∨ module.atoms.size ≤ limits.atoms) ∧
        (typeKey module.result).utf8ByteSize ≤ limits.typeBytes ∧
        module.admitShape limits = .ok () := by
  simp only [Module.admit, Module.admitShape, Limits.check_bind_eq_ok, Limits.checkOptional_bind_eq_ok]
  constructor
  · rintro ⟨keys, nesting, atoms, result, rest⟩
    exact ⟨keys, atoms, result, nesting, rest⟩
  · rintro ⟨keys, atoms, result, nesting, rest⟩
    exact ⟨keys, nesting, atoms, result, rest⟩

/-- Admission from counts the kernel reads: the region's atoms bound the table. -/
theorem _root_.RePPL.Choir.Dialect.Module.admit_toBool (limits : Limits) (module : Module)
    (keys : max (typeKey module.signature.argument).utf8ByteSize
        (typeKey module.signature.answer).utf8ByteSize ≤ limits.typeBytes)
    (atoms : limits.atoms = 0 ∨ (Signature.regionAtoms module.entry []).length ≤ limits.atoms)
    (result : (typeKey module.result).utf8ByteSize ≤ limits.typeBytes)
    (shape : (module.admitShape limits).toBool = true) : (module.admit limits).toBool = true := by
  have accepted : module.admitShape limits = .ok () := by
    cases outcome : module.admitShape limits with
    | ok value => rfl
    | error refusal => rw [outcome] at shape; cases shape
  rw [(Module.admit_eq_ok_iff limits module).2
      ⟨keys, atoms.elim Or.inl (fun bound => Or.inr (Nat.le_trans (Module.atoms_size_le module) bound)), result, accepted⟩]
  rfl

end RePPL.Choir.Dialect.Limits

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
