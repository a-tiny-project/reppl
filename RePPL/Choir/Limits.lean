import RePPL.Choir.Signature
import Trust.Claim

/-! The bounds a module must fit for the church runtime to compile it.

The runtime that compiles a written module, `choir/src/runtime.zig`, claims
its memory once, so every count a program can grow has a bound, and the
runtime states each in its `Limits`: a program's operations, how deep its
regions nest, the distinct atoms it names, the lanes of a value that holds no
tensor, the lanes of a loop's payload, and a type's nodes, key bytes, and
axes. A module past one is refused there by name, with the bound, its limit,
and the count it asked for.

`Limits` is the part of those bounds that a module's shape decides, and
`Module.admit` checks a module against them before any byte is written, so a
program past a bound is refused in its own terms: how many operations it has,
not how far a walk got before it stopped. `RePPL.Church.compileAs` reads the
figures from the runtime it compiles with and checks against those.
`Limits.executing` is the same figures as a constant, for a caller with no
runtime, such as a kernel reduction. They are the figures of a runtime that
executes programs; one that executes nothing compiles no program and reports
no loop lanes. The church tests compare the constant with the runtime they run
on, so the two cannot drift apart unnoticed.

`admit` counts what the runtime counts.

- Keys: the signature's argument and answer keys, which the caller hands the
  runtime with the module, a loop's `sum unit` included, and the key of the
  program's value.
- Operations: every operation in the program's region tree, with the
  `church.yield` the writer closes each region with. That is `Region.size`,
  which counts a region where the writer writes its yield.
- Nesting: regions open inside one another, the program's own first. The
  runtime's walk enters one region at a time, so a case's two arms take one
  level, not two.
- Atoms: the distinct values of the module's `church.atom` operations, its
  table of atoms (`Module.atoms`), which the runtime holds while it compiles.
- Types: every type the module names that the runtime lays out, one with no
  function, list, or thunk in it, by the rule `signature.zig` lays a type out
  by: its key's bytes, the axes of each shape in it, and its nodes.
- Lanes: every value that holds no tensor, which conversion keeps as scalars:
  each operation's, the program's argument, and each region's argument, which
  is a case's payload, a map's entry, or a closure's parameter. A case reads
  both payloads of a sum it holds in memory, and a map reads its entry, as
  scalars. A loop's value crosses each attempt in one `scf.while` beside the
  attempt count and the tag, so it has a bound of its own.

The runtime refuses only a type or a value its conversion reaches, and it
reaches the body and the parameter of a closure only where the closure is
applied. `admit` counts every operation and region, so it refuses at least
what the runtime refuses for these bounds, and more only for a closure that no
application reaches.

A module past one bound is refused for that bound by both, with the same
outcome. A module past several is refused by `admit` for the first in its own
fixed order, which need not be the bound the runtime's walk meets first: a
deep region early in a long program meets the runtime's nesting bound before
its operation bound, while `admit` counts the operations first.

The runtime also bounds what only its conversion sees: steps, bindings, and
prefix sums, which grow with how often a closure body is inlined, and frames,
one for each region conversion has entered and not finished and one for each
application open. It refuses those by name with the same record, and a module
that passes `admit` can still meet them. A module within the nesting bound
that applies no closure stays within frames.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

/-- The list contract retained by an admitted native program. An absent
policy differs from capacity zero; an absent ingress bound differs from zero. -/
structure ListPolicy where
  capacity : Nat
  inputBound : Option Nat
  deriving DecidableEq, Repr

/-- The capacity no declaration reaches, as native offsets are signed words:
the first integer the container refuses (`Tests.ChoirListPolicy.capacity_bound`). -/
def ListPolicy.capacityBound : Nat := 2 ^ 63

/-- Why a module's lists are not admitted. Each case answers to an error of the
native list policy, two of them to one: `missing` and `unbounded` to a missing
policy, `capacity` to a capacity at or past the bound, `inputBound` to an input
bound past the capacity, and `element` to an element with no layout. -/
inductive ListRefusal where
  | missing
  | unbounded
  | capacity (declared : Nat)
  | inputBound (bound capacity : Nat)
  | element (ty : Ty)
  deriving DecidableEq

/-- What refused, in a sentence. -/
def ListRefusal.describe : ListRefusal → String
  | .missing => "the module holds a list and declares no list capacity"
  | .unbounded => "the module takes an argument and its list policy declares no input bound"
  | .capacity declared => s!"the list capacity {declared} is past signed native addressing"
  | .inputBound bound limit => s!"the list input bound {bound} is past the capacity {limit}"
  | .element ty => s!"the church runtime lays out no list of {typeKey ty}"

/-- Refuse a declaration out of range, whether or not a list uses it. Reserved
bytes are checked separately, against the caller's budget. -/
def ListPolicy.check (policy : ListPolicy) : Except ListRefusal Unit := do
  unless policy.capacity < capacityBound do throw (.capacity policy.capacity)
  if let some bound := policy.inputBound then
    unless bound ≤ policy.capacity do throw (.inputBound bound policy.capacity)

/-- The entries of a tensor of this shape: the product of its extents, and one
at no axes. -/
def entries (shape : Shape) : Nat :=
  shape.foldr (· * ·) 1

end RePPL.Choir

namespace RePPL.Ch.Ty

/-- The lanes a value of this type crosses in, by the rule `signature.zig`
opens with. `unit` has none. A scalar is one, an atom among them, as its index
in the program's table of atoms. An index is one per axis. A product is its
two sides' lanes, a sum a tag and both sides' lanes, and a tensor its entries'
lanes. A list reserves a length word and capacity times its list-free
element lanes. Missing policy has no list layout; bufferBytes refuses it. -/
def lanes (ty : Ty) (policy : Option RePPL.Choir.ListPolicy := none) : Nat :=
  match ty with
  | .unit => 0
  | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval => 1
  | .index shape => shape.length
  | .product left right => left.lanes policy + right.lanes policy
  | .sum left right => 1 + left.lanes policy + right.lanes policy
  | .tensor shape element => RePPL.Choir.entries shape * element.lanes policy
  | .list element => policy.elim 0 fun declared => 1 + declared.capacity * element.lanes none
  | _ => 0

/-- Whether the runtime carries this type. A list's elements use the existing
list-free carrier even when capacity is zero. -/
def carried (ty : Ty) (policy : Option RePPL.Choir.ListPolicy := none) : Bool :=
  match ty with
  | .unit | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval | .index _ =>
      true
  | .product left right | .sum left right => left.carried policy && right.carried policy
  | .tensor _ element => element.carried policy
  | .list element => policy.isSome && element.carried none
  | _ => false

/-- Refuse a type that holds a list the policy does not cover: no policy, a
capacity or input bound out of range, or an element with no layout. A type
with no list passes under any policy. -/
def checkLists (policy : Option RePPL.Choir.ListPolicy) :
    Ty → Except RePPL.Choir.ListRefusal Unit
  | .list element => do
      let some declared := policy | throw .missing
      declared.check
      unless element.carried do throw (.element element)
  | .product left right | .sum left right => do
      checkLists policy left
      checkLists policy right
  | .tensor _ element => checkLists policy element
  | _ => pure ()

/-- Derive a carried value's bytes before allocation. Arbitrary-precision
counts are compared before conversion to native offsets or buffer lengths. -/
def bufferBytes (ty : Ty) (policy : Option RePPL.Choir.ListPolicy) (budget : Nat) :
    Except String Nat := do
  if let some declared := policy then
    if let .error refusal := declared.check then throw refusal.describe
  unless ty.carried policy do throw "type has no carried layout under the list policy"
  let bytes := 8 * ty.lanes policy
  unless bytes < 2 ^ 63 do throw "value exceeds signed native addressing"
  unless bytes ≤ budget do throw "value exceeds the caller's byte budget"
  return bytes

/-- Whether a value of this type holds a tensor or list, so that conversion keeps it in
the caller's workspace rather than as scalars. -/
def bearing : Ty → Bool
  | .tensor _ _ | .list _ => true
  | .product left right | .sum left right => left.bearing || right.bearing
  | _ => false

/-- The nodes the runtime lays a type out as: one per scalar, product, sum,
and tensor, and an index as a right-nested product of one coordinate per axis,
or a unit at no axes. -/
def nodes : Ty → Nat
  | .index [] => 1
  | .index shape => 2 * shape.length - 1
  | .product left right | .sum left right => 1 + left.nodes + right.nodes
  | .tensor _ element | .list element => 1 + element.nodes
  | _ => 1

/-- The most axes of any shape in a type. -/
def rank : Ty → Nat
  | .index shape => shape.length
  | .tensor shape element => max shape.length element.rank
  | .list element => element.rank
  | .product left right | .sum left right => max left.rank right.rank
  | _ => 0

end RePPL.Ch.Ty

namespace RePPL.Choir

open RePPL.Ch

/-- The bounds of the church runtime's `Limits` that a module's shape decides.
Each field is named as the runtime's capacity names it. -/
structure Limits where
  /-- Operations in one program, each region's `church.yield` included. -/
  sourceOperations : Nat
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
  /-- Capacity claim: 512 lanes bound literal buffers to 4096 bytes; count all entries recursively. -/
  literalLanes : Nat
  /-- Capacity claim: 4096 pre-rounding payload bytes bound integer magnitudes
  and attribute tags independently of buffer lanes. Real/natural/index leaves
  cost at least a native word plus tags; bool costs two payload bytes but an
  eight-byte lane. Aggregate lanes, not payload bytes, bound native tables.
  At ten bytes plus tags, 512 floats exceed this byte cap first. -/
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
def Limits.executing : Limits where
  sourceOperations := 2048
  nestingDepth := 64
  atoms := 64
  lanes := 16
  loopLanes := 14
  typeNodes := 64
  typeBytes := 1024
  rank := 8
  literalLanes := 512
  literalBytes := 4096
  literalNodes := 2048
  literalDepth := 64
  literalOperations := 4096

/-- A bound of `Limits`. -/
inductive Bound where
  | sourceOperations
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
  | .sourceOperations => "operations"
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

/-- Why a module is not admitted: a bound, an uncovered list policy, or
a tensor literal with a noncanonical attribute list. -/
inductive Admission where
  | bound (refusal : Refusal)
  | lists (refusal : ListRefusal)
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
def _root_.RePPL.Ch.Ty.literalLeaf : Ty → Ty
  | .tensor [] element => element.literalLeaf
  | ty => ty

/-- The least pre-rounding payload, with scalar word floors and tags. -/
def _root_.RePPL.Ch.Ty.literalPayloadFloor : Ty → Nat
  | .bool => 2
  | .nat => 11
  | .real | .nnreal | .positive | .unitInterval => 10
  | .index shape => 1 + literalUlebBytes shape.length + 11 * shape.length
  | .product left right => 2 + left.literalPayloadFloor + right.literalPayloadFloor
  | .tensor shape element => shape.foldr
      (fun extent rest => 1 + literalUlebBytes extent + extent * rest) element.literalPayloadFloor
  | _ => 0

/-- Array wrappers are charged even when their entries have no lanes. A zero
extent cuts off all deeper attributes. -/
def literalArrayCost (shape : Shape) (leaf : Nat × Nat) : Nat × Nat :=
  shape.foldr (fun extent rest => (1 + extent * rest.1, if extent = 0 then 1 else 1 + rest.2)) leaf

/-- The literal attribute tree's nodes and depth, decided from its type. -/
def _root_.RePPL.Ch.Ty.literalAttributes : Ty → Nat × Nat
  | .real | .nnreal | .positive | .unitInterval => (3, 2)
  | .bool | .nat => (1, 1)
  | .index shape => (1 + shape.length, if shape.isEmpty then 1 else 2)
  | .product left right =>
      let a := left.literalAttributes
      let b := right.literalAttributes
      (1 + a.1 + b.1, 1 + max a.2 b.2)
  | .tensor shape element => literalArrayCost shape element.literalAttributes
  | _ => (0, 0)

/-- A tensor's workspace words and a conservative operation bound: one view
origin for an empty literal; otherwise at least eleven table-copy operations
or four per lane plus one. Count each visited literal again when conversion inlines it. -/
def _root_.RePPL.Ch.Ty.literalCost (ty : Ty) : LiteralCost :=
  let tree := ty.literalAttributes
  ⟨ty.lanes, ty.literalPayloadFloor, tree.1, tree.2, if ty.lanes = 0 then 1 else max 11 (1 + 4 * ty.lanes)⟩

/-- The literal fits every independently named budget. -/
@[trust_claim] def LiteralCost.fits (limits : Limits) (cost : LiteralCost) : Bool :=
  decide (cost.lanes ≤ limits.literalLanes ∧ cost.bytes ≤ limits.literalBytes ∧
    cost.nodes ≤ limits.literalNodes ∧ cost.depth ≤ limits.literalDepth ∧
    cost.operations ≤ limits.literalOperations)

namespace Limits

/-- Refuse a count past its bound. -/
def check (bound : Bound) (limit count : Nat) : Except Admission Unit :=
  if count ≤ limit then pure () else throw (.bound ⟨bound, limit, count⟩)

/-- Check a type: every list in it against the policy, then, where the runtime
lays it out, its key's bytes, the axes of each shape in it, and its nodes. A
type with no layout and no list is not counted. -/
def admitType (limits : Limits) (policy : Option ListPolicy) (ty : Ty) :
    Except Admission Unit := do
  (ty.checkLists policy).mapError Admission.lists
  unless ty.carried policy do return
  check .typeBytes limits.typeBytes (typeKey ty).utf8ByteSize
  check .rank limits.rank ty.rank
  check .typeNodes limits.typeNodes ty.nodes

/-- Check the lanes of a value that holds no tensor: a loop's against the
loop's bound, and any other against the scalar bound. -/
def admitValue (limits : Limits) (policy : Option ListPolicy) (loop : Bool) (ty : Ty) :
    Except Admission Unit := do
  unless ty.carried policy && !ty.bearing do return
  if loop then check .loopLanes limits.loopLanes (ty.lanes policy)
  else check .lanes limits.lanes (ty.lanes policy)

/-- Refuse before encoding or native staging spends this literal's costs. -/
@[trust_claim] def admitLiteral (limits : Limits) (cost : LiteralCost) : Except Admission Unit := do
  check .literalLanes limits.literalLanes cost.lanes
  check .literalBytes limits.literalBytes cost.bytes
  check .literalNodes limits.literalNodes cost.nodes
  check .literalDepth limits.literalDepth cost.depth
  check .literalOperations limits.literalOperations cost.operations

end Limits

mutual

/-- How deep an operation's regions nest. -/
def Op.depth : Op → Nat
  | .mk _ _ _ _ regions => Region.depths regions

/-- How deep a region and the regions in it nest, itself counted. -/
def Region.depth : Region → Nat
  | .mk _ body _ => 1 + Op.depths body

def Op.depths : List Op → Nat
  | [] => 0
  | op :: rest => max op.depth (Op.depths rest)

def Region.depths : List Region → Nat
  | [] => 0
  | region :: rest => max region.depth (Region.depths rest)

end

/-- The complete attribute schema of a tensor literal. -/
def canonicalTensorAttributes : List (String × Attr) → Bool
  | [("entries", _)] => true
  | _ => false

mutual

/-- Check the type of an operation's value and its lanes, then its regions. -/
def Op.admit (limits : Limits) (policy : Option ListPolicy) : Op → Except Admission Unit
  | .mk mnemonic _ result attrs regions => do
      if mnemonic == .tensor && !canonicalTensorAttributes attrs then throw .tensorAttributes
      limits.admitType policy result
      limits.admitValue policy (mnemonic == .loop) result
      Region.admitAll limits policy regions

/-- Check a region's argument, as a type and as a value, then its
operations. -/
def Region.admit (limits : Limits) (policy : Option ListPolicy) : Region → Except Admission Unit
  | .mk argument body _ => do
      if let some ty := argument then
        limits.admitType policy ty
        limits.admitValue policy false ty
      Op.admitAll limits policy body

def Op.admitAll (limits : Limits) (policy : Option ListPolicy) : List Op → Except Admission Unit
  | [] => pure ()
  | op :: rest => do
      Op.admit limits policy op
      Op.admitAll limits policy rest

def Region.admitAll (limits : Limits) (policy : Option ListPolicy) :
    List Region → Except Admission Unit
  | [] => pure ()
  | region :: rest => do
      Region.admit limits policy region
      Region.admitAll limits policy rest

end

mutual

/-- Count an existing attribute without making its wire spelling. -/
def Attr.literalTree : Attr → Nat × Nat
  | .array items => let tree := Attr.literalTrees items; (1 + tree.1, 1 + tree.2)
  | _ => (1, 1)

def Attr.literalTrees : List Attr → Nat × Nat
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
def Attr.literalPayload (ty : Ty) : Attr → Nat
  | .int value => if ty.literalLeaf == .nat then 3 + max 8 (literalSlebBytes value) else 4097
  | .bool _ => if ty.literalLeaf == .bool then 2 else 4097
  | .string _ => 4097
  | .array items =>
      match ty.literalLeaf with
      | .real | .nnreal | .positive | .unitInterval =>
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

def Attr.literalPayloads (ty : Ty) : List Attr → Nat
  | [] => 0
  | item :: rest => item.literalPayload ty + Attr.literalPayloads ty rest
termination_by items => sizeOf items

end

mutual

/-- Aggregate literal expansion. Admission requires the canonical entries
attribute, so its typed tree accounts for the complete tensor payload. -/
def Op.literalCost : Op → LiteralCost
  | .mk mnemonic _ result attrs regions =>
      let child := Region.literalCosts regions
      if mnemonic == .tensor then
        let cost := result.literalCost
        let entries := attrs.lookup "entries"
        let tree := (entries.map Attr.literalTree).getD (0, 0)
        let payload := (entries.map (Attr.literalPayload result)).getD 0
        child.add { cost with
          bytes := max cost.bytes payload
          nodes := max cost.nodes tree.1
          depth := max cost.depth tree.2 }
      else child

def Region.literalCost : Region → LiteralCost
  | .mk _ body _ => Op.literalCosts body

def Op.literalCosts : List Op → LiteralCost
  | [] => {}
  | op :: rest => op.literalCost.add (Op.literalCosts rest)

def Region.literalCosts : List Region → LiteralCost
  | [] => {}
  | region :: rest => region.literalCost.add (Region.literalCosts rest)

end

/-- Check a module against `limits` in a fixed order, the order the runtime
reads its parts: the longer of its signature's keys, which the caller hands it
with the module; its operations, then its nesting, then its atoms; the key of
the program's value and the types it reads the signature from; then each
operation in turn. A module past several bounds is refused for the first in
this order. A type that holds a list is checked against `policy` where it is
read, so a module with a list and no policy is refused here and not passed on,
and a policy out of range is refused even where no list uses it, as is one with
no input bound on a module that takes an argument or answers a function, the
two modules the list checker asks a bound of. This admits a
layout. It runs no length analysis and bounds no list the program builds. -/
def Module.admit (limits : Limits) (module : Module) (policy : Option ListPolicy := none) :
    Except Admission Unit := do
  if let some declared := policy then
    declared.check.mapError Admission.lists
    let applied := match module.result with | .arrow _ _ => true | _ => false
    if declared.inputBound.isNone && (module.entry.argument.isSome || applied) then
      throw (.lists .unbounded)
  let signature := module.signature
  Limits.check .typeBytes limits.typeBytes
    (max (typeKey signature.argument).utf8ByteSize (typeKey signature.answer).utf8ByteSize)
  Limits.check .sourceOperations limits.sourceOperations module.entry.size
  Limits.check .nestingDepth limits.nestingDepth module.entry.depth
  Limits.check .atoms limits.atoms module.atoms.size
  Limits.check .typeBytes limits.typeBytes (typeKey module.result).utf8ByteSize
  let (argument, value) := module.parts
  limits.admitType policy argument
  limits.admitValue policy false argument
  limits.admitType policy value
  Region.admit limits policy module.entry
  limits.admitLiteral module.entry.literalCost

end RePPL.Choir
