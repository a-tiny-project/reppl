import RePPL.Ch.Syntax

/-! The `church` dialect, as a Lean mirror of the part of Choir's IR it uses.

Choir is MLIR-style compiler infrastructure: a context interns types and
attributes, an operation carries operands, results, attributes, successors, and
regions, and a region holds blocks of operations. A dialect names a family of
operations and types on that substrate.

This module mirrors exactly the part of that substrate the lowering writes, and
no more. Three restrictions keep the mirror small enough to reason about while
staying faithful to what Choir's reader reconstructs:

* every `church` operation has exactly one result, because every construct of
  the runnable fragment denotes one value;
* every region has one block carrying at most one argument, because every
  binder of lambda-Ch binds one variable;
* an operand is a de Bruijn level into the values already in scope, which is
  the numbering Choir's container uses on the wire.

The dialect's types are lambda-Ch's own value types. There is no second type
syntax to keep in step: Choir sees one dialect type, `church.ty`, whose
parameter key is `Ty.key`, and that key is the only encoding of a type that
exists here.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

/-- An attribute of a `church` operation. Choir's attribute table carries
integers, booleans, strings, and arrays among other kinds; the dialect uses
those four. A rational literal is a numerator and a denominator, a shape extent
is an integer, and a tensor literal's entries are arrays nested one per axis.
Nothing else in the fragment carries a payload. -/
inductive Attr where
  | int (value : Int)
  | bool (value : Bool)
  | string (value : String)
  | array (values : List Attr)
  deriving Repr, Inhabited

mutual

/-- Attribute equality, item by item through arrays. The deriving handler does
not reach an attribute nested in a list, so it is written out, and it reduces
in the kernel, where the pinned modules decide their attributes. -/
def Attr.decEq : (left right : Attr) → Decidable (left = right)
  | .int left, .int right =>
      if same : left = right then isTrue (congrArg Attr.int same)
      else isFalse fun equal => same (Attr.int.inj equal)
  | .bool left, .bool right =>
      if same : left = right then isTrue (congrArg Attr.bool same)
      else isFalse fun equal => same (Attr.bool.inj equal)
  | .string left, .string right =>
      if same : left = right then isTrue (congrArg Attr.string same)
      else isFalse fun equal => same (Attr.string.inj equal)
  | .array left, .array right =>
      match Attr.decEqItems left right with
      | isTrue same => isTrue (congrArg Attr.array same)
      | isFalse different => isFalse fun equal => different (Attr.array.inj equal)
  | .int _, .bool _ | .int _, .string _ | .int _, .array _
  | .bool _, .int _ | .bool _, .string _ | .bool _, .array _
  | .string _, .int _ | .string _, .bool _ | .string _, .array _
  | .array _, .int _ | .array _, .bool _ | .array _, .string _ =>
      isFalse fun equal => Attr.noConfusion equal

def Attr.decEqItems : (left right : List Attr) → Decidable (left = right)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (List.cons_ne_nil _ _).symm
  | _ :: _, [] => isFalse (List.cons_ne_nil _ _)
  | left :: lefts, right :: rights =>
      match Attr.decEq left right, Attr.decEqItems lefts rights with
      | isTrue head, isTrue tail => isTrue (head ▸ tail ▸ rfl)
      | isFalse head, _ => isFalse fun equal => head (List.cons.inj equal).1
      | _, isFalse tail => isFalse fun equal => tail (List.cons.inj equal).2

end

instance : DecidableEq Attr := Attr.decEq

/-- The operations of the `church` dialect.

The set is closed, which is what makes this a dialect rather than a container:
a module is an arbitrary tree of operands, types, attributes, and regions, but
its operation names come from here.

There is no `bind`. In the runnable fragment a bind is sequencing and nothing
else, and sequencing is what an SSA block already is, so `bind` lowers to no
operation at all.

Two of these come from the container rather than from lambda-Ch. `program`
wraps a whole lowered computation so that Choir's module has one operation to
hold it and one result type to name, and `yield` terminates a region with the
value that region produces. They are distinct from `ret`, which is lambda-Ch's
own `ret`, the constructor that makes a value into a probabilistic
computation; `ret` is a grade boundary, `yield` is control flow. The writer is
the only thing that emits them, because the mirror carries a region's result
as a level rather than as a terminator.

`index` builds an index from its operands, one natural per axis, as `pair`
builds a pair from two values. An index literal lowers to one `nat` per axis
and then this operation.

`tensor` builds a tensor from its `entries` attribute and has no operands. The
entries nest one array per axis, outermost first, so a `2x3` literal is an
array of two arrays of three entries. An entry is spelled as the scalar
operations spell their value: a boolean, an integer, or a numerator and a
denominator as an array of two integers. A tensor literal lowers to this one
operation, whatever its size.

The eight arithmetic operations carry no attributes. A literal spends `num`
and `den` because its value is in the operation and nowhere else; an
arithmetic operation's values are its operands, so there is nothing left to
write down and nothing that could round. -/
inductive Mnemonic where
  | unit
  | boolean
  | atom
  | natural
  | real
  | nonnegative
  | positive
  | interval
  | atomEq
  | indexEq
  | indexAdd
  | indexSub
  | index
  | tensor
  | pair
  | first
  | second
  | inl
  | inr
  | valueCase
  | lam
  | app
  | select
  | intervalLt
  | realAdd
  | realMul
  | realSub
  | realDiv
  | realExp
  | realLog
  /-- `log Γ` of a positive. Native Choir does not declare it until M1b, so
  it is `awaitingNative`. -/
  | realLgamma
  /-- `log (1 + x)` of a real, zero where `1 + x` is not positive. -/
  | realLog1p
  /-- The sine and cosine of a real. Native Choir lowers them to `arith.sin`
  and `arith.cos`, which church binds to CORE-MATH's correctly rounded
  routines, as it binds `exp` and `log`. -/
  | realSin
  | realCos
  /-- The arctangent of a real. Native Choir does not declare it until M1b pins
  it, so it is `awaitingNative`. -/
  | realAtan
  /-- Φ of a real, a probability, and `log Φ` of a real. Native Choir does not
  declare them until M1b pins them, so they are `awaitingNative`. -/
  | realNormalCdf
  | realLogNormalCdf
  | realSqrt
  | realPi
  | natToReal
  | natFloor
  | intervalToReal
  | intervalToNNReal
  | toNNReal
  | nnrealToReal
  | positiveToReal
  | positiveToNNReal
  | toPositive
  | natAdd
  | natSub
  | natLt
  | realNeg
  | realLt
  | nnrealAdd
  | nnrealMul
  | reduceSum
  | reduceMax
  | reduceMin
  | reduceProd
  | tabulate
  | tensorIndex
  | listNil
  | listCons
  | listView
  | listFold
  | listIterate
  | ret
  | uniform
  | categorical
  | codeCase
  | vmap
  | loop
  | program
  | yield
  deriving DecidableEq, Repr, Inhabited

namespace Mnemonic

/-- The dialect's namespace, as Choir interns it. -/
def dialect : String := "church"

/-- The mnemonic as Choir spells it inside the dialect. -/
def spelling : Mnemonic → String
  | .unit => "unit"
  | .boolean => "bool"
  | .atom => "atom"
  | .natural => "nat"
  | .real => "real"
  | .nonnegative => "nnreal"
  | .positive => "positive"
  | .interval => "interval"
  | .atomEq => "atom_eq"
  | .indexEq => "index_eq"
  | .indexAdd => "index_add"
  | .indexSub => "index_sub"
  | .index => "index"
  | .tensor => "tensor"
  | .pair => "pair"
  | .first => "first"
  | .second => "second"
  | .inl => "inl"
  | .inr => "inr"
  | .valueCase => "value_case"
  | .lam => "lam"
  | .app => "app"
  | .select => "select"
  | .intervalLt => "interval_lt"
  | .realAdd => "real_add"
  | .realMul => "real_mul"
  | .realSub => "real_sub"
  | .realDiv => "real_div"
  | .realExp => "real_exp"
  | .realLog => "real_log"
  | .realLgamma => "real_lgamma"
  | .realLog1p => "real_log1p"
  | .realSin => "real_sin"
  | .realCos => "real_cos"
  | .realAtan => "real_atan"
  | .realNormalCdf => "real_normal_cdf"
  | .realLogNormalCdf => "real_log_normal_cdf"
  | .realSqrt => "real_sqrt"
  | .realPi => "real_pi"
  | .natToReal => "nat_to_real"
  | .natFloor => "nat_floor"
  | .intervalToReal => "interval_to_real"
  | .intervalToNNReal => "interval_to_nnreal"
  | .toNNReal => "to_nnreal"
  | .nnrealToReal => "nnreal_to_real"
  | .positiveToReal => "positive_to_real"
  | .positiveToNNReal => "positive_to_nnreal"
  | .toPositive => "to_positive"
  | .natAdd => "nat_add"
  | .natSub => "nat_sub"
  | .natLt => "nat_lt"
  | .realNeg => "real_neg"
  | .realLt => "real_lt"
  | .nnrealAdd => "nnreal_add"
  | .nnrealMul => "nnreal_mul"
  | .reduceSum => "reduce_sum"
  | .reduceMax => "reduce_max"
  | .reduceMin => "reduce_min"
  | .reduceProd => "reduce_prod"
  | .tabulate => "tabulate"
  | .tensorIndex => "tensor_index"
  | .listNil => "list_nil"
  | .listCons => "list_cons"
  | .listView => "list_view"
  | .listFold => "list_fold"
  | .listIterate => "list_iterate"
  | .ret => "ret"
  | .uniform => "uniform"
  | .categorical => "categorical"
  | .codeCase => "case"
  | .vmap => "vmap"
  | .loop => "loop"
  | .program => "program"
  | .yield => "yield"

/-- The fully qualified operation name Choir stores in its string table. -/
def name (mnemonic : Mnemonic) : String :=
  dialect ++ "." ++ mnemonic.spelling

/-- Every operation of the dialect. -/
def all : List Mnemonic :=
  [.unit, .boolean, .atom, .natural, .real, .nonnegative, .positive, .interval, .atomEq,
    .indexEq, .indexAdd, .indexSub, .pair, .first, .second, .inl, .inr, .valueCase, .lam, .app, .select,
    .index,
    .tensor,
    .realExp, .realLog, .realLgamma, .realLog1p, .realSin, .realCos, .realAtan, .realNormalCdf, .realLogNormalCdf,
    .realSqrt, .realPi, .intervalLt, .natToReal, .natFloor, .intervalToReal, .intervalToNNReal,
    .toNNReal, .nnrealToReal, .positiveToReal, .positiveToNNReal, .toPositive, .natAdd, .natSub, .natLt, .realAdd, .realMul, .realSub,
    .realDiv, .realNeg, .realLt, .nnrealAdd, .nnrealMul, .reduceSum, .reduceMax, .reduceMin, .reduceProd,
    .tabulate, .tensorIndex, .listNil, .listCons, .listView, .listFold, .listIterate, .ret, .uniform, .categorical, .codeCase,
    .vmap, .loop, .program, .yield]

/-- The operation of checked rank-one arithmetic. -/
def indexArith : IndexArith → Mnemonic
  | .add => .indexAdd
  | .sub => .indexSub

/-- The operation a tensor reduction lowers to. There is one per reduction, as
there is one per real library function, and the carrier is the result type. -/
def reduction : Reduction → Mnemonic
  | .sum => .reduceSum
  | .max => .reduceMax
  | .min => .reduceMin
  | .prod => .reduceProd

/-- The operation a binary scalar operation lowers to. The carrier is the
operation's result type. -/
def binary {left right result : Ty} : BinaryOp left right result → Mnemonic
  | .intervalLt => .intervalLt
  | .realAdd => .realAdd
  | .realMul => .realMul
  | .realSub => .realSub
  | .realDiv => .realDiv
  | .realLt => .realLt
  | .nnrealAdd => .nnrealAdd
  | .nnrealMul => .nnrealMul
  | .positiveAdd => .realAdd
  | .positiveAddNNReal => .realAdd
  | .positiveMul => .realMul
  | .positiveDiv => .realDiv
  | .realDivPositive => .realDiv
  | .natEq => .indexEq
  | .natAdd => .natAdd
  | .natSub => .natSub
  | .natLt => .natLt

/-- The operation a unary scalar operation lowers to. The carrier is the
operation's result type. -/
def unary {operand result : Ty} : UnaryOp operand result → Mnemonic
  | .natToReal => .natToReal
  | .natFloor => .natFloor
  | .intervalToReal => .intervalToReal
  | .intervalToNNReal => .intervalToNNReal
  | .toNNReal => .toNNReal
  | .nnrealToReal => .nnrealToReal
  | .positiveToReal => .positiveToReal
  | .positiveToNNReal => .positiveToNNReal
  | .realNeg => .realNeg
  | .positiveSqrt => .realSqrt
  | .expPositive => .realExp
  | .logPositive => .realLog
  | .lgamma => .realLgamma
  | .log1p => .realLog1p
  | .sin => .realSin
  | .cos => .realCos
  | .atan => .realAtan
  | .normalCdf => .realNormalCdf
  | .logNormalCdf => .realLogNormalCdf
  | .toPositive => .toPositive

/-- Whether the mnemonic waits on a native operation. `real_lgamma` and
`real_atan` wait on M1b to declare `lgamma` and `atan`, and `real_normal_cdf`
and `real_log_normal_cdf` on its scaled `erfc`, which native Choir has no
operation for yet. A module that holds one is refused by
name before it is written. Whoever lands second of a row and its pinned
operation drops it here. -/
def awaitingNative : Mnemonic → Bool
  | .realLgamma | .realAtan | .realNormalCdf | .realLogNormalCdf => true
  | _ => false

end Mnemonic

mutual

/-- One `church` operation: a mnemonic, its operands as de Bruijn levels, the
type of its single result, its attributes, and its regions. -/
inductive Op where
  | mk (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
      (attributes : List (String × Attr)) (regions : List Region)

/-- One region: a single block carrying at most one argument, a body, and the
level of the value that block yields. -/
inductive Region where
  | mk (argument : Option Ty) (body : List Op) (result : Nat)

end

namespace Op

def mnemonic : Op → Mnemonic
  | .mk value _ _ _ _ => value

def operands : Op → List Nat
  | .mk _ value _ _ _ => value

def result : Op → Ty
  | .mk _ _ value _ _ => value

def attributes : Op → List (String × Attr)
  | .mk _ _ _ value _ => value

def regions : Op → List Region
  | .mk _ _ _ _ value => value

end Op

namespace Region

def argument : Region → Option Ty
  | .mk value _ _ => value

def body : Region → List Op
  | .mk _ value _ => value

def result : Region → Nat
  | .mk _ _ value => value

end Region

/-- A lowered program: one region taking no block argument, and the type of the
value it yields. Choir wraps it in a `builtin.module` when it is written. -/
structure Module where
  entry : Region
  result : Ty

/-! ### Size

Every recursion over the mirror is structural and ranges over operations,
regions, and their lists together, in the same way every recursion over
`Phrase` ranges over all contexts and judgments at once. `size` is the witness
that the four mutually recursive shapes line up. -/

mutual

/-- The number of operations and regions in an operation. -/
def Op.size : Op → Nat
  | .mk _ _ _ _ regions => 1 + Region.sizes regions

/-- The number of operations and regions in a region. -/
def Region.size : Region → Nat
  | .mk _ body _ => 1 + Op.sizes body

def Op.sizes : List Op → Nat
  | [] => 0
  | op :: rest => op.size + Op.sizes rest

def Region.sizes : List Region → Nat
  | [] => 0
  | region :: rest => region.size + Region.sizes rest

end

/-- The number of operations and regions in a module. -/
def Module.size (module : Module) : Nat :=
  module.entry.size

mutual

/-- The first mnemonic in an operation, its own before its regions', that waits
on a native operation. -/
def Op.awaiting? : Op → Option Mnemonic
  | .mk mnemonic _ _ _ regions =>
      if mnemonic.awaitingNative then some mnemonic else Region.awaitingAll? regions

def Region.awaiting? : Region → Option Mnemonic
  | .mk _ body _ => Op.awaitingAll? body

def Op.awaitingAll? : List Op → Option Mnemonic
  | [] => none
  | op :: rest => op.awaiting?.orElse fun _ => Op.awaitingAll? rest

def Region.awaitingAll? : List Region → Option Mnemonic
  | [] => none
  | region :: rest => region.awaiting?.orElse fun _ => Region.awaitingAll? rest

end

/-- The first mnemonic in a module that waits on a native operation. -/
def Module.awaiting? (module : Module) : Option Mnemonic :=
  module.entry.awaiting?

/-! ### Type keys

Choir stores one dialect type, `church.ty`, whose parameter is a string key.
The key is total on `Ty`, including `thunk`, so a module may mention a type the
lowering never produces and the writer still has a name for it. -/

namespace Key

/-- A tensor or index shape, as `2x3`, and the empty string at the empty
shape. -/
def shape : Shape → String
  | [] => ""
  | [extent] => toString extent
  | extent :: rest => toString extent ++ "x" ++ shape rest

/-- A computation grade. -/
def grade : Grade → String
  | .prob => "prob"
  | .sfin => "sfin"

end Key

/-- The parameter key Choir interns for a lambda-Ch value type. -/
def typeKey : Ty → String
  | .unit => "unit"
  | .bool => "bool"
  | .atom => "atom"
  | .nat => "nat"
  | .real => "real"
  | .nnreal => "nnreal"
  | .positive => "positive"
  | .unitInterval => "interval"
  | .index shape => "index(" ++ Key.shape shape ++ ")"
  | .product left right => "product(" ++ typeKey left ++ "," ++ typeKey right ++ ")"
  | .sum left right => "sum(" ++ typeKey left ++ "," ++ typeKey right ++ ")"
  | .arrow argument result => "arrow(" ++ typeKey argument ++ "," ++ typeKey result ++ ")"
  | .tensor shape element => "tensor(" ++ Key.shape shape ++ "," ++ typeKey element ++ ")"
  | .list element => "list(" ++ typeKey element ++ ")"
  | .thunk grade result => "thunk(" ++ Key.grade grade ++ "," ++ typeKey result ++ ")"

/-- The dialect type name Choir interns beside the key. -/
def typeName : String := "ty"

end RePPL.Choir
