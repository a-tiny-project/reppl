module

public import RePPL.Api
public import RePPL.Ch.Syntax
public import RePPL.Ch.Syntax.Type.Fold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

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

namespace RePPL.Choir.Dialect

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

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

/-- Iteration-bound policy for compiling probabilistic programs that contain
state loops (such as rejection samplers or iterative transitions): `within
attempts` caps each loop at a fixed maximum number of steps and reports
exhaustion if it does not finish in time, while `exact` lets the loop run until
it accepts with no fixed step cap.

Choosing `within attempts` guarantees bounded runtime per sample and makes
exhaustion explicit in the output type, whereas `exact` samples from the
uncapped loop distribution whenever termination holds almost surely.

**Obligations.** When lowering a program that contains state loops or bounded
data operations with `within attempts`, callers must pass an exhaustion-wrapped
signature (`sum unit answer`) to `compileClosed` or `compileOpen`, or set
`exhausts := true` in `compileAt`.

**Surface spelling.** A `Nat` literal coerces to `.within attempts` (for
example, `compileAt exactAt 128 (exhausts := true)`), or write `.exact`
explicitly. -/
@[api execution]
inductive Loops where
  /-- Run each state loop at most this many times. -/
  | within (attempts : Nat)
  /-- Run each state loop until it answers, without a finite bound. -/
  | exact
  deriving DecidableEq, Repr, Inhabited

instance {attempts : Nat} : OfNat Loops attempts := ⟨.within attempts⟩

instance : Coe Nat Loops := ⟨.within⟩

theorem Loops.ofNat_eq_within (attempts : Nat) :
    (no_index (OfNat.ofNat attempts) : Loops) = .within attempts :=
  rfl

/-- The attributes a state loop carries under a lowering's loops. -/
def Loops.attributes : Loops → List (String × Attr)
  | .within attempts => [("bound", .int attempts)]
  | .exact => []

/-- The loops a state loop's attributes carry: a nonnegative `bound` is that
many attempts, and no attribute is the exact loop. -/
def Loops.of : List (String × Attr) → Option Loops
  | [] => some .exact
  | [("bound", .int value)] => if 0 ≤ value then some (.within value.toNat) else none
  | _ => none

theorem Loops.of_attributes (loops : Loops) : Loops.of loops.attributes = some loops := by
  cases loops <;> simp [Loops.attributes, Loops.of]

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
  | realWiden
  | realClassify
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
  | realTanh
  | realLogistic
  | realSqrt
  | realPi
  | requirePositiveTotal
  | natToReal
  | natFloor
  | toNNReal
  | natAdd
  | natSub
  | natMul
  | natDiv
  | natMod
  | natLt
  | realNeg
  | realLt
  | reduceSum
  | reduceMax
  | reduceMin
  | reduceProd
  | tabulate
  | tensorIndex
  | dotGeneral
  | scatterAdd
  | ret
  | uniform
  | categorical
  | codeCase
  | vmap
  /-- A state loop: from its operand, the initial state, it runs its region at
  most `bound` times, each time at the state the last one left. The region
  yields `sum(state, result)`: a left state runs it again there, a right
  result ends the loop. -/
  | stateLoop
  /-- The tree of a layer, on an arena that may refuse it. -/
  | dataRoll
  /-- The layer of a tree. -/
  | dataUnroll
  /-- The catamorphism: each node's layer, with each child replaced by its fold,
  goes to its sort's arrow. -/
  | dataFold
  | dataChain
  /-- The list of a shape's indices in order, on an arena that may refuse it. The
  result type names the shape. -/
  | positions
  /-- The forward fold over a shape's indices in order: `data_chain` at the list
  `positions` gives, which no arena holds. The region's argument names the
  shape. -/
  | shapeChain
  /-- The zero law, at `sfin` only: a cast's branch off its domain. -/
  | fail
  | program
  | yield
  deriving DecidableEq, Repr, Inhabited

/-- One row of a typed scalar family's table: the mnemonic, the family's type
indices, and the operation they name. -/
syntax typedOperationRow := "| " term:max,+ " => " term:max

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
  | .realWiden => "real_widen"
  | .realClassify => "real_classify"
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
  | .realTanh => "real_tanh"
  | .realLogistic => "real_logistic"
  | .realSqrt => "real_sqrt"
  | .realPi => "real_pi"
  | .requirePositiveTotal => "require_positive_total"
  | .natToReal => "nat_to_real"
  | .natFloor => "nat_floor"
  | .toNNReal => "to_nnreal"
  | .natAdd => "nat_add"
  | .natSub => "nat_sub"
  | .natMul => "nat_mul"
  | .natDiv => "nat_div"
  | .natMod => "nat_mod"
  | .natLt => "nat_lt"
  | .realNeg => "real_neg"
  | .realLt => "real_lt"
  | .reduceSum => "reduce_sum"
  | .reduceMax => "reduce_max"
  | .reduceMin => "reduce_min"
  | .reduceProd => "reduce_prod"
  | .tabulate => "tabulate"
  | .tensorIndex => "tensor_index"
  | .dotGeneral => "dot_general"
  | .scatterAdd => "scatter_add"
  | .dataRoll => "data_roll"
  | .dataUnroll => "data_unroll"
  | .dataFold => "data_fold"
  | .dataChain => "data_chain"
  | .positions => "positions"
  | .shapeChain => "shape_chain"
  | .ret => "ret"
  | .uniform => "uniform"
  | .categorical => "categorical"
  | .codeCase => "case"
  | .vmap => "vmap"
  | .stateLoop => "state_loop"
  | .fail => "fail"
  | .program => "program"
  | .yield => "yield"

/-- The fully qualified operation name Choir stores in its string table. -/
def name (mnemonic : Mnemonic) : String := dialect ++ "." ++ mnemonic.spelling

/-- Every operation of the dialect. -/
def all : List Mnemonic :=
  [.unit, .boolean, .atom, .natural, .real, .nonnegative, .positive, .interval, .atomEq, .indexEq,
    .indexAdd, .indexSub, .pair, .first, .second, .inl, .inr, .valueCase, .lam, .app, .select,
    .index, .tensor, .realWiden, .realClassify, .realExp, .realLog, .realLgamma, .realLog1p,
    .realSin, .realCos, .realAtan, .realNormalCdf, .realLogNormalCdf, .realTanh, .realLogistic,
    .realSqrt, .realPi,
    .requirePositiveTotal, .natToReal, .natFloor, .toNNReal, .natAdd, .natSub, .natMul, .natDiv, .natMod, .natLt, .realAdd,
    .realMul, .realSub, .realDiv, .realNeg, .realLt, .reduceSum, .reduceMax, .reduceMin,
    .reduceProd, .tabulate, .tensorIndex, .dotGeneral, .scatterAdd, .ret, .uniform, .categorical,
    .codeCase, .vmap,
    .stateLoop, .dataRoll, .dataUnroll, .dataFold, .dataChain, .positions, .shapeChain, .fail, .program,
    .yield]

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

/-- How native Choir holds an operation. A carried operation has a native
declaration and conversion. An awaiting one waits on a pinned native operation:
`real_atan` on M1b's `atan`. The module
operation is the program itself. Every mnemonic is listed, so a new one must be
placed. -/
inductive Native where
  | carried
  | awaiting
  | module
  deriving DecidableEq, Repr

def native : Mnemonic → Native
  | .realAtan => .awaiting
  | .program => .module
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .atomEq
    | .indexEq | .indexAdd | .indexSub | .index | .tensor | .pair | .first | .second | .inl
    | .inr | .valueCase | .lam | .app | .select | .realWiden | .realClassify | .realAdd
    | .realMul | .realSub | .realDiv | .realExp | .realLog | .realLgamma | .realLog1p | .realSin | .realCos
    | .realNormalCdf | .realLogNormalCdf | .realTanh | .realLogistic
    | .realSqrt | .realPi | .requirePositiveTotal | .natToReal | .natFloor | .toNNReal | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt
    | .realNeg | .realLt | .reduceSum | .reduceMax | .reduceMin | .reduceProd | .tabulate
    | .tensorIndex | .dotGeneral | .scatterAdd | .ret | .uniform | .categorical | .codeCase | .vmap | .stateLoop | .dataRoll
    | .dataUnroll | .dataFold | .dataChain | .positions | .shapeChain | .fail | .yield => .carried

/-- Whether the mnemonic waits on a native operation. A module that holds one is
refused by name before it is written. Whoever lands second of a row and its
pinned operation moves it to `carried` in `native`. -/
def awaitingNative (mnemonic : Mnemonic) : Bool := mnemonic.native == .awaiting

/-- How the semantics runs an operation. A value is read from its operands and
attributes, and a region value from its regions as well. A draw samples, a
control operation runs its regions as measures, and `fail` is the zero law. The
frame operations, `program` and `yield`, belong to the container, so no lowered
list holds one. Every mnemonic is listed, so a new one must be placed. -/
inductive Effect where
  | value
  | region
  | draw
  | control
  | fail
  | frame
  deriving DecidableEq, Repr

@[simp] def effect : Mnemonic → Effect
  | .lam | .tabulate | .valueCase => .region
  | .uniform | .categorical => .draw
  | .codeCase | .vmap | .stateLoop | .dataChain | .shapeChain => .control
  | .fail => .fail
  | .program | .yield => .frame
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .atomEq
    | .indexEq | .indexAdd | .indexSub | .index | .tensor | .pair | .first | .second | .inl
    | .inr | .app | .select | .realWiden | .realClassify | .realAdd | .realMul | .realSub
    | .realDiv | .realExp | .realLog | .realLgamma | .realLog1p | .realSin | .realCos | .realAtan
    | .realNormalCdf | .realLogNormalCdf | .realTanh | .realLogistic | .realSqrt | .realPi | .requirePositiveTotal | .natToReal | .natFloor
    | .toNNReal | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .realNeg | .realLt | .reduceSum | .reduceMax
    | .reduceMin | .reduceProd | .tensorIndex | .dotGeneral | .scatterAdd | .ret | .dataRoll | .dataUnroll | .dataFold
    | .positions => .value

/-- Whether the semantics evaluates an operation of this effect in place, as one
value: not a draw, not control, and not `fail`. -/
@[simp] def Effect.quiet : Effect → Bool
  | .value | .region | .frame => true
  | .draw | .control | .fail => false

/-- The real arithmetic a binary operation names. -/
inductive Binary where
  | add
  | mul
  | sub
  | div
  deriving DecidableEq, Repr

/-- The real function an analytic operation names. -/
inductive Analytic where
  | exp
  | log
  | lgamma
  | log1p
  | sin
  | cos
  | atan
  | normalCdf
  | logNormalCdf
  | tanh
  | logistic
  | sqrt
  | pi
  deriving DecidableEq, Repr

/-- The arithmetic native Choir computes in binary64 and then checks, since its
result may round to a non-finite value or lose a nonzero one: the four real
binary operations, the analytic functions, and the reductions. Every mnemonic is
listed, so a new one must be placed. -/
inductive Numeric where
  | binary (op : Binary)
  | analytic (op : Analytic)
  | reduction (op : Reduction)
  deriving DecidableEq, Repr

def numeric : Mnemonic → Option Numeric
  | .realAdd => some (.binary .add)
  | .realMul => some (.binary .mul)
  | .realSub => some (.binary .sub)
  | .realDiv => some (.binary .div)
  | .realExp => some (.analytic .exp)
  | .realLog => some (.analytic .log)
  | .realLgamma => some (.analytic .lgamma)
  | .realLog1p => some (.analytic .log1p)
  | .realSin => some (.analytic .sin)
  | .realCos => some (.analytic .cos)
  | .realAtan => some (.analytic .atan)
  | .realNormalCdf => some (.analytic .normalCdf)
  | .realLogNormalCdf => some (.analytic .logNormalCdf)
  | .realTanh => some (.analytic .tanh)
  | .realLogistic => some (.analytic .logistic)
  | .realSqrt => some (.analytic .sqrt)
  | .realPi => some (.analytic .pi)
  | .reduceSum => some (.reduction .sum)
  | .reduceMax => some (.reduction .max)
  | .reduceMin => some (.reduction .min)
  | .reduceProd => some (.reduction .prod)
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .atomEq
    | .indexEq | .indexAdd | .indexSub | .index | .tensor | .pair | .first | .second | .inl
    | .inr | .valueCase | .lam | .app | .select | .realWiden | .realClassify | .natToReal
    | .natFloor | .toNNReal | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .realNeg | .realLt | .tabulate
    | .tensorIndex | .dotGeneral | .scatterAdd | .ret | .requirePositiveTotal | .uniform | .categorical | .codeCase | .vmap | .stateLoop | .dataRoll
    | .dataUnroll | .dataFold | .dataChain | .positions | .shapeChain | .fail | .program | .yield => none

/-- How many operands or regions an operation takes: exactly `count`, or any
number from `count` on. -/
inductive Count where
  | exactly (count : Nat)
  | atLeast (count : Nat)
  deriving DecidableEq, Repr

/-- An operation's operand and region counts, as native Choir declares them.
Every operation has one result, apart from `yield`, which ends its region and
has none. -/
structure Shape where
  operands : Count
  regions : Count
  deriving DecidableEq, Repr

def shape : Mnemonic → Shape
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .tensor
    | .uniform | .positions | .fail => ⟨.exactly 0, .exactly 0⟩
  | .first | .second | .inl | .inr | .realWiden | .realClassify | .realExp | .realLog
    | .realLgamma | .realLog1p | .realSin | .realCos | .realAtan | .realNormalCdf
    | .realLogNormalCdf | .realTanh | .realLogistic | .realSqrt | .realPi | .requirePositiveTotal | .natToReal | .natFloor | .toNNReal | .realNeg
    | .reduceSum | .reduceMax | .reduceMin | .reduceProd | .ret | .categorical | .dataRoll
    | .dataUnroll | .yield => ⟨.exactly 1, .exactly 0⟩
  | .atomEq | .indexEq | .indexAdd | .indexSub | .pair | .app | .realAdd | .realMul | .realSub
    | .realDiv | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .realLt | .tensorIndex | .dotGeneral | .dataFold =>
      ⟨.exactly 2, .exactly 0⟩
  | .select | .scatterAdd => ⟨.exactly 3, .exactly 0⟩
  | .index => ⟨.atLeast 0, .exactly 0⟩
  | .lam | .tabulate | .program => ⟨.exactly 0, .exactly 1⟩
  | .vmap | .stateLoop => ⟨.exactly 1, .exactly 1⟩
  | .valueCase | .codeCase => ⟨.exactly 1, .exactly 2⟩
  | .dataChain => ⟨.exactly 3, .atLeast 0⟩
  | .shapeChain => ⟨.exactly 2, .exactly 1⟩

/-- How native Choir stores an attribute's value: as any kind the container
carries, or as exactly one. A real literal's double and a tensor literal's
nested arrays have no fixed storage there, so both are `any`. -/
inductive Storage where
  | any
  | int
  | bool
  | string
  deriving DecidableEq, Repr

/-- An attribute an operation carries in the container: its name, how native
Choir stores it, and whether every operation of the mnemonic carries it. -/
structure Attribute where
  name : String
  storage : Storage
  required : Bool
  deriving DecidableEq, Repr

/-- The attributes each operation carries in the container. A categorical draw
carries `positive` only when it is marked. Every mnemonic is listed, so a new
one must be placed. -/
def attributes : Mnemonic → List Attribute
  | .boolean => [⟨"value", .bool, true⟩]
  | .atom => [⟨"value", .string, true⟩]
  | .natural => [⟨"value", .int, true⟩]
  | .real | .nonnegative | .positive | .interval => [⟨"value", .any, true⟩]
  | .tensor => [⟨"entries", .any, true⟩]
  | .stateLoop => [⟨"bound", .int, false⟩]
  | .categorical => [⟨"positive", .bool, false⟩]
  | .dotGeneral =>
      [⟨"lhs_batch", .any, true⟩, ⟨"rhs_batch", .any, true⟩,
        ⟨"lhs_contract", .any, true⟩, ⟨"rhs_contract", .any, true⟩]
  | .unit | .atomEq | .indexEq | .indexAdd | .indexSub | .index | .pair | .first | .second
    | .inl | .inr | .valueCase | .lam | .app | .select | .realWiden | .realClassify | .realAdd
    | .realMul | .realSub | .realDiv | .realExp | .realLog | .realLgamma | .realLog1p | .realSin
    | .realCos | .realAtan | .realNormalCdf | .realLogNormalCdf | .realTanh | .realLogistic | .realSqrt | .realPi
    | .natToReal | .natFloor | .toNNReal | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .realNeg | .realLt
    | .reduceSum | .reduceMax | .reduceMin | .reduceProd | .tabulate | .tensorIndex | .scatterAdd | .ret
    | .requirePositiveTotal | .uniform | .codeCase | .vmap | .dataRoll | .dataUnroll | .dataFold | .dataChain | .fail
    | .positions | .shapeChain | .program | .yield => []

theorem mem_all (mnemonic : Mnemonic) : mnemonic ∈ all := by
  cases mnemonic <;> decide

end Mnemonic

def realLiteralMnemonic : Domain → Mnemonic
  | .nonneg => .nonnegative
  | .positive => .positive
  | .unitInterval => .interval
  | .all | .nonzero | .aboveMinusOne => .real

def Mnemonic.binary {left right result : Ty} : BinaryOp left right result → Mnemonic
  | .add _ => .realAdd
  | .mul _ => .realMul
  | .sub => .realSub
  | .div _ => .realDiv
  | .lt _ => .realLt
  | .natEq => .indexEq
  | .natAdd => .natAdd
  | .natSub => .natSub
  | .natMul => .natMul
  | .natDiv => .natDiv
  | .natMod => .natMod
  | .natLt => .natLt

def Mnemonic.unary {operand result : Ty} : UnaryOp operand result → Mnemonic
  | .widen _ => .realWiden
  | .clamp => .toNNReal
  | .classify _ => .realClassify
  | .sqrt _ => .realSqrt
  | .exp => .realExp
  | .log => .realLog
  | .log1p => .realLog1p
  | .natToReal => .natToReal
  | .natFloor => .natFloor
  | .neg => .realNeg
  | .lgamma => .realLgamma
  | .sin => .realSin
  | .cos => .realCos
  | .atan => .realAtan
  | .normalCdf => .realNormalCdf
  | .logNormalCdf => .realLogNormalCdf
  | .tanh => .realTanh
  | .logistic => .realLogistic

def realTypeAlgebra :
    TyFold.Lazy.Algebra (fun ty => Option {domain : Domain // ty = .real domain}) (fun _ => Unit)
      (fun _ => Unit) where
  unit := none
  bool := none
  atom := none
  nat := none
  real := fun domain => some ⟨domain, rfl⟩
  index := fun _ => none
  product := fun _ _ _ _ => none
  sum := fun _ _ _ _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def realType? (ty : Ty) : Option {domain : Domain // ty = .real domain} :=
  TyFold.Lazy.walk realTypeAlgebra ty

def classifyTypeAlgebra :
    TyFold.Lazy.Algebra (fun ty => Option {domain : Domain // ty = .sum .unit (.real domain)})
      (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool := none
  atom := none
  nat := none
  real := fun _ => none
  index := fun _ => none
  product := fun _ _ _ _ => none
  sum := fun left right _ _ => do
    let ⟨domain, same⟩ ← realType? right
    if unit : left = .unit then some ⟨domain, by rw [unit, same]⟩ else none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def classifyType? (ty : Ty) : Option {domain : Domain // ty = .sum .unit (.real domain)} :=
  TyFold.Lazy.walk classifyTypeAlgebra ty

def Law.matchUnary {source target : Ty} (mnemonic : Mnemonic) (operand result : Ty)
    (op : UnaryOp source target) (named : Mnemonic.unary op = mnemonic) :
    Option {op : UnaryOp operand result // Mnemonic.unary op = mnemonic} :=
  if same : source = operand ∧ target = result then same.1 ▸ same.2 ▸ some ⟨op, named⟩ else none

def Law.matchBinary {source first target : Ty} (mnemonic : Mnemonic) (left right result : Ty)
    (op : BinaryOp source first target) (named : Mnemonic.binary op = mnemonic) :
    Option {op : BinaryOp left right result // Mnemonic.binary op = mnemonic} :=
  if same : source = left ∧ first = right ∧ target = result then
    same.1 ▸ same.2.1 ▸ same.2.2 ▸ some ⟨op, named⟩
  else none

def Law.binaryNamed (mnemonic : Mnemonic) (left right result : Ty) :
    Option {op : BinaryOp left right result // Mnemonic.binary op = mnemonic} :=
  match mnemonic with
  | .realAdd =>
      do
        let ⟨d, _⟩ ← realType? left
        let ⟨e, _⟩ ← realType? right
        match row : Domain.addRow d e with
        | some _r => matchBinary .realAdd left right result (.add row) rfl
        | none => none
  | .realMul =>
      do
        let ⟨d, _⟩ ← realType? left
        let ⟨e, _⟩ ← realType? right
        match row : Domain.mulRow d e with
        | some _r => matchBinary .realMul left right result (.mul row) rfl
        | none => none
  | .realDiv =>
      do
        let ⟨d, _⟩ ← realType? left
        let ⟨e, _⟩ ← realType? right
        match row : Domain.divRow d e with
        | some _r => matchBinary .realDiv left right result (.div row) rfl
        | none => none
  | .realSub => matchBinary .realSub left right result .sub rfl
  | .realLt =>
      do
        let ⟨d, _⟩ ← realType? left
        matchBinary .realLt left right result (.lt d) rfl
  | .indexEq => matchBinary .indexEq left right result .natEq rfl
  | .natAdd => matchBinary .natAdd left right result .natAdd rfl
  | .natSub => matchBinary .natSub left right result .natSub rfl
  | .natMul => matchBinary .natMul left right result .natMul rfl
  | .natDiv => matchBinary .natDiv left right result .natDiv rfl
  | .natMod => matchBinary .natMod left right result .natMod rfl
  | .natLt => matchBinary .natLt left right result .natLt rfl
  | _ => none

def Law.binaryOf (mnemonic : Mnemonic) (left right result : Ty) :
    Option (BinaryOp left right result) :=
  (binaryNamed mnemonic left right result).map Subtype.val

def Law.unaryNamed (mnemonic : Mnemonic) (operand result : Ty) :
    Option {op : UnaryOp operand result // Mnemonic.unary op = mnemonic} :=
  match mnemonic with
  | .realWiden =>
      do
        let ⟨d, _⟩ ← realType? operand
        let ⟨e, _⟩ ← realType? result
        if le : d ≤ e then matchUnary .realWiden operand result (.widen le) rfl else none
  | .realClassify =>
      do
        let ⟨d, _⟩ ← classifyType? result
        matchUnary .realClassify operand result (.classify d) rfl
  | .realSqrt =>
      do
        let ⟨d, _⟩ ← realType? operand
        match row : Domain.sqrtRow d with
        | some _r => matchUnary .realSqrt operand result (.sqrt row) rfl
        | none => none
  | .toNNReal => matchUnary .toNNReal operand result .clamp rfl
  | .realExp => matchUnary .realExp operand result .exp rfl
  | .realLog => matchUnary .realLog operand result .log rfl
  | .realLog1p => matchUnary .realLog1p operand result .log1p rfl
  | .natToReal => matchUnary .natToReal operand result .natToReal rfl
  | .natFloor => matchUnary .natFloor operand result .natFloor rfl
  | .realNeg => matchUnary .realNeg operand result .neg rfl
  | .realLgamma => matchUnary .realLgamma operand result .lgamma rfl
  | .realSin => matchUnary .realSin operand result .sin rfl
  | .realCos => matchUnary .realCos operand result .cos rfl
  | .realAtan => matchUnary .realAtan operand result .atan rfl
  | .realNormalCdf => matchUnary .realNormalCdf operand result .normalCdf rfl
  | .realLogNormalCdf => matchUnary .realLogNormalCdf operand result .logNormalCdf rfl
  | .realTanh => matchUnary .realTanh operand result .tanh rfl
  | .realLogistic => matchUnary .realLogistic operand result .logistic rfl
  | _ => none

def Law.unaryOf (mnemonic : Mnemonic) (operand result : Ty) : Option (UnaryOp operand result) :=
  (unaryNamed mnemonic operand result).map Subtype.val

private theorem Law.matchBinary_self {source first target : Ty} (mnemonic : Mnemonic)
    (op : BinaryOp source first target) (named : Mnemonic.binary op = mnemonic) :
    Law.matchBinary mnemonic source first target op named = some ⟨op, named⟩ := by
  unfold Law.matchBinary
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]

private theorem Law.matchUnary_self {source target : Ty} (mnemonic : Mnemonic)
    (op : UnaryOp source target) (named : Mnemonic.unary op = mnemonic) :
    Law.matchUnary mnemonic source target op named = some ⟨op, named⟩ := by
  unfold Law.matchUnary
  rw [dite_eq_left ⟨rfl, rfl⟩]

theorem Law.binaryOf_binary {left right result : Ty} (op : BinaryOp left right result) :
    binaryOf (Mnemonic.binary op) left right result = some op := by
  cases op with
  | add row =>
      change ((match h : Domain.addRow _ _ with
        | some _ => matchBinary .realAdd _ _ _ (.add h) rfl
        | none => none).map Subtype.val) = _
      split
      next r' h =>
        have hr : r' = _ := Option.some.inj (h.symm.trans row)
        subst hr
        exact congrArg (Option.map Subtype.val) (matchBinary_self .realAdd (.add h) rfl)
      next h => exact nomatch (h.symm.trans row)
  | mul row =>
      change ((match h : Domain.mulRow _ _ with
        | some _ => matchBinary .realMul _ _ _ (.mul h) rfl
        | none => none).map Subtype.val) = _
      split
      next r' h =>
        have hr : r' = _ := Option.some.inj (h.symm.trans row)
        subst hr
        exact congrArg (Option.map Subtype.val) (matchBinary_self .realMul (.mul h) rfl)
      next h => exact nomatch (h.symm.trans row)
  | div row =>
      change ((match h : Domain.divRow _ _ with
        | some _ => matchBinary .realDiv _ _ _ (.div h) rfl
        | none => none).map Subtype.val) = _
      split
      next r' h =>
        have hr : r' = _ := Option.some.inj (h.symm.trans row)
        subst hr
        exact congrArg (Option.map Subtype.val) (matchBinary_self .realDiv (.div h) rfl)
      next h => exact nomatch (h.symm.trans row)
  | lt d =>
      change (matchBinary .realLt (.real d) (.real d) .bool (.lt d) rfl).map Subtype.val = _
      exact congrArg (Option.map Subtype.val) (matchBinary_self .realLt (.lt d) rfl)
  | _ => rfl

theorem Law.unaryOf_unary {operand result : Ty} (op : UnaryOp operand result) :
    unaryOf (Mnemonic.unary op) operand result = some op := by
  cases op with
  | widen le =>
      change ((if h : _ ≤ _ then matchUnary .realWiden _ _ (.widen h) rfl else none).map
        Subtype.val) = _
      rw [dite_eq_left le]
      exact congrArg (Option.map Subtype.val) (matchUnary_self .realWiden (.widen le) rfl)
  | classify d =>
      change (matchUnary .realClassify (.real .all) (.sum .unit (.real d)) (.classify d) rfl).map
        Subtype.val = _
      exact congrArg (Option.map Subtype.val) (matchUnary_self .realClassify (.classify d) rfl)
  | sqrt row =>
      change ((match h : Domain.sqrtRow _ with
        | some _ => matchUnary .realSqrt _ _ (.sqrt h) rfl
        | none => none).map Subtype.val) = _
      split
      next r' h =>
        have hr : r' = _ := Option.some.inj (h.symm.trans row)
        subst hr
        exact congrArg (Option.map Subtype.val) (matchUnary_self .realSqrt (.sqrt h) rfl)
      next h => exact nomatch (h.symm.trans row)
  | _ => rfl

theorem Law.binaryOf_mnemonic {mnemonic : Mnemonic} {left right result : Ty}
    {op : BinaryOp left right result} (named : binaryOf mnemonic left right result = some op) :
    Mnemonic.binary op = mnemonic := by
  obtain ⟨decoded, _, same⟩ := Option.map_eq_some_iff.mp named
  exact same ▸ decoded.property

theorem Law.unaryOf_mnemonic {mnemonic : Mnemonic} {operand result : Ty}
    {op : UnaryOp operand result} (named : unaryOf mnemonic operand result = some op) :
    Mnemonic.unary op = mnemonic := by
  obtain ⟨decoded, _, same⟩ := Option.map_eq_some_iff.mp named
  exact same ▸ decoded.property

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

/-- Intermediate representation of a lowered probabilistic sampler ready to be
serialized to Choir and compiled to native or WebAssembly code, pairing its
entry control-flow region with the `λCh` result type it returns.

`entry` holds the top-level `Region` (optionally taking a single packed input
argument), and `result` records the `Ty` yielded by that entry region. Choir
wraps the module in a `builtin.module` during serialization. -/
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
def Module.size (module : Module) : Nat := module.entry.size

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
def Module.awaiting? (module : Module) : Option Mnemonic := module.entry.awaiting?

/-! ### Type keys

Choir stores one dialect type, `church.ty`, whose parameter is a string key.
The key is total on `Ty`, including `thunk`, so a module may mention a type the
lowering never produces and the writer still has a name for it. -/

namespace Key

/-- A decimal digit's character. -/
def digit (value : Nat) : Char := Char.ofNat (48 + value)

/-- The decimal digits of `value`, most significant first, within `fuel` steps. -/
def digitsWithin : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, value =>
      if value < 10 then [digit value] else digitsWithin fuel (value / 10) ++ [digit (value % 10)]

/-- A natural number in decimal, the text `toString` gives it, by a definition
the kernel can read. -/
def natural (value : Nat) : String := String.ofList (digitsWithin (value + 1) value)

theorem digit_eq_digitChar : (value : Nat) → value < 10 → digit value = value.digitChar
  | 0, _ => (Nat.digitChar_eq_zero.2 rfl).symm
  | 1, _ => (Nat.digitChar_eq_one.2 rfl).symm
  | 2, _ => (Nat.digitChar_eq_two.2 rfl).symm
  | 3, _ => (Nat.digitChar_eq_three.2 rfl).symm
  | 4, _ => (Nat.digitChar_eq_four.2 rfl).symm
  | 5, _ => (Nat.digitChar_eq_five.2 rfl).symm
  | 6, _ => (Nat.digitChar_eq_six.2 rfl).symm
  | 7, _ => (Nat.digitChar_eq_seven.2 rfl).symm
  | 8, _ => (Nat.digitChar_eq_eight.2 rfl).symm
  | 9, _ => (Nat.digitChar_eq_nine.2 rfl).symm
  | _ + 10, within => absurd within (by omega)

theorem digitsWithin_eq_toDigits :
    (fuel value : Nat) → value < fuel → digitsWithin fuel value = Nat.toDigits 10 value
  | 0, _, within => absurd within (Nat.not_lt_zero _)
  | fuel + 1, value, within => by
      rw [Nat.toDigits_eq_ite (by decide), digitsWithin]
      by_cases small : value < 10
      · simp only [small, ↓reduceIte, digit_eq_digitChar value small]
      · simp only [small, ↓reduceIte]
        rw [digitsWithin_eq_toDigits fuel (value / 10)
            (by omega), digit_eq_digitChar (value % 10) (Nat.mod_lt value (by decide))]

/-- A tensor or index shape, as `2x3`, and the empty string at the empty
shape. -/
def shape : Shape → String
  | [] => ""
  | [extent] => natural extent
  | extent :: rest => natural extent ++ "x" ++ shape rest

/-- A computation grade. -/
def grade : Grade → String
  | .prob => "prob"
  | .sfin => "sfin"

end Key

/-- One node of a type key: literal text, such as a nullary former, a shape, a
grade or a sort number, or a head with its children. -/
inductive KeyNode where
  | text (literal : String)
  | node (head : String) (children : List KeyNode)

mutual
/-- A key node's text in order, as a fold: `text` takes each run of bytes, and
`enter` and `leave` mark where each node starts and stops. A literal is itself,
and a head has its children in parentheses, separated by commas. A node keeps its
parentheses with no children, so an empty list reads `children()`. This is the
only statement of a key's layout: `render` and `KeyNode.spans` both read it. -/
def KeyNode.write {σ : Type} (text : String → σ → σ) (enter leave : σ → σ) : KeyNode → σ → σ
  | .text literal, state => leave (text literal (enter state))
  | .node head [], state => leave (text (head ++ "()") (enter state))
  | .node head (first :: rest), state =>
      leave (text ")"
        (KeyNode.writeRest text enter leave rest
          (KeyNode.write text enter leave first (text (head ++ "(") (enter state)))))
/-- The children after the first, each after a comma. -/
def KeyNode.writeRest {σ : Type} (text : String → σ → σ) (enter leave : σ → σ) :
    List KeyNode → σ → σ
  | [], state => state
  | child :: rest, state =>
      KeyNode.writeRest text enter leave rest
        (KeyNode.write text enter leave child (text "," state))
end

/-- A key node's text. -/
def KeyNode.render (node : KeyNode) : String :=
  KeyNode.write (fun bytes text => text ++ bytes) id id node ""

def typeNodeAlgebra :
    TyFold.Algebra (fun _ => KeyNode) (fun _ => List KeyNode) (fun _ => List KeyNode) where
  unit := .text "unit"
  bool := .text "bool"
  atom := .text "atom"
  nat := .text "nat"
  real := fun d =>
    .text (match d with
    | .all => "real"
    | .nonneg => "nnreal"
    | .positive => "positive"
    | .nonzero => "nonzero"
    | .aboveMinusOne => "above_minus_one"
    | .unitInterval => "interval")
  index := fun shape => .node "index" [.text (Key.shape shape)]
  product := fun _ _ left right => .node "product" [left, right]
  sum := fun _ _ left right => .node "sum" [left, right]
  arrow := fun _ _ argument result => .node "arrow" [argument, result]
  tensor := fun shape _ element => .node "tensor" [.text (Key.shape shape), element]
  thunk := fun grade _ result => .node "thunk" [.text (Key.grade grade), result]
  data := fun _ _ sort fields => .node "data" [.text (Key.natural sort), .node "sorts" fields]
  fieldsNil := []
  fieldsCons := fun _ _ head tail => .node "sort" head :: tail
  listNil := []
  listCons := fun {children} _ _ _ field tail =>
    .node "ctor" [field, .node "children" (children.map fun child => .text (Key.natural child))] ::
      tail

def typeNode (ty : Ty) : KeyNode := TyFold.walk typeNodeAlgebra ty

def fieldsNodes {children : Children} (fields : Fields children) : List KeyNode :=
  TyFold.walkFields typeNodeAlgebra fields

def fieldListNodes {ctors : List (List Nat)} (fields : FieldList ctors) : List KeyNode :=
  TyFold.walkList typeNodeAlgebra fields

run_meta FoldStep.addTyFoldUnfolding ``typeNode ``fieldsNodes ``fieldListNodes `RePPL.Ch.Syntax.Type.Fold.TyFold

/-- The parameter key Choir interns for a lambda-Ch value type: the text of its
node view. -/
def typeKey (ty : Ty) : String := (typeNode ty).render

/-- The dialect type name Choir interns beside the key. -/
def typeName : String := "ty"

/-! ### The levels an operation spends

Choir gives an operation its own value id before it enters that operation's
regions, and a region with a block argument spends one more before its body.
`levels` counts exactly that, so every clause of the evaluator knows where the
next operation starts without returning a counter. -/

mutual

/-- The levels one operation and its regions spend. -/
def Op.levels : Op → Nat
  | .mk _ _ _ _ regions => 1 + Region.levelsOf regions

/-- The levels one region spends: its block argument, if it has one, and its
body. -/
def Region.levels : Region → Nat
  | .mk argument body _ => (if argument.isSome then 1 else 0) + Op.levelsOf body

def Op.levelsOf : List Op → Nat
  | [] => 0
  | op :: rest => op.levels + Op.levelsOf rest

def Region.levelsOf : List Region → Nat
  | [] => 0
  | region :: rest => region.levels + Region.levelsOf rest

end

end RePPL.Choir.Dialect

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
