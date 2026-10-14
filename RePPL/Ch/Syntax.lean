import Problib.Probability.NNRat
import Init.Data.List.FinRange
import RePPL.Ch.ArmEquations
import RePPL.Ch.Grade
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch

open Problib.Probability

abbrev Shape := List Nat

namespace Shape

/-- The finite index set of a tensor shape. -/
@[implicit_reducible] def Index : Shape → Type
  | [] => Unit
  | extent :: rest => Fin extent × Index rest

/-- Index equality is decidable, by nested `Fin` equality. -/
def decideEq : (shape : Shape) → DecidableEq (Shape.Index shape)
  | [], _, _ => isTrue rfl
  | _ :: rest, left, right =>
      @instDecidableEqProd _ _ _ (decideEq rest) left right

/-- Whether two indices are equal: the meaning of `indexEq`. -/
def indexEqual (shape : Shape) (left right : Index shape) : Bool :=
  (decideEq shape left right).decide

@[trust_claim] theorem indexEqual_iff {shape : Shape} {left right : Index shape} :
    indexEqual shape left right = true ↔ left = right :=
  @decide_eq_true_iff _ (decideEq shape left right)

/-- Every index of a shape, in row-major order. A tensor reduction folds over
this list, so it is the one order in which every interpretation combines. -/
def enumerate : (shape : Shape) → List (Shape.Index shape)
  | [] => [()]
  | extent :: rest =>
      (List.finRange extent).flatMap fun coordinate =>
        (enumerate rest).map fun index => (coordinate, index)

/-- Combine the entries of a tensor in enumeration order, starting from a unit. -/
def fold {α : Type} {shape : Shape} (step : α → α → α) (unit : α)
    (tensor : Index shape → α) : α :=
  (enumerate shape).foldr (fun index total => step (tensor index) total) unit

/-- Combine the entries of a tensor in enumeration order, starting from the
first entry. An operation without a unit uses this form, and a tensor with no
entries gives `empty`. -/
def foldFirst {α : Type} {shape : Shape} (step : α → α → α) (empty : α)
    (tensor : Index shape → α) : α :=
  match enumerate shape with
  | [] => empty
  | first :: rest => rest.foldr (fun index total => step (tensor index) total) (tensor first)

/-- A tensor as Lean data writes it: one curried argument per extent, so a row
of four rationals is `Fin 4 → Rat` and a matrix is `Fin h → Fin w → Rat`. It is
reducible, so such a function is a literal's carrier with no conversion. -/
@[reducible] def Curried : Shape → Type → Type
  | [], entry => entry
  | extent :: rest, entry => Fin extent → Curried rest entry

/-- Read a curried tensor at an index. -/
def Curried.apply {entry : Type} : {shape : Shape} → Curried shape entry → Index shape → entry
  | [], value, _ => value
  | _ :: _, tensor, index => Curried.apply (tensor index.1) index.2

/-- Apply a function to every entry of a curried tensor. -/
def Curried.map {entry image : Type} (function : entry → image) :
    {shape : Shape} → Curried shape entry → Curried shape image
  | [], value => function value
  | _ :: _, tensor => fun coordinate => Curried.map function (tensor coordinate)

/-- A value in a box. The second field keeps the box an object in compiled
code, where a structure with one field is that field. The compiler gives an
expression of function type the function's argument as a binder and moves the
expression's work under it, so a table that compiled to a function would be
built again at every read. A box is built once, where it is bound. -/
structure Boxed (α : Type) where
  value : α
  boxed : Unit := ()

/-- A tensor's table: one lazy entry per index, computed at its first read.
Building it allocates a row per index prefix and a thunk per index. -/
def table {α : Type} : (shape : Shape) → (Index shape → α) → Boxed (Index shape → α)
  | [], tensor =>
      let entry := Thunk.mk fun _ => tensor ()
      { value := fun _ => entry.get }
  | _ :: rest, tensor =>
      let rows := Vector.ofFn fun coordinate => table rest fun index => tensor (coordinate, index)
      { value := fun index => rows[index.1].value index.2 }

/-- A table reads its tensor. -/
theorem table_value {α : Type} : (shape : Shape) → (tensor : Index shape → α) →
    (table shape tensor).value = tensor
  | [], _ => funext fun _ => rfl
  | _ :: rest, tensor => funext fun index => by
      simp only [table, Fin.getElem_fin, Vector.getElem_ofFn, table_value rest]
      rfl

/-- The most rows and thunks a table may hold. A tensor whose table would hold
more is read as it is. -/
def tableCap : Nat := 1024

/-- The rows and thunks a shape's table holds, counted no further than one past
the cap, so the count's work is bounded by the shape's rank. -/
def cells : Shape → Nat
  | [] => 1
  | extent :: rest => min (tableCap + 1) (1 + min extent (tableCap + 1) * cells rest)

/-- A list as a row of a tensor: entry `i` is the list's `i`-th element. A
reflected tensor is rebuilt from its rows this way, since a Lean function has
no syntax of its own. -/
def row {entry : Type} (entries : List entry) : Fin entries.length → entry :=
  fun coordinate => entries.get coordinate

@[trust_claim] theorem Curried.apply_map {entry image : Type} (function : entry → image) :
    {shape : Shape} → (tensor : Curried shape entry) → (index : Index shape) →
      (Curried.map function tensor).apply index = function (tensor.apply index)
  | [], _, _ => rfl
  | _ :: _, tensor, index => Curried.apply_map function (tensor index.1) index.2

end Shape

/-- Reified Church value types. Continuous base types remain syntactic here.
`thunk grade result` types a suspended computation. It has no denotation. -/
inductive Ty where
  | unit
  | bool
  | atom
  | nat
  | real
  | nnreal
  | positive
  | unitInterval
  | index (shape : Shape)
  | product (left right : Ty)
  | sum (left right : Ty)
  | arrow (argument result : Ty)
  | tensor (shape : Shape) (element : Ty)
  | list (element : Ty)
  | thunk (grade : Grade) (result : Ty)
  deriving DecidableEq, Repr

/-- Checked rank-one arithmetic carries below, above, or inside, with a
wrapped index in every arm. -/
abbrev Checked (extent : Nat) : Ty :=
  .sum (.sum (.index [extent]) (.index [extent])) (.index [extent])

inductive IndexArith where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Exact arithmetic on indices. An empty left extent has no input, so its
positivity follows from the input index rather than an external premise. -/
def IndexArith.eval {n m : Nat} (op : IndexArith)
    (left : Shape.Index [n]) (right : Shape.Index [m]) :
    (Shape.Index [n] ⊕ Shape.Index [n]) ⊕ Shape.Index [n] :=
  let positive : 0 < n := Nat.zero_lt_of_lt left.1.isLt
  match op with
  | .add =>
      if inside : left.1.val + right.1.val < n then
        .inr (⟨left.1.val + right.1.val, inside⟩, ())
      else .inl (.inr (⟨(left.1.val + right.1.val) % n, Nat.mod_lt _ positive⟩, ()))
  | .sub =>
      if _inside : right.1.val ≤ left.1.val then
        .inr (⟨left.1.val - right.1.val,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) left.1.isLt⟩, ())
      else .inl (.inl
        (⟨(left.1.val + n - right.1.val % n) % n, Nat.mod_lt _ positive⟩, ()))

/-- The total simply typed value fragment contains no suspended computation. -/
def Ty.total : Ty → Bool
  | .unit => true
  | .bool => true
  | .atom => true
  | .nat => true
  | .real => true
  | .nnreal => true
  | .positive => true
  | .unitInterval => true
  | .index _ => true
  | .product left right => left.total && right.total
  | .sum left right => left.total && right.total
  | .arrow argument result => argument.total && result.total
  | .tensor _ element => element.total
  | .list element => element.total
  | .thunk _ _ => false

abbrev Ctx := List Ty

/-- A finite rational literal known to lie in the unit interval. -/
structure IntervalLiteral where
  value : NNRat
  at_most_one : (value : Rat) ≤ 1

/-- A rational literal known to be strictly positive. -/
abbrev PosRat := { value : Rat // 0 < value }

/-- Explicit carriers and deterministic operations for Church base values.

The continuous interpretation instantiates these fields with its analytic
carriers. The exact finite interpretation may instead choose rational carriers.
-/
structure Base where
  real : Type
  nnreal : Type
  /-- The strictly positive reals, the carrier of a parameter that must exceed
  zero, such as a variance. -/
  positive : Type
  unitInterval : Type
  realLiteral : Rat → real
  nnrealLiteral : NNRat → nnreal
  positiveLiteral : PosRat → positive
  intervalLiteral : IntervalLiteral → unitInterval
  intervalLt : unitInterval → unitInterval → Bool
  realAdd : real → real → real
  realMul : real → real → real
  realSub : real → real → real
  /-- Division is total. Both carriers send a division by zero to zero: the
  exact base because `Rat.div` is multiplication by `Rat.inv`, which fixes a
  zero numerator, and the continuous base because `Problib.Real.inverse`
  is totalized at zero. A `Base` that disagreed would give one program two
  answers, so the convention belongs to the interface and not to an instance. -/
  realDiv : real → real → real
  /-- Embed a natural without changing its numeric value. -/
  natToReal : Nat → real
  /-- The floor of a real as a natural: `⌊x⌋` at `x ≥ 0`, and zero below. -/
  natFloor : real → Nat
  /-- Forget the unit-interval bound without changing the numeric value. -/
  intervalToReal : unitInterval → real
  /-- Clamp a real at zero: a negative value becomes zero and any other value
  keeps its numeric value as a nonnegative real. -/
  toNNReal : real → nnreal
  /-- Forget nonnegativity without changing the numeric value. -/
  nnrealToReal : nnreal → real
  /-- Forget strict positivity without changing the numeric value. -/
  positiveToReal : positive → real
  /-- Read a positive value as a nonnegative one without changing it. -/
  positiveToNNReal : positive → nnreal
  /-- Read a unit-interval value as a nonnegative one without changing it. -/
  intervalToNNReal : unitInterval → nnreal
  /-- Positives are closed under sum, product and quotient, so each of these
  stays on the carrier with no clamp. -/
  positiveAdd : positive → positive → positive
  /-- A positive plus a nonnegative, which is positive. -/
  positiveAddNNReal : positive → nnreal → positive
  positiveMul : positive → positive → positive
  positiveDiv : positive → positive → positive
  /-- A real divided by a positive. The denominator is never zero, so the
  quotient needs no convention at zero. -/
  realDivPositive : real → positive → real
  /-- The square root of a positive, which is positive. -/
  positiveSqrt : positive → positive
  /-- The exponential of a real, which is positive. -/
  expPositive : real → positive
  /-- The logarithm of a positive, which is a real. Its argument is positive,
  so it needs no convention at zero. -/
  logPositive : positive → real
  /-- The logarithm of Euler's Gamma at a positive, which is a real. -/
  lgamma : positive → real
  /-- `log (1 + x)` of a real, zero where `1 + x` is not positive, as the
  logarithm is. -/
  log1p : real → real
  /-- The sine of a real. -/
  sin : real → real
  /-- The cosine of a real. -/
  cos : real → real
  /-- The arctangent of a real, which lies strictly between `-π/2` and `π/2`. -/
  atan : real → real
  /-- The standard Gaussian distribution function Φ at a real, which is a
  probability. -/
  normalCdf : real → unitInterval
  /-- `log Φ(x)` at a real, which is nonpositive. -/
  logNormalCdf : real → real
  /-- The constant π, which is positive. -/
  positivePi : positive
  /-- A real read as a positive where it is one: the positive on the right
  where the real exceeds zero, and the unit on the left everywhere else. -/
  toPositive : real → Unit ⊕ positive
  realNeg : real → real
  realLt : real → real → Bool
  nnrealAdd : nnreal → nnreal → nnreal
  nnrealMul : nnreal → nnreal → nnreal
  /-- Strict comparison of nonnegative values. A reduction takes the maximum or
  minimum of nonnegative entries with it, as it does real entries with `realLt`. -/
  nnrealLt : nnreal → nnreal → Bool

/-- The operations a tensor reduction combines entries with. Each is
commutative and associative, so no interpretation depends on the order of
combination, and a compiled reduction may run sequentially, as a tree, or in
lanes. New operations are cases here, not new syntax. -/
inductive Reduction where
  | sum
  | max
  | min
  | prod
  deriving DecidableEq, Repr

/-- The numeric carriers a reduction ranges over. Every operation is admitted
at each of them, and matching on the witness fixes the carrier. -/
inductive Numeric : Ty → Type where
  | real : Numeric .real
  | nnreal : Numeric .nnreal
  deriving DecidableEq, Repr

/-- Reduce a tensor over one carrier, given that carrier's arithmetic and
comparison. A sum or product starts from its unit. A maximum or minimum starts
from the first entry, because no real is a unit for it, and a tensor with no
entries reduces to zero, as division by zero does. On the nonnegative carrier
zero is the unit of the maximum, so only the minimum uses that convention there.
Every carrier's reduction is this one definition, so they cannot disagree. -/
def Reduction.apply {α : Type} {shape : Shape} (add mul : α → α → α)
    (lt : α → α → Bool) (zero one : α) : Reduction → (Shape.Index shape → α) → α
  | .sum => Shape.fold add zero
  | .prod => Shape.fold mul one
  | .max => Shape.foldFirst (fun left right => bif lt left right then right else left) zero
  | .min => Shape.foldFirst (fun left right => bif lt left right then left else right) zero

/-- Reduce a real tensor with the base's real arithmetic. -/
def Base.realReduce (base : Base) {shape : Shape} (op : Reduction) :
    (Shape.Index shape → base.real) → base.real :=
  op.apply base.realAdd base.realMul base.realLt (base.realLiteral 0) (base.realLiteral 1)

/-- Reduce a nonnegative tensor with the base's nonnegative arithmetic. -/
def Base.nnrealReduce (base : Base) {shape : Shape} (op : Reduction) :
    (Shape.Index shape → base.nnreal) → base.nnreal :=
  op.apply base.nnrealAdd base.nnrealMul base.nnrealLt (base.nnrealLiteral 0)
    (base.nnrealLiteral 1)

/-- Decode a reified value type relative to explicit base carriers. A thunk has
the empty carrier, so any environment binding one is uninhabited. -/
@[implicit_reducible] def Ty.denote (ty : Ty) (base : Base) : Type :=
  match ty with
  | .unit => Unit
  | .bool => Bool
  | .atom => String
  | .nat => Nat
  | .real => base.real
  | .nnreal => base.nnreal
  | .positive => base.positive
  | .unitInterval => base.unitInterval
  | .index shape => Shape.Index shape
  | .product left right => left.denote base × right.denote base
  | .sum left right => Sum (left.denote base) (right.denote base)
  | .arrow argument result => argument.denote base → result.denote base
  | .tensor shape element => Shape.Index shape → element.denote base
  | .list element => List (element.denote base)
  | .thunk _ _ => Empty

/-- A function's argument as it enters the body's environment. In proofs and
in the kernel it is the value. Compiled code reads it through `Ty.shareTable`
(`share_eq_shareTable`), so a tensor argument within the table cap computes
each entry at most once in a call, however often the body reads it. -/
abbrev Ty.share (base : Base) (ty : Ty) (value : ty.denote base) : ty.denote base := value

/-- A value with each tensor in it, at any depth of products and tensors, read
through a table that the function binding it builds at the tensor's first read:
a function it is passed to builds another. The cap is on each table: a tensor
over it is left as it is, with the tensors inside it. An element's own tables
are built when that entry is read. The value is returned in a box, and read out
where it is bound, at a type the compiler cannot see is a function. -/
def Ty.shared (base : Base) : (ty : Ty) → ty.denote base → Shape.Boxed (ty.denote base)
  | .tensor shape element, value =>
      if Shape.cells shape ≤ Shape.tableCap then
        let table := Thunk.mk fun _ =>
          Shape.table shape fun index => (Ty.shared base element (value index)).value
        { value := fun index => table.get.value index }
      else { value := value }
  | .product left right, value =>
      { value := ((Ty.shared base left value.1).value, (Ty.shared base right value.2).value) }
  | _, value => { value := value }

/-- Sharing keeps the value. -/
theorem Ty.shared_value (base : Base) : (ty : Ty) → (value : ty.denote base) →
    (Ty.shared base ty value).value = value
  | .tensor shape element, value => by
      simp only [Ty.shared]
      split
      · exact (Shape.table_value shape _).trans
          (funext fun index => Ty.shared_value base element (value index))
      · rfl
  | .product left right, value => by
      simp only [Ty.shared, Ty.shared_value base left, Ty.shared_value base right]
      rfl
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real, _ | .nnreal, _ | .positive, _
  | .unitInterval, _ | .index _, _ | .sum _ _, _ | .arrow _ _, _ | .list _, _
  | .thunk _ _, _ => rfl

/-- A value read out of its shared box. -/
def Ty.shareTable (base : Base) (ty : Ty) (value : ty.denote base) : ty.denote base :=
  (Ty.shared base ty value).value

@[csimp] theorem Ty.share_eq_shareTable : @Ty.share = @Ty.shareTable := by
  funext base ty value
  exact (Ty.shared_value base ty value).symm

/-- Reduce a tensor over a numeric carrier. -/
def Base.reduce (base : Base) {shape : Shape} (op : Reduction) :
    {element : Ty} → Numeric element →
      (Shape.Index shape → element.denote base) → element.denote base
  | _, .real => base.realReduce op
  | _, .nnreal => base.nnrealReduce op

/-- The types whose values Lean data can supply as a tensor's entries. Each has
a Lean carrier that no interpretation chooses: a real is a `Rat`, and every
interpretation reads it through its own `realLiteral`. -/
inductive LiteralType : Ty → Type where
  | bool : LiteralType .bool
  | nat : LiteralType .nat
  | real : LiteralType .real
  | nnreal : LiteralType .nnreal
  | positive : LiteralType .positive
  | unitInterval : LiteralType .unitInterval
  | index (shape : Shape) : LiteralType (.index shape)
  | product {left right : Ty} :
      LiteralType left → LiteralType right → LiteralType (.product left right)
  | tensor (shape : Shape) {element : Ty} :
      LiteralType element → LiteralType (.tensor shape element)
  deriving DecidableEq, Repr

/-- The Lean carrier of a literal type. -/
@[reducible] def LiteralType.Carrier : {ty : Ty} → LiteralType ty → Type
  | _, .bool => Bool
  | _, .nat => Nat
  | _, .real => Rat
  | _, .nnreal => NNRat
  | _, .positive => PosRat
  | _, .unitInterval => IntervalLiteral
  | _, .index shape => Shape.Index shape
  | _, .product left right => left.Carrier × right.Carrier
  | _, .tensor shape element => Shape.Curried shape element.Carrier

/-- A literal's meaning over a base: each scalar through the base's literal
field, and indices, pairs and tensors unchanged in structure. -/
def LiteralType.denote (base : Base) :
    {ty : Ty} → (kind : LiteralType ty) → kind.Carrier → ty.denote base
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .real, value => base.realLiteral value
  | _, .nnreal, value => base.nnrealLiteral value
  | _, .positive, value => base.positiveLiteral value
  | _, .unitInterval, value => base.intervalLiteral value
  | _, .index _, value => value
  | _, .product left right, value => (left.denote base value.1, right.denote base value.2)
  | _, .tensor _ element, value => fun index => element.denote base (value.apply index)

/-- The outer form of a literal: an index, or a tensor of literal entries. A
scalar keeps its own constructor (`real`, `nat`, …) and a pair its `pair`, so
every value has one spelling. -/
inductive LiteralForm : Ty → Type where
  | index (shape : Shape) : LiteralForm (.index shape)
  | tensor (shape : Shape) {element : Ty} :
      LiteralType element → LiteralForm (.tensor shape element)
  deriving DecidableEq, Repr

/-- The literal type a form admits. Its carrier and meaning are the form's. -/
@[reducible] def LiteralForm.kind : {ty : Ty} → LiteralForm ty → LiteralType ty
  | _, .index shape => .index shape
  | _, .tensor shape element => .tensor shape element

/-- Environments follow context extension at the head of a de Bruijn context. -/
@[implicit_reducible] def Env (base : Base) : Ctx → Type
  | [] => Unit
  | ty :: context => ty.denote base × Env base context

/-- Intrinsically typed de Bruijn variables. -/
inductive Var : Ctx → Ty → Type where
  | head {context : Ctx} {ty : Ty} : Var (ty :: context) ty
  | tail {context : Ctx} {ty other : Ty} :
      Var context ty → Var (other :: context) ty
  deriving DecidableEq

def Var.get (base : Base) :
    {context : Ctx} → {ty : Ty} →
    Var context ty → Env base context → ty.denote base
  | _, _, .head, environment => environment.1
  | _, _, .tail boundVar, environment => boundVar.get base environment.2

namespace Args

/-- Semantic aligned tuples for a reified parameter telescope. -/
@[implicit_reducible] def Denote (base : Base) : List Ty → Type
  | [] => Unit
  | ty :: types => ty.denote base × Denote base types

end Args

/-- Deterministic real library calls. Their exact meaning belongs to the
continuous interpretation; rational table evaluation may refuse a call. -/
inductive RealFunction where
  | exp
  | log
  | sqrt
  /-- The constant function π. It ignores its operand, which the surface
  writes as `.real 0`. -/
  | pi
  deriving DecidableEq, Repr

/-- The paper's minimal semantic primitive signature. -/
inductive Prim where
  | uniform
  /-- A lane drawn from nonnegative weights over `[count]` lanes: the
  categorical law of the weights, and uniform when every weight is zero. The
  lanes must exist, since an empty index carries no probability law.

  `positive` is a contract with the backend, and no meaning reads it: a draw
  marked `true` has the same law as an unmarked one. A marked draw requires
  every floating weight to be finite and nonnegative and their serial floating
  sum to be finite and strictly positive, and a live marked draw that fails
  this refuses the call rather than answering otherwise. The mark is meant for
  the region sampler's generated choices. -/
  | categorical (count : Nat) (nonzero : NeZero count) (positive : Bool)
  deriving DecidableEq, Repr

namespace Prim

/-! The signature of a primitive is reducible. `Phrase.prim` is indexed by all
three projections, so a term mentioning a primitive is well typed only once
they unfold. A tactic that works below default transparency, `simp` and `rw`
among them, otherwise reads such a term as ill typed and declines to touch it.
Reducibility rather than `abbrev` keeps the names and the pattern match. -/

@[reducible] def parameters : Prim → List Ty
  | .uniform => []
  | .categorical count _ _ => [.tensor [count] .nnreal]

@[reducible] def result : Prim → Ty
  | .uniform => .unitInterval
  | .categorical count _ _ => .index [count]

@[reducible] def grade : Prim → Grade
  | .uniform => .prob
  | .categorical _ _ _ => .prob

end Prim

/-- Syntactic evidence that a reified type is countable. -/
inductive Countable : Ty → Type where
  | unit : Countable .unit
  | bool : Countable .bool
  | nat : Countable .nat
  | index (shape : Shape) : Countable (.index shape)
  | product {left right : Ty} :
      Countable left → Countable right → Countable (.product left right)
  | sum {left right : Ty} :
      Countable left → Countable right → Countable (.sum left right)
  | tensor (shape : Shape) {element : Ty} :
      Countable element → Countable (.tensor shape element)

/-- Syntactic evidence for the countable discrete key types accepted by `mem`. -/
inductive Key : Ty → Type where
  | unit : Key .unit
  | bool : Key .bool
  | nat : Key .nat
  | index (shape : Shape) : Key (.index shape)
  | product {left right : Ty} :
      Key left → Key right → Key (.product left right)
  | sum {left right : Ty} :
      Key left → Key right → Key (.sum left right)
  | tensor (shape : Shape) {element : Ty} :
      Key element → Key (.tensor shape element)

def Key.countable {ty : Ty} : Key ty → Countable ty
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .index shape => .index shape
  | .product left right => .product left.countable right.countable
  | .sum left right => .sum left.countable right.countable
  | .tensor shape element => .tensor shape element.countable

/-- The unary scalar operations. The indices are the operand and result types,
so matching on an operation fixes both and no signature needs unfolding. Each
operation's meaning is a field of `Base`, read by `UnaryOp.eval`. -/
inductive UnaryOp : Ty → Ty → Type where
  | natToReal : UnaryOp .nat .real
  /-- The floor of a real as a natural, zero below zero. -/
  | natFloor : UnaryOp .real .nat
  | intervalToReal : UnaryOp .unitInterval .real
  | toNNReal : UnaryOp .real .nnreal
  | nnrealToReal : UnaryOp .nnreal .real
  | positiveToReal : UnaryOp .positive .real
  | positiveToNNReal : UnaryOp .positive .nnreal
  | intervalToNNReal : UnaryOp .unitInterval .nnreal
  | realNeg : UnaryOp .real .real
  | positiveSqrt : UnaryOp .positive .positive
  | expPositive : UnaryOp .real .positive
  | logPositive : UnaryOp .positive .real
  /-- `log Γ(x)` at a positive `x`. Its exact-base value is a symbolic term,
  so the row is not exact. -/
  | lgamma : UnaryOp .positive .real
  /-- `log (1 + x)` of a real `x`, exact on `x > -1` and zero at and below
  `-1`. -/
  | log1p : UnaryOp .real .real
  /-- The sine of a real. -/
  | sin : UnaryOp .real .real
  /-- The cosine of a real. -/
  | cos : UnaryOp .real .real
  /-- The arctangent of a real. -/
  | atan : UnaryOp .real .real
  /-- The standard Gaussian distribution function Φ, the law of `(-∞, x]`. -/
  | normalCdf : UnaryOp .real .unitInterval
  /-- `log Φ(x)`, which stays accurate where Φ underflows. -/
  | logNormalCdf : UnaryOp .real .real
  /-- A real read as a positive where it exceeds zero, and the unit elsewhere.
  It is the guard a program cases on before using a value as a positive. -/
  | toPositive : UnaryOp .real (.sum .unit .positive)

/-- The scalar constants that are not literals, indexed by their type. Each
constant's meaning is a field of `Base`, read by `NullaryOp.eval`. -/
inductive NullaryOp : Ty → Type where
  | positivePi : NullaryOp .positive

/-- The binary scalar operations, indexed by both operand types and the result
type. -/
inductive BinaryOp : Ty → Ty → Ty → Type where
  | intervalLt : BinaryOp .unitInterval .unitInterval .bool
  | realAdd : BinaryOp .real .real .real
  | realMul : BinaryOp .real .real .real
  | realSub : BinaryOp .real .real .real
  | realDiv : BinaryOp .real .real .real
  | realLt : BinaryOp .real .real .bool
  | nnrealAdd : BinaryOp .nnreal .nnreal .nnreal
  | nnrealMul : BinaryOp .nnreal .nnreal .nnreal
  | positiveAdd : BinaryOp .positive .positive .positive
  /-- A positive plus a nonnegative, `x + y`, which stays positive. -/
  | positiveAddNNReal : BinaryOp .positive .nnreal .positive
  | positiveMul : BinaryOp .positive .positive .positive
  | positiveDiv : BinaryOp .positive .positive .positive
  | realDivPositive : BinaryOp .real .positive .real
  /-- Equality of naturals. Its meaning is `Nat.beq` at every base, since a
  natural denotes a `Nat` everywhere. -/
  | natEq : BinaryOp .nat .nat .bool
  /-- Addition of naturals, `Nat.add` at every base. -/
  | natAdd : BinaryOp .nat .nat .nat
  /-- Truncated subtraction of naturals, `Nat.sub` at every base: a difference
  below zero is zero. -/
  | natSub : BinaryOp .nat .nat .nat
  /-- The strict order of naturals, `Nat.blt` at every base. -/
  | natLt : BinaryOp .nat .nat .bool

/-- A unary operation's meaning over a base: the `Base` field it names. It is
an abbreviation, so unification unfolds it to that field before anything else. -/
abbrev UnaryOp.eval (base : Base) :
    {operand result : Ty} → UnaryOp operand result → operand.denote base → result.denote base
  | _, _, .natToReal => base.natToReal
  | _, _, .natFloor => base.natFloor
  | _, _, .intervalToReal => base.intervalToReal
  | _, _, .toNNReal => base.toNNReal
  | _, _, .nnrealToReal => base.nnrealToReal
  | _, _, .positiveToReal => base.positiveToReal
  | _, _, .positiveToNNReal => base.positiveToNNReal
  | _, _, .intervalToNNReal => base.intervalToNNReal
  | _, _, .realNeg => base.realNeg
  | _, _, .positiveSqrt => base.positiveSqrt
  | _, _, .expPositive => base.expPositive
  | _, _, .logPositive => base.logPositive
  | _, _, .lgamma => base.lgamma
  | _, _, .log1p => base.log1p
  | _, _, .sin => base.sin
  | _, _, .cos => base.cos
  | _, _, .atan => base.atan
  | _, _, .normalCdf => base.normalCdf
  | _, _, .logNormalCdf => base.logNormalCdf
  | _, _, .toPositive => base.toPositive

/-- A constant's meaning over a base: the `Base` field it names. It is an
abbreviation, so unification unfolds it to that field before anything else. -/
abbrev NullaryOp.eval (base : Base) : {result : Ty} → NullaryOp result → result.denote base
  | _, .positivePi => base.positivePi

/-- A binary operation's meaning over a base: the `Base` field it names. It is
an abbreviation, so unification unfolds it to that field before anything else. -/
abbrev BinaryOp.eval (base : Base) :
    {left right result : Ty} → BinaryOp left right result →
      left.denote base → right.denote base → result.denote base
  | _, _, _, .intervalLt => base.intervalLt
  | _, _, _, .realAdd => base.realAdd
  | _, _, _, .realMul => base.realMul
  | _, _, _, .realSub => base.realSub
  | _, _, _, .realDiv => base.realDiv
  | _, _, _, .realLt => base.realLt
  | _, _, _, .nnrealAdd => base.nnrealAdd
  | _, _, _, .nnrealMul => base.nnrealMul
  | _, _, _, .positiveAdd => base.positiveAdd
  | _, _, _, .positiveAddNNReal => base.positiveAddNNReal
  | _, _, _, .positiveMul => base.positiveMul
  | _, _, _, .positiveDiv => base.positiveDiv
  | _, _, _, .realDivPositive => base.realDivPositive
  | _, _, _, .natEq => Nat.beq
  | _, _, _, .natAdd => Nat.add
  | _, _, _, .natSub => Nat.sub
  | _, _, _, .natLt => Nat.blt

/-- Whether a unary operation's meaning over the exact base is its meaning.
Rational arithmetic has no square root, exponential, logarithm, `log Γ`,
`log (1 + x)`, sine, cosine or arctangent, so those eight rows are not exact,
and `table?` refuses any phrase that uses them. -/
def UnaryOp.exact : {operand result : Ty} → UnaryOp operand result → Bool
  | _, _, .positiveSqrt => false
  | _, _, .expPositive => false
  | _, _, .logPositive => false
  | _, _, .lgamma => false
  | _, _, .log1p => false
  | _, _, .sin => false
  | _, _, .cos => false
  | _, _, .atan => false
  | _, _, .normalCdf => false
  | _, _, .logNormalCdf => false
  | _, _, _ => true

/-- Whether a constant's meaning over the exact base is its meaning. π is not
rational, so its row is not exact. -/
def NullaryOp.exact : {result : Ty} → NullaryOp result → Bool
  | _, .positivePi => false

/-- Whether a binary operation's meaning over the exact base is its meaning.
Every binary row is rational arithmetic, so every one is exact. -/
def BinaryOp.exact {left right result : Ty} (_ : BinaryOp left right result) : Bool :=
  true

/-- The three judgment forms: a value of a type, a graded computation, and a
primitive argument tuple. -/
inductive Judgment where
  | val (ty : Ty)
  | code (grade : Grade) (ty : Ty)
  | args (types : List Ty)
  deriving DecidableEq, Repr

/-- One judgment-indexed family gives every value, computation, and argument
child a direct recursive position.

It carries `thunk`, `force`, and `recur`. `recur` constructs syntax only. Its
least fixed point is in the higher-order meaning.
Every recursion over `Phrase` ranges over all contexts and judgments and names
its structural argument, so closed programs reduce by `rfl`.
-/
inductive Phrase : Ctx → Judgment → Type where
  | var {context : Ctx} {ty : Ty} : Var context ty → Phrase context (.val ty)
  | unit {context : Ctx} : Phrase context (.val .unit)
  | bool {context : Ctx} (value : Bool) : Phrase context (.val .bool)
  | atom {context : Ctx} (value : String) : Phrase context (.val .atom)
  | atomEq {context : Ctx} :
      Phrase context (.val .atom) → Phrase context (.val .atom) →
      Phrase context (.val .bool)
  | indexEq {context : Ctx} {shape : Shape} :
      Phrase context (.val (.index shape)) → Phrase context (.val (.index shape)) →
      Phrase context (.val .bool)
  | indexArith {context : Ctx} {n m : Nat} (op : IndexArith) :
      Phrase context (.val (.index [n])) → Phrase context (.val (.index [m])) →
      Phrase context (.val (Checked n))
  | nat {context : Ctx} (value : Nat) : Phrase context (.val .nat)
  | real {context : Ctx} (value : Rat) : Phrase context (.val .real)
  | nnrat {context : Ctx} (value : NNRat) : Phrase context (.val .nnreal)
  | positive {context : Ctx} (value : PosRat) : Phrase context (.val .positive)
  | interval {context : Ctx} (value : IntervalLiteral) :
      Phrase context (.val .unitInterval)
  /-- Lean data as a constant: an index, or a tensor whose entries a Lean
  function gives. The function is one closed term, so a literal is one node
  whatever its shape. -/
  | literal {context : Ctx} {ty : Ty} (form : LiteralForm ty) (value : form.kind.Carrier) :
      Phrase context (.val ty)
  | pair {context : Ctx} {left right : Ty} :
      Phrase context (.val left) → Phrase context (.val right) →
      Phrase context (.val (.product left right))
  | projectFirst {context : Ctx} {left right : Ty} :
      Phrase context (.val (.product left right)) → Phrase context (.val left)
  | projectSecond {context : Ctx} {left right : Ty} :
      Phrase context (.val (.product left right)) → Phrase context (.val right)
  | inl {context : Ctx} {left right : Ty} :
      Phrase context (.val left) → Phrase context (.val (.sum left right))
  | inr {context : Ctx} {left right : Ty} :
      Phrase context (.val right) → Phrase context (.val (.sum left right))
  | valueSumCases {context : Ctx} {left right result : Ty} :
      Phrase context (.val (.sum left right)) →
      Phrase (left :: context) (.val result) →
      Phrase (right :: context) (.val result) →
      Phrase context (.val result)
  | lam {context : Ctx} {argument result : Ty} :
      Phrase (argument :: context) (.val result) →
      Phrase context (.val (.arrow argument result))
  | app {context : Ctx} {argument result : Ty} :
      Phrase context (.val (.arrow argument result)) →
      Phrase context (.val argument) → Phrase context (.val result)
  | ite {context : Ctx} {result : Ty} :
      Phrase context (.val .bool) → Phrase context (.val result) →
      Phrase context (.val result) → Phrase context (.val result)
  | nullary {context : Ctx} {result : Ty} (op : NullaryOp result) :
      Phrase context (.val result)
  | unary {context : Ctx} {argument result : Ty} (op : UnaryOp argument result)
      (operand : Phrase context (.val argument)) : Phrase context (.val result)
  | binary {context : Ctx} {left right result : Ty} (op : BinaryOp left right result)
      (leftOperand : Phrase context (.val left)) (rightOperand : Phrase context (.val right)) :
      Phrase context (.val result)
  | reduce {context : Ctx} {shape : Shape} {element : Ty} (op : Reduction)
      (numeric : Numeric element) :
      Phrase context (.val (.tensor shape element)) → Phrase context (.val element)
  | tabulate {context : Ctx} {shape : Shape} {element : Ty} :
      Phrase (.index shape :: context) (.val element) →
      Phrase context (.val (.tensor shape element))
  | tensorIndex {context : Ctx} {shape : Shape} {element : Ty} :
      Phrase context (.val (.tensor shape element)) →
      Phrase context (.val (.index shape)) → Phrase context (.val element)
  | listNil {context : Ctx} {element : Ty} : Phrase context (.val (.list element))
  | listCons {context : Ctx} {element : Ty} :
      Phrase context (.val element) → Phrase context (.val (.list element)) →
      Phrase context (.val (.list element))
  | listView {context : Ctx} {element : Ty} :
      Phrase context (.val (.list element)) →
      Phrase context (.val (.sum .unit (.product element (.list element))))
  | listFold {context : Ctx} {element result : Ty} :
      Phrase context (.val (.arrow element (.arrow result result))) →
      Phrase context (.val result) → Phrase context (.val (.list element)) →
      Phrase context (.val result)
  | argsNil {context : Ctx} : Phrase context (.args [])
  | argsCons {context : Ctx} {ty : Ty} {types : List Ty} :
      Phrase context (.val ty) → Phrase context (.args types) →
      Phrase context (.args (ty :: types))
  | ret {context : Ctx} {result : Ty} :
      Phrase context (.val result) → Phrase context (.code .prob result)
  | realFn {context : Ctx} (function : RealFunction) :
      Phrase context (.val .real) → Phrase context (.code .prob .real)
  | prim {context : Ctx} (primitive : Prim) :
      Phrase context (.args primitive.parameters) →
      Phrase context (.code primitive.grade primitive.result)
  | lift {context : Ctx} {result : Ty} :
      Phrase context (.code .prob result) → Phrase context (.code .sfin result)
  | bind {context : Ctx} {first result : Ty} {left right : Grade} :
      Phrase context (.code left first) →
      Phrase (first :: context) (.code right result) →
      Phrase context (.code (Grade.join left right) result)
  | score {context : Ctx} :
      Phrase context (.val .nnreal) → Phrase context (.code .sfin .unit)
  | normalize {context : Ctx} {result : Ty} :
      Phrase context (.code .sfin result) → Phrase context (.code .prob result)
  | sumCases {context : Ctx} {left right result : Ty} {grade : Grade} :
      Phrase context (.val (.sum left right)) →
      Phrase (left :: context) (.code grade result) →
      Phrase (right :: context) (.code grade result) →
      Phrase context (.code grade result)
  | superpose {context : Ctx} {index result : Ty} :
      Countable index → Phrase (index :: context) (.code .sfin result) →
      Phrase context (.code .sfin result)
  | mem {context : Ctx} {key result : Ty} :
      Key key → Phrase (key :: context) (.code .prob result) →
      Phrase context (.code .prob (.arrow key result))
  | vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade} :
      Phrase context (.val (.tensor shape argument)) →
      Phrase (argument :: context) (.code grade result) →
      Phrase context (.code grade (.tensor shape result))
  | thunk {context : Ctx} {grade : Grade} {result : Ty} :
      Phrase context (.code grade result) → Phrase context (.val (.thunk grade result))
  | force {context : Ctx} {grade : Grade} {result : Ty} :
      Phrase context (.val (.thunk grade result)) → Phrase context (.code grade result)
  | recur {context : Ctx} {grade : Grade} {result : Ty} :
      Phrase (.thunk grade result :: context) (.code grade result) →
      Phrase context (.code grade result)

namespace Phrase

/-! The folded scalar operations keep their names, as patterns and as
constructors of terms. -/

@[match_pattern] abbrev intervalLt {context : Ctx} :
    Phrase context (.val .unitInterval) → Phrase context (.val .unitInterval) →
      Phrase context (.val .bool) :=
  Phrase.binary .intervalLt
@[match_pattern] abbrev realAdd {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.binary .realAdd
@[match_pattern] abbrev realMul {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.binary .realMul
@[match_pattern] abbrev realSub {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.binary .realSub
@[match_pattern] abbrev realDiv {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.binary .realDiv
@[match_pattern] abbrev realLt {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) → Phrase context (.val .bool) :=
  Phrase.binary .realLt
@[match_pattern] abbrev nnrealAdd {context : Ctx} :
    Phrase context (.val .nnreal) → Phrase context (.val .nnreal) →
      Phrase context (.val .nnreal) :=
  Phrase.binary .nnrealAdd
@[match_pattern] abbrev nnrealMul {context : Ctx} :
    Phrase context (.val .nnreal) → Phrase context (.val .nnreal) →
      Phrase context (.val .nnreal) :=
  Phrase.binary .nnrealMul
@[match_pattern] abbrev natToReal {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .real) :=
  Phrase.unary .natToReal
@[match_pattern] abbrev natFloor {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .nat) :=
  Phrase.unary .natFloor
@[match_pattern] abbrev intervalToReal {context : Ctx} :
    Phrase context (.val .unitInterval) → Phrase context (.val .real) :=
  Phrase.unary .intervalToReal
@[match_pattern] abbrev toNNReal {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .nnreal) :=
  Phrase.unary .toNNReal
@[match_pattern] abbrev nnrealToReal {context : Ctx} :
    Phrase context (.val .nnreal) → Phrase context (.val .real) :=
  Phrase.unary .nnrealToReal
@[match_pattern] abbrev positiveToReal {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .real) :=
  Phrase.unary .positiveToReal
@[match_pattern] abbrev positiveToNNReal {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .nnreal) :=
  Phrase.unary .positiveToNNReal
@[match_pattern] abbrev intervalToNNReal {context : Ctx} :
    Phrase context (.val .unitInterval) → Phrase context (.val .nnreal) :=
  Phrase.unary .intervalToNNReal
@[match_pattern] abbrev realNeg {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .realNeg
@[match_pattern] abbrev positiveSqrt {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .positive) :=
  Phrase.unary .positiveSqrt
@[match_pattern] abbrev expPositive {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .positive) :=
  Phrase.unary .expPositive
@[match_pattern] abbrev logPositive {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .real) :=
  Phrase.unary .logPositive
@[match_pattern] abbrev lgamma {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .real) :=
  Phrase.unary .lgamma
@[match_pattern] abbrev log1p {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .log1p
@[match_pattern] abbrev sin {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .sin
@[match_pattern] abbrev cos {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .cos
@[match_pattern] abbrev atan {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .atan
@[match_pattern] abbrev normalCdf {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .unitInterval) :=
  Phrase.unary .normalCdf
@[match_pattern] abbrev logNormalCdf {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .real) :=
  Phrase.unary .logNormalCdf
@[match_pattern] abbrev toPositive {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val (.sum .unit .positive)) :=
  Phrase.unary .toPositive
@[match_pattern] abbrev positivePi {context : Ctx} : Phrase context (.val .positive) :=
  Phrase.nullary .positivePi
@[match_pattern] abbrev positiveAdd {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .positive) →
      Phrase context (.val .positive) :=
  Phrase.binary .positiveAdd
@[match_pattern] abbrev positiveAddNNReal {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .nnreal) →
      Phrase context (.val .positive) :=
  Phrase.binary .positiveAddNNReal
@[match_pattern] abbrev positiveMul {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .positive) →
      Phrase context (.val .positive) :=
  Phrase.binary .positiveMul
@[match_pattern] abbrev positiveDiv {context : Ctx} :
    Phrase context (.val .positive) → Phrase context (.val .positive) →
      Phrase context (.val .positive) :=
  Phrase.binary .positiveDiv
@[match_pattern] abbrev realDivPositive {context : Ctx} :
    Phrase context (.val .real) → Phrase context (.val .positive) →
      Phrase context (.val .real) :=
  Phrase.binary .realDivPositive
@[match_pattern] abbrev natEq {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .bool) :=
  Phrase.binary .natEq
@[match_pattern] abbrev natAdd {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natAdd
@[match_pattern] abbrev natSub {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natSub
@[match_pattern] abbrev natLt {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .bool) :=
  Phrase.binary .natLt

end Phrase

/-- The value view of `Phrase`. -/
abbrev Val (context : Ctx) (ty : Ty) : Type := Phrase context (.val ty)

/-- The computation view of `Phrase`. -/
abbrev Code (context : Ctx) (grade : Grade) (ty : Ty) : Type :=
  Phrase context (.code grade ty)

/-- The primitive argument-tuple view of `Phrase`. -/
abbrev Args (context : Ctx) (types : List Ty) : Type := Phrase context (.args types)

/-- The closed Uniform primitive application. -/
def Uniform {context : Ctx} : Code context .prob .unitInterval :=
  .prim .uniform .argsNil

/-- A lane drawn from the weights: the categorical primitive applied to one
weight per lane, unmarked unless `positive` says otherwise. -/
def Code.categorical {context : Ctx} {count : Nat} [nonzero : NeZero count]
    (weights : Phrase context (.val (.tensor [count] .nnreal))) (positive : Bool := false) :
    Code context .prob (.index [count]) :=
  .prim (.categorical count nonzero positive) (.argsCons weights .argsNil)

/-! Typed views keep the familiar value and computation constructor names. -/

namespace Val

@[match_pattern] abbrev var {context : Ctx} {ty : Ty} : Var context ty → Val context ty :=
  Phrase.var
@[match_pattern] abbrev unit {context : Ctx} : Val context .unit := Phrase.unit
@[match_pattern] abbrev bool {context : Ctx} : Bool → Val context .bool := Phrase.bool
@[match_pattern] abbrev atom {context : Ctx} : String → Val context .atom := Phrase.atom
@[match_pattern] abbrev atomEq {context : Ctx} :
    Val context .atom → Val context .atom → Val context .bool := Phrase.atomEq
@[match_pattern] abbrev indexEq {context : Ctx} {shape : Shape} :
    Val context (.index shape) → Val context (.index shape) → Val context .bool :=
  Phrase.indexEq
@[match_pattern] abbrev nat {context : Ctx} : Nat → Val context .nat := Phrase.nat
@[match_pattern] abbrev real {context : Ctx} : Rat → Val context .real := Phrase.real
@[match_pattern] abbrev nnrat {context : Ctx} : NNRat → Val context .nnreal := Phrase.nnrat
@[match_pattern] abbrev positive {context : Ctx} : PosRat → Val context .positive :=
  Phrase.positive
@[match_pattern] abbrev interval {context : Ctx} :
    IntervalLiteral → Val context .unitInterval := Phrase.interval
@[match_pattern] abbrev indexArith {context : Ctx} {n m : Nat} :
    IndexArith → Val context (.index [n]) → Val context (.index [m]) →
      Val context (Checked n) := Phrase.indexArith

@[match_pattern] abbrev literal {context : Ctx} {ty : Ty} :
    (form : LiteralForm ty) → form.kind.Carrier → Val context ty := Phrase.literal
@[match_pattern] abbrev pair {context : Ctx} {left right : Ty} :
    Val context left → Val context right → Val context (.product left right) := Phrase.pair
@[match_pattern] abbrev fst {context : Ctx} {left right : Ty} :
    Val context (.product left right) → Val context left := Phrase.projectFirst
@[match_pattern] abbrev snd {context : Ctx} {left right : Ty} :
    Val context (.product left right) → Val context right := Phrase.projectSecond
@[match_pattern] abbrev inl {context : Ctx} {left right : Ty} :
    Val context left → Val context (.sum left right) := Phrase.inl
@[match_pattern] abbrev inr {context : Ctx} {left right : Ty} :
    Val context right → Val context (.sum left right) := Phrase.inr
@[match_pattern] abbrev sumCases {context : Ctx} {left right result : Ty} :
    Val context (.sum left right) → Val (left :: context) result →
    Val (right :: context) result → Val context result := Phrase.valueSumCases
@[match_pattern] abbrev lam {context : Ctx} {argument result : Ty} :
    Val (argument :: context) result → Val context (.arrow argument result) := Phrase.lam
@[match_pattern] abbrev app {context : Ctx} {argument result : Ty} :
    Val context (.arrow argument result) → Val context argument → Val context result :=
  Phrase.app
@[match_pattern] abbrev ite {context : Ctx} {result : Ty} :
    Val context .bool → Val context result → Val context result → Val context result :=
  Phrase.ite
@[match_pattern] abbrev intervalLt {context : Ctx} :
    Val context .unitInterval → Val context .unitInterval → Val context .bool :=
  Phrase.intervalLt
@[match_pattern] abbrev realAdd {context : Ctx} :
    Val context .real → Val context .real → Val context .real := Phrase.realAdd
@[match_pattern] abbrev realMul {context : Ctx} :
    Val context .real → Val context .real → Val context .real := Phrase.realMul
@[match_pattern] abbrev realSub {context : Ctx} :
    Val context .real → Val context .real → Val context .real := Phrase.realSub
@[match_pattern] abbrev realDiv {context : Ctx} :
    Val context .real → Val context .real → Val context .real := Phrase.realDiv
@[match_pattern] abbrev natToReal {context : Ctx} :
    Val context .nat → Val context .real := Phrase.natToReal
@[match_pattern] abbrev natFloor {context : Ctx} :
    Val context .real → Val context .nat := Phrase.natFloor
@[match_pattern] abbrev intervalToReal {context : Ctx} :
    Val context .unitInterval → Val context .real := Phrase.intervalToReal
@[match_pattern] abbrev toNNReal {context : Ctx} :
    Val context .real → Val context .nnreal := Phrase.toNNReal
@[match_pattern] abbrev nnrealToReal {context : Ctx} :
    Val context .nnreal → Val context .real := Phrase.nnrealToReal
@[match_pattern] abbrev positiveToReal {context : Ctx} :
    Val context .positive → Val context .real := Phrase.positiveToReal
@[match_pattern] abbrev positiveToNNReal {context : Ctx} :
    Val context .positive → Val context .nnreal := Phrase.positiveToNNReal
@[match_pattern] abbrev intervalToNNReal {context : Ctx} :
    Val context .unitInterval → Val context .nnreal := Phrase.intervalToNNReal
@[match_pattern] abbrev realNeg {context : Ctx} :
    Val context .real → Val context .real := Phrase.realNeg
@[match_pattern] abbrev realLt {context : Ctx} :
    Val context .real → Val context .real → Val context .bool := Phrase.realLt
@[match_pattern] abbrev nnrealAdd {context : Ctx} :
    Val context .nnreal → Val context .nnreal → Val context .nnreal := Phrase.nnrealAdd
@[match_pattern] abbrev nnrealMul {context : Ctx} :
    Val context .nnreal → Val context .nnreal → Val context .nnreal := Phrase.nnrealMul
@[match_pattern] abbrev positiveSqrt {context : Ctx} :
    Val context .positive → Val context .positive := Phrase.positiveSqrt
@[match_pattern] abbrev expPositive {context : Ctx} :
    Val context .real → Val context .positive := Phrase.expPositive
@[match_pattern] abbrev logPositive {context : Ctx} :
    Val context .positive → Val context .real := Phrase.logPositive
@[match_pattern] abbrev lgamma {context : Ctx} :
    Val context .positive → Val context .real := Phrase.lgamma
@[match_pattern] abbrev log1p {context : Ctx} :
    Val context .real → Val context .real := Phrase.log1p
@[match_pattern] abbrev sin {context : Ctx} :
    Val context .real → Val context .real := Phrase.sin
@[match_pattern] abbrev cos {context : Ctx} :
    Val context .real → Val context .real := Phrase.cos
@[match_pattern] abbrev atan {context : Ctx} :
    Val context .real → Val context .real := Phrase.atan
@[match_pattern] abbrev normalCdf {context : Ctx} :
    Val context .real → Val context .unitInterval := Phrase.normalCdf
@[match_pattern] abbrev logNormalCdf {context : Ctx} :
    Val context .real → Val context .real := Phrase.logNormalCdf
@[match_pattern] abbrev toPositive {context : Ctx} :
    Val context .real → Val context (.sum .unit .positive) := Phrase.toPositive
@[match_pattern] abbrev positivePi {context : Ctx} : Val context .positive :=
  Phrase.positivePi
@[match_pattern] abbrev positiveAdd {context : Ctx} :
    Val context .positive → Val context .positive → Val context .positive :=
  Phrase.positiveAdd
@[match_pattern] abbrev positiveAddNNReal {context : Ctx} :
    Val context .positive → Val context .nnreal → Val context .positive :=
  Phrase.positiveAddNNReal
@[match_pattern] abbrev positiveMul {context : Ctx} :
    Val context .positive → Val context .positive → Val context .positive :=
  Phrase.positiveMul
@[match_pattern] abbrev positiveDiv {context : Ctx} :
    Val context .positive → Val context .positive → Val context .positive :=
  Phrase.positiveDiv
@[match_pattern] abbrev realDivPositive {context : Ctx} :
    Val context .real → Val context .positive → Val context .real :=
  Phrase.realDivPositive
@[match_pattern] abbrev natEq {context : Ctx} :
    Val context .nat → Val context .nat → Val context .bool :=
  Phrase.natEq
@[match_pattern] abbrev natAdd {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natAdd
@[match_pattern] abbrev natSub {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natSub
@[match_pattern] abbrev natLt {context : Ctx} :
    Val context .nat → Val context .nat → Val context .bool :=
  Phrase.natLt
@[match_pattern] abbrev reduce {context : Ctx} {shape : Shape} {element : Ty}
    (op : Reduction) (numeric : Numeric element) :
    Val context (.tensor shape element) → Val context element := Phrase.reduce op numeric
@[match_pattern] abbrev tabulate {context : Ctx} {shape : Shape} {element : Ty} :
    Val (.index shape :: context) element → Val context (.tensor shape element) :=
  Phrase.tabulate
@[match_pattern] abbrev tensorIndex {context : Ctx} {shape : Shape} {element : Ty} :
    Val context (.tensor shape element) → Val context (.index shape) → Val context element :=
  Phrase.tensorIndex
@[match_pattern] abbrev listNil {context : Ctx} {element : Ty} :
    Val context (.list element) := Phrase.listNil
@[match_pattern] abbrev listCons {context : Ctx} {element : Ty} :
    Val context element → Val context (.list element) → Val context (.list element) :=
  Phrase.listCons
@[match_pattern] abbrev listView {context : Ctx} {element : Ty} :
    Val context (.list element) → Val context (.sum .unit (.product element (.list element))) :=
  Phrase.listView
@[match_pattern] abbrev listFold {context : Ctx} {element result : Ty} :
    Val context (.arrow element (.arrow result result)) → Val context result →
    Val context (.list element) → Val context result := Phrase.listFold
@[match_pattern] abbrev thunk {context : Ctx} {grade : Grade} {result : Ty} :
    Code context grade result → Val context (.thunk grade result) := Phrase.thunk

end Val

/-- The reciprocal of a shape's number of entries, as an exact rational. An empty
shape has none, and the reciprocal is then zero, as totalized division gives. -/
def Shape.reciprocalCount (shape : Shape) : NNRat :=
  ⟨Rat.divInt 1 (Shape.enumerate shape).length,
    Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)⟩

/-- The mean of a numeric tensor: the reciprocal of its number of entries times
its sum. It is Church code, not a reduction of its own. The scale is on the
left, where the integral's scaling laws put a constant. -/
def Val.mean {context : Ctx} {shape : Shape} :
    {element : Ty} → Numeric element → Val context (.tensor shape element) →
      Val context element
  | _, .real, tensor =>
      .realMul (.real (Shape.reciprocalCount shape).val) (.reduce .sum .real tensor)
  | _, .nnreal, tensor =>
      .nnrealMul (.nnrat (Shape.reciprocalCount shape)) (.reduce .sum .nnreal tensor)

namespace Code

@[match_pattern] abbrev ret {context : Ctx} {result : Ty} :
    Val context result → Code context .prob result := Phrase.ret
@[match_pattern] abbrev realFn {context : Ctx} (function : RealFunction) :
    Val context .real → Code context .prob .real := Phrase.realFn function

@[match_pattern] abbrev prim {context : Ctx} (primitive : Prim) :
    Args context primitive.parameters →
    Code context primitive.grade primitive.result := Phrase.prim primitive
@[match_pattern] abbrev lift {context : Ctx} {result : Ty} :
    Code context .prob result → Code context .sfin result := Phrase.lift
@[match_pattern] abbrev bind {context : Ctx} {first result : Ty} {left right : Grade} :
    Code context left first → Code (first :: context) right result →
    Code context (Grade.join left right) result := Phrase.bind
@[match_pattern] abbrev score {context : Ctx} :
    Val context .nnreal → Code context .sfin .unit := Phrase.score
@[match_pattern] abbrev normalize {context : Ctx} {result : Ty} :
    Code context .sfin result → Code context .prob result := Phrase.normalize
@[match_pattern] abbrev sumCases {context : Ctx} {left right result : Ty} {grade : Grade} :
    Val context (.sum left right) → Code (left :: context) grade result →
    Code (right :: context) grade result → Code context grade result := Phrase.sumCases
@[match_pattern] abbrev superpose {context : Ctx} {index result : Ty} :
    Countable index → Code (index :: context) .sfin result → Code context .sfin result :=
  Phrase.superpose
@[match_pattern] abbrev mem {context : Ctx} {key result : Ty} :
    Key key → Code (key :: context) .prob result → Code context .prob (.arrow key result) :=
  Phrase.mem
@[match_pattern] abbrev vmap {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} :
    Val context (.tensor shape argument) → Code (argument :: context) grade result →
    Code context grade (.tensor shape result) := Phrase.vmap
@[match_pattern] abbrev force {context : Ctx} {grade : Grade} {result : Ty} :
    Val context (.thunk grade result) → Code context grade result := Phrase.force
@[match_pattern] abbrev rec {context : Ctx} {grade : Grade} {result : Ty} :
    Code (.thunk grade result :: context) grade result → Code context grade result :=
  Phrase.recur

/-- Surface conditioning elaborates before quotation to bind-score-return. -/
def condition {context : Ctx} {result : Ty}
    (source : Code context .prob result)
    (likelihood : Val (result :: context) .nnreal) :
    Code context .sfin result :=
  bind source (bind (score likelihood) (ret (Val.var (.tail .head))))

@[trust_claim] theorem condition_expands {context : Ctx} {result : Ty}
    (source : Code context .prob result)
    (likelihood : Val (result :: context) .nnreal) :
    condition source likelihood =
      bind source (bind (score likelihood) (ret (Val.var (.tail .head)))) :=
  rfl

/-- A derived real-valued Uniform computation. Conversion is deterministic;
the only random primitive remains `uniform`. -/
def uniformReal {context : Ctx} : Code context .prob .real :=
  bind Uniform (ret (Val.intervalToReal (Val.var .head)))

end Code

/-- Syntactic generative-fragment evidence. It is thunk freedom plus total types
at variables, projections, injections, and abstractions. It rejects `lift`,
`score`, `normalize`, `superpose`, `mem`, `thunk`, `force`, and `recur`, so it
cannot gate the denotation of scored code. Runtime support and laws require
their own realization judgment. -/
@[implicit_reducible] def Phrase.admitted : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var (ty := ty) _ => ty.total
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .atom _ => true
  | _, _, .atomEq left right => left.admitted && right.admitted
  | _, _, .indexEq left right => left.admitted && right.admitted
  | _, _, .indexArith _ left right => left.admitted && right.admitted
  | _, _, .nat _ => true
  | _, _, .real _ => true
  | _, _, .nnrat _ => true
  | _, _, .positive _ => true
  | _, _, .interval _ => true
  | _, _, .literal _ _ => true
  | _, _, .pair left right => left.admitted && right.admitted
  | _, _, .projectFirst (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .projectSecond (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .inl (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .inr (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .valueSumCases scrutinee left right =>
      scrutinee.admitted && (left.admitted && right.admitted)
  | _, _, .lam (argument := argument) (result := result) body =>
      argument.total && (result.total && body.admitted)
  | _, _, .app function argument => function.admitted && argument.admitted
  | _, _, .ite condition left right =>
      condition.admitted && (left.admitted && right.admitted)
  | _, _, .binary _ left right => left.admitted && right.admitted
  | _, _, .nullary _ => true
  | _, _, .unary _ child => child.admitted
  | _, _, .reduce _ _ tensor => tensor.admitted
  | _, _, .tabulate body => body.admitted
  | _, _, .tensorIndex tensor index => tensor.admitted && index.admitted
  | _, _, .listNil (element := element) => element.total
  | _, _, .listCons head tail => head.admitted && tail.admitted
  | _, _, .listView child => child.admitted
  | _, _, .listFold step initial values =>
      step.admitted && (initial.admitted && values.admitted)
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => first.admitted && rest.admitted
  | _, _, .ret value => value.admitted
  | _, _, .realFn _ argument => argument.admitted
  | _, _, .prim _ arguments => arguments.admitted
  | _, _, .lift _ => false
  | _, _, .bind source body => source.admitted && body.admitted
  | _, _, .score _ => false
  | _, _, .normalize _ => false
  | _, _, .sumCases scrutinee left right =>
      scrutinee.admitted && (left.admitted && right.admitted)
  | _, _, .superpose _ _ => false
  | _, _, .mem _ _ => false
  | _, _, .vmap values body => values.admitted && body.admitted
  | _, _, .thunk _ => false
  | _, _, .force _ => false
  | _, _, .recur _ => false
termination_by structural _ _ phrase => phrase

/-- Whether every scalar row in a phrase is exact: whether the phrase's value
over the exact base represents its value over the reals. Only `positiveSqrt`,
`expPositive`, `logPositive`, `lgamma`, `log1p`, `sin`, `cos`, `atan`,
`normalCdf`, `logNormalCdf` and `positivePi` are not. Code is checked through
its children, so a table built from exact code reads no inexact row. -/
def Phrase.exact : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .atom _ => true
  | _, _, .atomEq left right => left.exact && right.exact
  | _, _, .indexEq left right => left.exact && right.exact
  | _, _, .indexArith _ left right => left.exact && right.exact
  | _, _, .nat _ => true
  | _, _, .real _ => true
  | _, _, .nnrat _ => true
  | _, _, .positive _ => true
  | _, _, .interval _ => true
  | _, _, .literal _ _ => true
  | _, _, .pair left right => left.exact && right.exact
  | _, _, .projectFirst child => child.exact
  | _, _, .projectSecond child => child.exact
  | _, _, .inl child => child.exact
  | _, _, .inr child => child.exact
  | _, _, .valueSumCases scrutinee left right =>
      scrutinee.exact && (left.exact && right.exact)
  | _, _, .lam body => body.exact
  | _, _, .app function argument => function.exact && argument.exact
  | _, _, .ite condition left right => condition.exact && (left.exact && right.exact)
  | _, _, .binary op left right => op.exact && (left.exact && right.exact)
  | _, _, .nullary op => op.exact
  | _, _, .unary op child => op.exact && child.exact
  | _, _, .reduce _ _ tensor => tensor.exact
  | _, _, .tabulate body => body.exact
  | _, _, .tensorIndex tensor index => tensor.exact && index.exact
  | _, _, .listNil => true
  | _, _, .listCons head tail => head.exact && tail.exact
  | _, _, .listView child => child.exact
  | _, _, .listFold step initial values => step.exact && (initial.exact && values.exact)
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => first.exact && rest.exact
  | _, _, .ret value => value.exact
  | _, _, .realFn _ argument => argument.exact
  | _, _, .prim _ arguments => arguments.exact
  | _, _, .lift body => body.exact
  | _, _, .bind source body => source.exact && body.exact
  | _, _, .score weight => weight.exact
  | _, _, .normalize body => body.exact
  | _, _, .sumCases scrutinee left right => scrutinee.exact && (left.exact && right.exact)
  | _, _, .superpose _ body => body.exact
  | _, _, .mem _ body => body.exact
  | _, _, .vmap values body => values.exact && body.exact
  | _, _, .thunk body => body.exact
  | _, _, .force child => child.exact
  | _, _, .recur body => body.exact
termination_by structural _ _ phrase => phrase

/-- Exactness evidence: every scalar row of the phrase is exact. -/
abbrev Exact {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.exact = true

/-- Evaluation evidence. qed states it for values; evaluation reads it at every
judgment, where it is `admitted`. -/
abbrev Pure {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.admitted = true

/-- Admitted probability code: the sampling exhibit, not a denotation gate. -/
abbrev Runnable {context : Ctx} {result : Ty} (code : Code context .prob result) : Prop :=
  code.admitted = true

@[trust_claim] theorem Runnable.ret {context : Ctx} {result : Ty} (value : Val context result)
    (pure : Pure value) : Runnable (Code.ret value) :=
  pure

@[trust_claim] theorem Runnable.uniform (context : Ctx) : Runnable (Uniform (context := context)) :=
  rfl

@[trust_claim] theorem Runnable.bind {context : Ctx} {first result : Ty}
    (source : Code context .prob first) (body : Code (first :: context) .prob result)
    (sourceRuns : Runnable source) (bodyRuns : Runnable body) :
    Runnable (Code.bind source body) :=
  Bool.and_eq_true_iff.mpr ⟨sourceRuns, bodyRuns⟩

/-- The number of syntax nodes. -/
def Phrase.size : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .atom _ => 1
  | _, _, .atomEq left right => left.size + right.size + 1
  | _, _, .indexEq left right => left.size + right.size + 1
  | _, _, .indexArith _ left right => left.size + right.size + 1
  | _, _, .nat _ => 1
  | _, _, .real _ => 1
  | _, _, .nnrat _ => 1
  | _, _, .positive _ => 1
  | _, _, .interval _ => 1
  | _, _, .literal _ _ => 1
  | _, _, .pair left right => left.size + right.size + 1
  | _, _, .projectFirst child => child.size + 1
  | _, _, .projectSecond child => child.size + 1
  | _, _, .inl child => child.size + 1
  | _, _, .inr child => child.size + 1
  | _, _, .valueSumCases scrutinee left right =>
      scrutinee.size + left.size + right.size + 1
  | _, _, .lam body => body.size + 1
  | _, _, .app function argument => function.size + argument.size + 1
  | _, _, .ite condition left right => condition.size + left.size + right.size + 1
  | _, _, .binary _ left right => left.size + right.size + 1
  | _, _, .nullary _ => 1
  | _, _, .unary _ child => child.size + 1
  | _, _, .reduce _ _ tensor => tensor.size + 1
  | _, _, .tabulate body => body.size + 1
  | _, _, .tensorIndex tensor index => tensor.size + index.size + 1
  | _, _, .listNil => 1
  | _, _, .listCons head tail => head.size + tail.size + 1
  | _, _, .listView child => child.size + 1
  | _, _, .listFold step initial values => step.size + initial.size + values.size + 1
  | _, _, .argsNil => 1
  | _, _, .argsCons first rest => first.size + rest.size + 1
  | _, _, .ret value => value.size + 1
  | _, _, .realFn _ argument => argument.size + 1
  | _, _, .prim _ arguments => arguments.size + 1
  | _, _, .lift body => body.size + 1
  | _, _, .bind source body => source.size + body.size + 1
  | _, _, .score weight => weight.size + 1
  | _, _, .normalize body => body.size + 1
  | _, _, .sumCases scrutinee left right => scrutinee.size + left.size + right.size + 1
  | _, _, .superpose _ body => body.size + 1
  | _, _, .mem _ body => body.size + 1
  | _, _, .vmap values body => values.size + body.size + 1
  | _, _, .thunk body => body.size + 1
  | _, _, .force value => value.size + 1
  | _, _, .recur body => body.size + 1
termination_by structural _ _ phrase => phrase

/-- Judgment-indexed denotations. Values and argument tuples read an
environment. Code carries no evidence-gated denotation here. -/
@[implicit_reducible] def JDen (base : Base) (context : Ctx) : Judgment → Type
  | .val ty => Env base context → ty.denote base
  | .args types => Env base context → Args.Denote base types
  | .code _ _ => PUnit

/-- Precompose a judgment denotation with an environment map. Code is unchanged. -/
def JDen.comap (base : Base) {source target : Ctx}
    (environmentMap : Env base target → Env base source) :
    {judgment : Judgment} → JDen base source judgment → JDen base target judgment
  | .val _, denotation => fun environment => denotation (environmentMap environment)
  | .args _, denotation => fun environment => denotation (environmentMap environment)
  | .code _ _, denotation => denotation

/-- Two judgment denotations agree at their environments. Code agrees
trivially. -/
def JDen.Agree (base : Base) {source target : Ctx} :
    (judgment : Judgment) → JDen base source judgment → Env base source →
      JDen base target judgment → Env base target → Prop
  | .val _, left, leftEnvironment, right, rightEnvironment =>
      left leftEnvironment = right rightEnvironment
  | .args _, left, leftEnvironment, right, rightEnvironment =>
      left leftEnvironment = right rightEnvironment
  | .code _ _, _, _, _, _ => True

namespace Pure

theorem left {first second : Bool} (both : (first && second) = true) : first = true :=
  (Bool.and_eq_true_iff.mp both).1

theorem right {first second : Bool} (both : (first && second) = true) : second = true :=
  (Bool.and_eq_true_iff.mp both).2

end Pure

/-- Evaluate a phrase under `Pure` evidence. Values and argument tuples are total
relative to the base interpretation. Thunks are never pure. -/
@[trust_claim] def Phrase.eval (base : Base) :
    {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Pure phrase → JDen base context judgment
  | _, _, .var boundVar, _ => fun environment => boundVar.get base environment
  | _, _, .unit, _ => fun _ => ()
  | _, _, .bool value, _ => fun _ => value
  | _, _, .atom value, _ => fun _ => value
  | _, _, .atomEq left right, pure => fun environment =>
      String.decEq (left.eval base (Pure.left pure) environment)
        (right.eval base (Pure.right pure) environment) |>.decide
  | _, _, .indexEq (shape := shape) left right, pure => fun environment =>
      Shape.indexEqual shape (left.eval base (Pure.left pure) environment)
        (right.eval base (Pure.right pure) environment)
  | _, _, .indexArith op left right, pure => fun environment =>
      op.eval (left.eval base (Pure.left pure) environment)
        (right.eval base (Pure.right pure) environment)
  | _, _, .nat value, _ => fun _ => value
  | _, _, .real value, _ => fun _ => base.realLiteral value
  | _, _, .nnrat value, _ => fun _ => base.nnrealLiteral value
  | _, _, .positive value, _ => fun _ => base.positiveLiteral value
  | _, _, .interval value, _ => fun _ => base.intervalLiteral value
  | _, _, .literal form value, _ => fun _ => form.kind.denote base value
  | _, _, .pair left right, pure => fun environment =>
      (left.eval base (Pure.left pure) environment,
        right.eval base (Pure.right pure) environment)
  | _, _, .projectFirst child, pure => fun environment =>
      (child.eval base (Pure.right (Pure.right pure)) environment).1
  | _, _, .projectSecond child, pure => fun environment =>
      (child.eval base (Pure.right (Pure.right pure)) environment).2
  | _, _, .inl child, pure => fun environment =>
      Sum.inl (child.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .inr child, pure => fun environment =>
      Sum.inr (child.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .valueSumCases scrutinee left right, pure => fun environment =>
      match scrutinee.eval base (Pure.left pure) environment with
      | .inl value => left.eval base (Pure.left (Pure.right pure)) (value, environment)
      | .inr value => right.eval base (Pure.right (Pure.right pure)) (value, environment)
  | _, _, .lam (argument := argumentType) body, pure => fun environment argument =>
      body.eval base (Pure.right (Pure.right pure)) (argumentType.share base argument, environment)
  | _, _, .app function argument, pure => fun environment =>
      function.eval base (Pure.left pure) environment
        (argument.eval base (Pure.right pure) environment)
  | _, _, .ite condition left right, pure => fun environment =>
      match condition.eval base (Pure.left pure) environment with
      | true => left.eval base (Pure.left (Pure.right pure)) environment
      | false => right.eval base (Pure.right (Pure.right pure)) environment
  | _, _, .binary op left right, pure => fun environment =>
      op.eval base (left.eval base (Pure.left pure) environment)
        (right.eval base (Pure.right pure) environment)
  | _, _, .nullary op, _ => fun _ => op.eval base
  | _, _, .unary op child, pure => fun environment =>
      op.eval base (child.eval base pure environment)
  | _, _, .reduce op numeric tensor, pure => fun environment =>
      base.reduce op numeric (tensor.eval base pure environment)
  | _, _, .tabulate body, pure => fun environment index =>
      body.eval base pure (index, environment)
  | _, _, .tensorIndex tensor index, pure => fun environment =>
      tensor.eval base (Pure.left pure) environment
        (index.eval base (Pure.right pure) environment)
  | _, _, .listNil, _ => fun _ => []
  | _, _, .listCons head tail, pure => fun environment =>
      head.eval base (Pure.left pure) environment :: tail.eval base (Pure.right pure) environment
  | _, _, .listView child, pure => fun environment =>
      match child.eval base pure environment with
      | [] => .inl ()
      | head :: tail => .inr (head, tail)
  | _, _, .listFold step initial values, pure => fun environment =>
      (values.eval base (Pure.right (Pure.right pure)) environment).foldr
        (step.eval base (Pure.left pure) environment)
        (initial.eval base (Pure.left (Pure.right pure)) environment)
  | _, _, .argsNil, _ => fun _ => ()
  | _, _, .argsCons first rest, pure => fun environment =>
      (first.eval base (Pure.left pure) environment,
        rest.eval base (Pure.right pure) environment)
  | _, _, .ret _, _ => ⟨⟩
  | _, _, .realFn _ _, _ => ⟨⟩
  | _, _, .prim _ _, _ => ⟨⟩
  | _, _, .lift _, _ => ⟨⟩
  | _, _, .bind _ _, _ => ⟨⟩
  | _, _, .score _, _ => ⟨⟩
  | _, _, .normalize _, _ => ⟨⟩
  | _, _, .sumCases _ _ _, _ => ⟨⟩
  | _, _, .superpose _ _, _ => ⟨⟩
  | _, _, .mem _ _, _ => ⟨⟩
  | _, _, .vmap _ _, _ => ⟨⟩
  | _, _, .thunk _, pure => absurd pure Bool.false_ne_true
  | _, _, .force _, _ => ⟨⟩
  | _, _, .recur _, _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations Phrase.admitted Phrase.size Phrase.eval

/-- A value case reads the arm its scrutinee's value names. -/
@[trust_claim] theorem Val.eval_sumCases (base : Base) {context : Ctx} {left right result : Ty}
    (scrutinee : Val context (.sum left right)) (onLeft : Val (left :: context) result)
    (onRight : Val (right :: context) result) (pure : Pure (Val.sumCases scrutinee onLeft onRight))
    (environment : Env base context) :
    (Val.sumCases scrutinee onLeft onRight).eval base pure environment =
      Sum.elim (fun value => onLeft.eval base (Pure.left (Pure.right pure)) (value, environment))
        (fun value => onRight.eval base (Pure.right (Pure.right pure)) (value, environment))
        (scrutinee.eval base (Pure.left pure) environment) := by
  simp only [Phrase.eval]
  cases scrutinee.eval base (Pure.left pure) environment <;> rfl

end RePPL.Ch
