import RePPL.Choir.Dialect
import Problib.Relation.List
import RePPL.Ch.Finite.Retry

/-! A semantics of the `church` dialect, on arbitrary modules.

`RePPL/Choir/Dialect.lean` says what a module is and `RePPL/Choir/Lower.lean`
says which modules a phrase produces. Neither says what a module means. This
module says it, for every `Module` value and not only for the image of `lower`,
so that `lower_sound` compares two independently defined things.

The shape of the answer is fixed by three facts about the mirror.

* An operation carries no result level. Choir numbers values globally and an
  operation takes the next free level, so the evaluator threads the same
  counter `emit` threads: an operation takes `next`, its regions follow from
  `next + 1`, and a region with a block argument spends one level on it.
  `Op.levels` counts what an operation spends, so no clause has to return a
  counter.
* An operand is a level, so the state is a store from levels to values. It is a
  function rather than a list, because a `lam` region's body numbers from its
  block argument and a list store would need length bookkeeping the mirror does
  not carry.
* A region's body may fail to evaluate, and a region under `church.lam` is the
  body of a function of its block argument. `Option` does not commute with an
  infinite function space, so the value a module stores at an arrow type is a
  partial function, and the dialect's carrier `Value` is lambda-Ch's own
  carrier everywhere except there. `Related` below is the resulting logical
  relation, and at an arrow-free type it is equality.

Randomness enters at two operations. `church.categorical` draws a lane from
finite weights, so its law is a finite table the evaluator binds. A uniform
draw has no finite measure, so `church.uniform` is the only clause that is not
a fold: the
operations between it and the `church.ret` that closes its grade boundary are
evaluated in a decision tree whose only splits are `church.interval_lt` against
a stored threshold, and that tree is integrated over the unit interval by the
same interval refinement the term evaluator uses. Any other consumer of a draw
leaves the dialect's domain, exactly as it leaves the graph's.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability

/-! ### Values -/

/-- The dialect's value carrier.

It is the term evaluator's carrier, `Ty.denote Finite.base`, at every type but
an arrow, where a stored function is partial because the region that computes
it may fail. A real is a `Term`, and a nonnegative, positive or unit-interval
real is a term with that bound. `Related` relates the two carriers. -/
@[implicit_reducible] def Value : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .atom => String
  | .nat => Nat
  | .real => Finite.Term
  | .nnreal => Finite.NNTerm
  | .positive => Finite.PosTerm
  | .unitInterval => Finite.UnitTerm
  | .index shape => Shape.Index shape
  | .product left right => Value left × Value right
  | .sum left right => Sum (Value left) (Value right)
  | .arrow argument result => Value argument → Option (Value result)
  | .tensor shape element => Shape.Index shape → Value element
  | .list element => List (Value element)
  | .thunk _ _ => Empty

/-- A stored value, with the type it was stored at. Operand types are not
recorded in the mirror -- `church.first` names the type it projects out and not
the type it discards -- so a store entry carries its own type and the evaluator
reads it back. -/
structure Entry where
  ty : Ty
  value : Value ty

/-- A store sends a de Bruijn level to the value defined there. -/
def Store : Type := Nat → Option Entry

namespace Store

/-- The store before any operation has run. -/
def empty : Store := fun _ => none

/-- Define a level. -/
def set (store : Store) (level : Nat) (entry : Entry) : Store :=
  fun probe => if probe = level then some entry else store probe

/-- Read a level at an expected type, or refuse. -/
def read (store : Store) (level : Nat) (ty : Ty) : Option (Value ty) :=
  match store level with
  | none => none
  | some entry => if same : entry.ty = ty then some (same ▸ entry.value) else none

@[simp] theorem read_set_self (store : Store) (level : Nat) (ty : Ty) (value : Value ty) :
    (store.set level ⟨ty, value⟩).read level ty = some value := by
  simp [read, set]

@[simp] theorem read_set_other (store : Store) (level probe : Nat) (entry : Entry)
    (ty : Ty) (distinct : probe ≠ level) :
    (store.set level entry).read probe ty = store.read probe ty := by
  simp only [read, set, ite_eq_right distinct]

end Store

/-! ### The relation to lambda-Ch's carrier

Both carriers are read by the same evaluator only at an arrow, where one is
total and the other is not. The relation is therefore equality at every other
type, built structurally, and the arrow clause is the Kripke-style one: related
arguments go to related results, and the partial side is defined there. -/

/-- A dialect value stands for a lambda-Ch value. -/
def Related : (ty : Ty) → Value ty → ty.denote Finite.base → Prop
  | .unit, stored, semantic => stored = semantic
  | .bool, stored, semantic => stored = semantic
  | .atom, stored, semantic => stored = semantic
  | .nat, stored, semantic => stored = semantic
  | .real, stored, semantic => stored = semantic
  | .nnreal, stored, semantic => stored = semantic
  | .positive, stored, semantic => stored = semantic
  | .unitInterval, stored, semantic => stored = semantic
  | .index _, stored, semantic => stored = semantic
  | .product left right, stored, semantic =>
      Related left stored.1 semantic.1 ∧ Related right stored.2 semantic.2
  | .sum left right, stored, semantic =>
      match stored, semantic with
      | .inl stored, .inl semantic => Related left stored semantic
      | .inr stored, .inr semantic => Related right stored semantic
      | _, _ => False
  | .arrow argument result, stored, semantic =>
      ∀ storedArgument semanticArgument,
        Related argument storedArgument semanticArgument →
        ∃ storedResult, stored storedArgument = some storedResult ∧
          Related result storedResult (semantic semanticArgument)
  | .tensor _ element, stored, semantic =>
      ∀ index, Related element (stored index) (semantic index)
  | .list element, stored, semantic => Problib.Relation.ListLift (Related element) stored semantic
  | .thunk _ _, stored, _ => stored.elim

/-! ### Reading a value back

At an arrow-free type the two carriers agree, so a dialect value decodes to a
lambda-Ch value and `Related` becomes equality. `decode` is total and answers
`none` at an arrow, because no total function can be recovered from a partial
one. -/

/-- A type with no arrow and no thunk in it. -/
def Ground : Ty → Bool
  | .unit | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval => true
  | .index _ => true
  | .product left right => Ground left && Ground right
  | .sum left right => Ground left && Ground right
  | .arrow _ _ => false
  | .tensor _ element => Ground element
  | .list element => Ground element
  | .thunk _ _ => false

/-- Read a dialect value as a lambda-Ch value, where one exists. A tensor
commutes with the failure because its index set is finite; an arrow does not,
which is why `Value` differs from `Ty.denote` there in the first place. -/
def decode : (ty : Ty) → Value ty → Option (ty.denote Finite.base)
  | .unit, value => some value
  | .bool, value => some value
  | .atom, value => some value
  | .nat, value => some value
  | .real, value => some value
  | .nnreal, value => some value
  | .positive, value => some value
  | .unitInterval, value => some value
  | .index _, value => some value
  | .product left right, value =>
      (decode left value.1).bind fun first =>
        (decode right value.2).map fun second => (first, second)
  | .sum left right, value =>
      match value with
      | .inl value => (decode left value).map Sum.inl
      | .inr value => (decode right value).map Sum.inr
  | .arrow _ _, _ => none
  | .tensor shape element, value =>
      Shape.product (fun result => some result) Option.bind shape fun index =>
        decode element (value index)
  | .list element, values => values.mapM (decode element)
  | .thunk _ _, value => value.elim

/-! ### Decision trees over the unit interval

A uniform draw has no finite measure, so a value that depends on one is not a
value here but a tree: the draw's range is split at the thresholds it is
compared against, and each leaf is a value that holds on one subinterval.
`integrate` turns such a tree into the table of its leaves, weighted by width,
and it refines intervals exactly as `uniformValueTable?` does, including
answering the empty table on an empty interval and refusing an order it cannot
decide. -/

/-- A value that depends on one uniform draw only through comparisons against
stored thresholds. -/
inductive Step (α : Type) where
  | leaf (value : α)
  | branch (threshold : Finite.Term) (below above : Step α)

namespace Step

def map {α β : Type} (transform : α → β) : Step α → Step β
  | .leaf value => .leaf (transform value)
  | .branch threshold below above =>
      .branch threshold (map transform below) (map transform above)

/-- Replace every leaf, keeping the splits of both trees. -/
def bind {α β : Type} : Step α → (α → Step β) → Step β
  | .leaf value, continuation => continuation value
  | .branch threshold below above, continuation =>
      .branch threshold (bind below continuation) (bind above continuation)

/-- Replace every leaf, or fail. -/
def mapM {α β : Type} (transform : α → Option β) : Step α → Option (Step β)
  | .leaf value => (transform value).map .leaf
  | .branch threshold below above =>
      (mapM transform below).bind fun first =>
        (mapM transform above).map fun second => .branch threshold first second

end Step

/-- The table of a tree's leaves over a band of the unit interval, weighted by
width. The clause structure is `uniformValueTable?`'s: an empty band carries
no mass, a split refines `[lower, upper]` to `[lower, min upper threshold]`
below and `[max lower threshold, upper]` above, and a band or a threshold
whose order the terms do not decide refuses. -/
def integrate {α : Type} (lower upper : Finite.Term) : Step α → Option (Finite.Table α)
  | .leaf value =>
      match empty : Finite.Term.le? upper lower with
      | some true => some 0
      | some false => some ⟨[(value, Finite.bandWidth lower upper empty)]⟩
      | none => none
  | .branch threshold below above => do
      if ← Finite.Term.le? upper lower then
        return 0
      let first ← integrate lower (← Finite.Term.min? upper threshold) below
      let second ← integrate (← Finite.Term.max? lower threshold) upper above
      return first + second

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


/-! ### Attributes

The IR keeps a rational literal as the two integers it is, and `emit` writes it
that way. Only the writer's container rounds it, to a double. Reading one back
is the inverse of `RePPL.Choir.rational`, and it refuses a denominator of
zero. -/

namespace Attr

def int? : Attr → Option Int
  | .int value => some value
  | _ => none

def bool? : Attr → Option Bool
  | .bool value => some value
  | _ => none

def string? : Attr → Option String
  | .string value => some value
  | _ => none

end Attr

/-- The attribute of a name, if the operation carries one. -/
def attribute? (attributes : List (String × Attr)) (name : String) : Option Attr :=
  (attributes.find? fun pair => pair.1 == name).map Prod.snd

/-- The rational an operation's `num` and `den` attributes spell. -/
def rational? (attributes : List (String × Attr)) : Option Rat := do
  let numerator ← (← attribute? attributes "num").int?
  let denominator ← (← attribute? attributes "den").int?
  if 0 < denominator then
    some (mkRat numerator denominator.toNat)
  else
    none

/-- Read a store entry at an expected type. -/
def Entry.read (entry : Entry) (ty : Ty) : Option (Value ty) :=
  if same : entry.ty = ty then some (same ▸ entry.value) else none

/-- Read an index from one natural per axis, or refuse. A coordinate at or past
its extent is refused, so an index the store holds names an entry. -/
def readIndex (store : Store) : List Nat → (shape : Shape) → Option (Shape.Index shape)
  | [], [] => some ()
  | level :: levels, extent :: rest =>
      (store.read level .nat).bind fun (coordinate : Nat) =>
        if below : coordinate < extent then
          (readIndex store levels rest).map fun tail => (⟨coordinate, below⟩, tail)
        else
          none
  | _, _ => none

/-- The rational an array of a numerator and a positive denominator spells,
the form a tensor literal's rational entry takes. -/
def Attr.rational? : Attr → Option Rat
  | .array [.int numerator, .int denominator] =>
      if 0 < denominator then some (mkRat numerator denominator.toNat) else none
  | _ => none

/-- An index's coordinates, with cardinality and each extent checked. -/
def readCoordinates : (shape : Shape) → List Attr → Option (Shape.Index shape)
  | [], [] => some ()
  | extent :: rest, .int coordinate :: tail =>
      if 0 ≤ coordinate then
        if below : coordinate.toNat < extent then
          (readCoordinates rest tail).map fun rest => (⟨coordinate.toNat, below⟩, rest)
        else none
      else none
  | _, _ => none

/-- Read finite axes through a typed leaf reader. Every row is validated,
including zero-lane entries; rank zero reads its leaf directly. -/
def readTensorWith {α : Type} (read : Attr → Option α) :
    (shape : Shape) → Attr → Option (Shape.Index shape → α)
  | [], attr => (read attr).map fun value _ => value
  | extent :: rest, .array items =>
      if length : items.length = extent then
        let rows : Fin extent → Option (Shape.Index rest → α) := fun coordinate =>
          readTensorWith read rest (items[coordinate.val]'(length ▸ coordinate.isLt))
        if every : ∀ coordinate, (rows coordinate).isSome then
          some fun index => (rows index.1).get (every index.1) index.2
        else none
      else none
  | _ :: _, _ => none

/-- Read a tensor entry at its declared recursive type. -/
def readScalar : (ty : Ty) → Attr → Option (Value ty)
  | .bool, attr => attr.bool?
  | .nat, attr => attr.int?.bind fun value => if 0 ≤ value then some value.toNat else none
  | .real, attr => attr.rational?.map Finite.base.realLiteral
  | .nnreal, attr =>
      attr.rational?.bind fun value =>
        if nonnegative : 0 ≤ value then
          some (Finite.base.nnrealLiteral (NNRat.ofRat value nonnegative))
        else
          none
  | .positive, attr =>
      attr.rational?.bind fun value =>
        if positive : 0 < value then some (Finite.base.positiveLiteral ⟨value, positive⟩) else none
  | .unitInterval, attr =>
      attr.rational?.bind fun value =>
        if nonnegative : 0 ≤ value then
          if atMostOne : value ≤ 1 then
            some (Finite.base.intervalLiteral ⟨NNRat.ofRat value nonnegative, atMostOne⟩)
          else
            none
        else
          none
  | .index shape, .array items => readCoordinates shape items
  | .product left right, .array [first, second] =>
      (readScalar left first).bind fun a => (readScalar right second).map fun b => (a, b)
  | .tensor shape element, attr => readTensorWith (readScalar element) shape attr
  | _, _ => none

/-- Read tensor axes, then the declared element type. -/
def readTensor (element : Ty) :
    (shape : Shape) → Attr → Option (Shape.Index shape → Value element) :=
  readTensorWith (readScalar element)

/-! ### Sizes

`Op.size` and `Region.size` are the mirror's own structural measure. The
evaluator recurses over operations, over their regions, and over the bodies of
those regions, so it needs the three equations that relate them. -/

theorem Op.size_eq (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) (regions : List Region) :
    (Op.mk mnemonic operands result attributes regions).size = 1 + Region.sizes regions :=
  rfl

theorem Region.size_eq (region : Region) : region.size = 1 + Op.sizes region.body := by
  cases region
  rfl

theorem Region.sizes_cons (region : Region) (rest : List Region) :
    Region.sizes (region :: rest) = region.size + Region.sizes rest :=
  rfl

theorem Op.sizes_cons (op : Op) (rest : List Op) :
    Op.sizes (op :: rest) = op.size + Op.sizes rest :=
  rfl

theorem Op.size_positive (op : Op) : 0 < op.size := by
  cases op
  simp only [Op.size]
  omega

/-- Reduce a stored tensor over the carrier its result type names. The
operand's entry has to be a tensor over that carrier; the term base reduces it
in the order every interpretation uses. -/
def reduceEntry (op : Reduction) : Option Entry → Ty → Option Entry
  | some ⟨.tensor _ .real, table⟩, .real => some ⟨.real, Finite.base.realReduce op table⟩
  | some ⟨.tensor _ .nnreal, table⟩, .nnreal =>
      some ⟨.nnreal, Finite.base.nnrealReduce op table⟩
  | _, _ => none

/-! ### The deterministic layer

Every operation of the value fragment extends the store with one value. A
region under `church.lam` or `church.tabulate` is the body of a function of its
block argument, so it is evaluated once per argument. A tensor's index set is
finite, so `Shape.product` in the `Option` effect turns one failure per index
into one failure; an arrow's is not, which is why `Value` is partial there. -/

-- With the trigonometric rows, the match over every operation row compiles in
-- more than twice the default budget.
set_option maxHeartbeats 600000 in
mutual

/-- Checked arithmetic retains the source operation's exact natural arithmetic. -/
def evalIndexArith (store : Store) (op : IndexArith) (left right : Nat)
    (result : Ty) : Option Entry :=
  (store left).bind fun first =>
    (store right).bind fun second =>
      match first, second with
      | ⟨.index [n], a⟩, ⟨.index [_], b⟩ =>
          if same : Checked n = result then some ⟨result, same ▸ op.eval a b⟩ else none
      | _, _ => none

/-- One value operation, at the level it takes. Code operations have no value
and answer `none` here. -/
def evalOp (store : Store) (next : Nat) : Op → Option Entry
  | .mk .unit [] .unit _ [] => some ⟨.unit, ()⟩
  | .mk .boolean [] .bool attributes [] =>
      ((attribute? attributes "value").bind Attr.bool?).map fun value => ⟨.bool, value⟩
  | .mk .atom [] .atom attributes [] =>
      ((attribute? attributes "value").bind Attr.string?).map fun value => ⟨.atom, value⟩
  | .mk .natural [] .nat attributes [] =>
      ((attribute? attributes "value").bind Attr.int?).bind fun value =>
        if 0 ≤ value then some ⟨.nat, value.toNat⟩ else none
  | .mk .real [] .real attributes [] =>
      (rational? attributes).map fun value => ⟨.real, Finite.base.realLiteral value⟩
  | .mk .nonnegative [] .nnreal attributes [] =>
      (rational? attributes).bind fun value =>
        if nonnegative : 0 ≤ value then
          some ⟨.nnreal, Finite.base.nnrealLiteral (NNRat.ofRat value nonnegative)⟩
        else
          none
  | .mk .positive [] .positive attributes [] =>
      (rational? attributes).bind fun value =>
        if positive : 0 < value then
          some ⟨.positive, Finite.base.positiveLiteral ⟨value, positive⟩⟩
        else
          none
  | .mk .interval [] .unitInterval attributes [] =>
      (rational? attributes).bind fun value =>
        if nonnegative : 0 ≤ value then
          if atMostOne : value ≤ 1 then
            some ⟨.unitInterval,
              Finite.base.intervalLiteral ⟨NNRat.ofRat value nonnegative, atMostOne⟩⟩
          else
            none
        else
          none
  | .mk .atomEq [left, right] .bool _ [] =>
      (store.read left .atom).bind fun first =>
        (store.read right .atom).map fun second =>
          ⟨.bool, (String.decEq first second).decide⟩
  | .mk .indexEq [left, right] .bool _ [] =>
      (store left).bind fun entry =>
        match entry with
        | ⟨.index shape, first⟩ =>
            (store.read right (.index shape)).map fun second =>
              ⟨.bool, Shape.indexEqual shape first second⟩
        | ⟨.nat, first⟩ =>
            (store.read right .nat).map fun second => ⟨.bool, Nat.beq first second⟩
        | _ => none
  | .mk .natAdd [left, right] .nat _ [] =>
      (store.read left .nat).bind fun first =>
        (store.read right .nat).map fun second => ⟨.nat, Nat.add first second⟩
  | .mk .natSub [left, right] .nat _ [] =>
      (store.read left .nat).bind fun first =>
        (store.read right .nat).map fun second => ⟨.nat, Nat.sub first second⟩
  | .mk .natLt [left, right] .bool _ [] =>
      (store.read left .nat).bind fun first =>
        (store.read right .nat).map fun second => ⟨.bool, Nat.blt first second⟩
  | .mk .indexAdd [left, right] result _ [] =>
      evalIndexArith store .add left right result
  | .mk .indexSub [left, right] result _ [] =>
      evalIndexArith store .sub left right result
  | .mk .index operands (.index shape) _ [] =>
      (readIndex store operands shape).map fun value => ⟨.index shape, value⟩
  | .mk .tensor [] (.tensor shape element) attributes [] =>
      ((attribute? attributes "entries").bind (readTensor element shape)).map fun table =>
        ⟨.tensor shape element, table⟩
  | .mk .intervalLt [left, right] .bool _ [] =>
      (store.read left .unitInterval).bind fun first =>
        (store.read right .unitInterval).map fun second =>
          ⟨.bool, Finite.base.intervalLt first second⟩
  | .mk .realAdd [left, right] .real _ [] =>
      (store.read left .real).bind fun first =>
        (store.read right .real).map fun second =>
          ⟨.real, Finite.base.realAdd first second⟩
  | .mk .realMul [left, right] .real _ [] =>
      (store.read left .real).bind fun first =>
        (store.read right .real).map fun second =>
          ⟨.real, Finite.base.realMul first second⟩
  | .mk .realSub [left, right] .real _ [] =>
      (store.read left .real).bind fun first =>
        (store.read right .real).map fun second =>
          ⟨.real, Finite.base.realSub first second⟩
  -- A real over a positive lowers to `real_div` too, so the divisor is read as a
  -- real, or else as a positive.
  | .mk .realDiv [left, right] .real _ [] =>
      (store.read left .real).bind fun first =>
        ((store.read right .real).map fun second =>
          ⟨.real, Finite.base.realDiv first second⟩) <|>
        ((store.read right .positive).map fun second =>
          ⟨.real, Finite.base.realDivPositive first second⟩)
  -- A positive plus a nonnegative lowers to `real_add` too, so the addend is
  -- read as a positive, or else as a nonnegative.
  | .mk .realAdd [left, right] .positive _ [] =>
      (store.read left .positive).bind fun first =>
        ((store.read right .positive).map fun second =>
          ⟨.positive, Finite.base.positiveAdd first second⟩) <|>
        ((store.read right .nnreal).map fun second =>
          ⟨.positive, Finite.base.positiveAddNNReal first second⟩)
  | .mk .realMul [left, right] .positive _ [] =>
      (store.read left .positive).bind fun first =>
        (store.read right .positive).map fun second =>
          ⟨.positive, Finite.base.positiveMul first second⟩
  | .mk .realDiv [left, right] .positive _ [] =>
      (store.read left .positive).bind fun first =>
        (store.read right .positive).map fun second =>
          ⟨.positive, Finite.base.positiveDiv first second⟩
  | .mk .natToReal [child] .real _ [] =>
      (store.read child .nat).map fun value => ⟨.real, Finite.base.natToReal value⟩
  | .mk .natFloor [child] .nat _ [] =>
      (store.read child .real).map fun value => ⟨.nat, Finite.base.natFloor value⟩
  | .mk .intervalToReal [child] .real _ [] =>
      (store.read child .unitInterval).map fun value => ⟨.real, Finite.base.intervalToReal value⟩
  | .mk .intervalToNNReal [child] .nnreal _ [] =>
      (store.read child .unitInterval).map fun value =>
        ⟨.nnreal, Finite.base.intervalToNNReal value⟩
  | .mk .toNNReal [child] .nnreal _ [] =>
      (store.read child .real).map fun value => ⟨.nnreal, Finite.base.toNNReal value⟩
  | .mk .nnrealToReal [child] .real _ [] =>
      (store.read child .nnreal).map fun value => ⟨.real, Finite.base.nnrealToReal value⟩
  | .mk .positiveToReal [child] .real _ [] =>
      (store.read child .positive).map fun value => ⟨.real, Finite.base.positiveToReal value⟩
  | .mk .positiveToNNReal [child] .nnreal _ [] =>
      (store.read child .positive).map fun value =>
        ⟨.nnreal, Finite.base.positiveToNNReal value⟩
  | .mk .realNeg [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.realNeg value⟩
  | .mk .toPositive [child] (.sum .unit .positive) _ [] =>
      (store.read child .real).map fun value =>
        ⟨.sum .unit .positive, Finite.base.toPositive value⟩
  | .mk .realSqrt [child] .positive _ [] =>
      (store.read child .positive).map fun value =>
        ⟨.positive, Finite.base.positiveSqrt value⟩
  | .mk .realExp [child] .positive _ [] =>
      (store.read child .real).map fun value => ⟨.positive, Finite.base.expPositive value⟩
  -- A logarithm of a positive and a library logarithm of a real both lower to
  -- `real_log` at a real result, so the operand is read as a positive, or else
  -- as a real.
  | .mk .realLog [child] .real _ [] =>
      ((store.read child .positive).map fun value =>
        ⟨.real, Finite.base.logPositive value⟩) <|>
      ((store.read child .real).map fun value =>
        ⟨.real, Finite.RealFunction.term .log value⟩)
  | .mk .realLgamma [child] .real _ [] =>
      (store.read child .positive).map fun value => ⟨.real, Finite.base.lgamma value⟩
  | .mk .realLog1p [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.log1p value⟩
  | .mk .realSin [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.sin value⟩
  | .mk .realCos [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.cos value⟩
  | .mk .realAtan [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.atan value⟩
  | .mk .realNormalCdf [child] .unitInterval _ [] =>
      (store.read child .real).map fun value => ⟨.unitInterval, Finite.base.normalCdf value⟩
  | .mk .realLogNormalCdf [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.base.logNormalCdf value⟩
  -- `real_pi` is the constant function. Native conversion ignores its operand,
  -- and so does this row.
  | .mk .realPi [_] .positive _ [] => some ⟨.positive, Finite.base.positivePi⟩
  -- The library calls at a real result: `Code.realFn` returns the term its
  -- function names.
  | .mk .realSqrt [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.RealFunction.term .sqrt value⟩
  | .mk .realExp [child] .real _ [] =>
      (store.read child .real).map fun value => ⟨.real, Finite.RealFunction.term .exp value⟩
  | .mk .realPi [_] .real _ [] => some ⟨.real, Finite.RealFunction.term .pi (.rat 0)⟩
  | .mk .realLt [left, right] .bool _ [] =>
      (store.read left .real).bind fun first =>
        (store.read right .real).map fun second =>
          ⟨.bool, Finite.base.realLt first second⟩
  | .mk .nnrealAdd [left, right] .nnreal _ [] =>
      (store.read left .nnreal).bind fun first =>
        (store.read right .nnreal).map fun second =>
          ⟨.nnreal, Finite.base.nnrealAdd first second⟩
  | .mk .nnrealMul [left, right] .nnreal _ [] =>
      (store.read left .nnreal).bind fun first =>
        (store.read right .nnreal).map fun second =>
          ⟨.nnreal, Finite.base.nnrealMul first second⟩
  | .mk .reduceSum [tensor] result _ [] => reduceEntry .sum (store tensor) result
  | .mk .reduceMax [tensor] result _ [] => reduceEntry .max (store tensor) result
  | .mk .reduceMin [tensor] result _ [] => reduceEntry .min (store tensor) result
  | .mk .reduceProd [tensor] result _ [] => reduceEntry .prod (store tensor) result
  | .mk .pair [first, second] (.product left right) _ [] =>
      (store.read first left).bind fun head =>
        (store.read second right).map fun tail => ⟨.product left right, (head, tail)⟩
  | .mk .first [child] result _ [] =>
      (store child).bind fun entry =>
        match entry with
        | ⟨.product left _, value⟩ =>
            if same : left = result then some ⟨result, same ▸ value.1⟩ else none
        | _ => none
  | .mk .second [child] result _ [] =>
      (store child).bind fun entry =>
        match entry with
        | ⟨.product _ right, value⟩ =>
            if same : right = result then some ⟨result, same ▸ value.2⟩ else none
        | _ => none
  | .mk .inl [child] (.sum left right) _ [] =>
      (store.read child left).map fun value =>
        ⟨.sum left right, Sum.inl value⟩
  | .mk .inr [child] (.sum left right) _ [] =>
      (store.read child right).map fun value =>
        ⟨.sum left right, Sum.inr value⟩
  | .mk .listNil [] (.list element) _ [] => some ⟨.list element, []⟩
  | .mk .listCons [head, tail] (.list element) _ [] =>
      (store.read head element).bind fun first =>
        (store.read tail (.list element)).map fun rest => ⟨.list element, first :: rest⟩
  | .mk .listView [child] (.sum .unit (.product element (.list other))) _ [] =>
      if same : element = other then
        (store.read child (.list element)).map fun values =>
          ⟨.sum .unit (.product element (.list other)), match values with
            | [] => .inl ()
            | head :: tail => .inr (head, same ▸ tail)⟩
      else none
  | .mk .listFold [step, initial, values] result _ [] =>
      (store values).bind fun entry => match entry with
      | ⟨.list element, list⟩ => do
          let function ← store.read step (.arrow element (.arrow result result))
          let start ← store.read initial result
          let answer ← list.foldrM (fun head rest => do let next ← function head; next rest) start
          pure ⟨result, answer⟩
      | _ => none
  | .mk .select [condition, onTrue, onFalse] result _ [] =>
      (store.read condition .bool).bind fun flag =>
        (store.read (match flag with | true => onTrue | false => onFalse) result).map
          fun value => ⟨result, value⟩
  | .mk .ret [value] result _ [] =>
      (store.read value result).map fun read => ⟨result, read⟩
  | .mk .app [function, argument] result _ [] =>
      (store function).bind fun entry =>
        match entry with
        | ⟨.arrow domain codomain, apply⟩ =>
            if same : codomain = result then
              (store.read argument domain).bind fun value =>
                (apply value).map fun answer => ⟨result, same ▸ answer⟩
            else
              none
        | _ => none
  | .mk .tensorIndex [tensor, index] result _ [] =>
      (store tensor).bind fun entry =>
        match entry with
        | ⟨.tensor shape element, table⟩ =>
            if same : element = result then
              (store.read index (.index shape)).map fun coordinate =>
                ⟨result, same ▸ table coordinate⟩
            else
              none
        | _ => none
  | .mk .lam [] (.arrow argument result) _ [region] =>
      if region.argument = some argument then
        some ⟨.arrow argument result, fun value =>
          (evalRegion store (next + 1) region ⟨argument, value⟩).bind fun entry =>
            entry.read result⟩
      else
        none
  | .mk .tabulate [] (.tensor shape element) _ [region] =>
      if region.argument = some (.index shape) then
        (Shape.product (fun result => some result) Option.bind shape fun index =>
            (evalRegion store (next + 1) region ⟨.index shape, index⟩).bind fun entry =>
              entry.read element).map
          fun table => ⟨.tensor shape element, table⟩
      else
        none
  | .mk .valueCase [scrutinee] result _ [onLeft, onRight] =>
      match onLeft.argument, onRight.argument with
      | some left, some right =>
          (store.read scrutinee (.sum left right)).bind fun value =>
            match value with
            | .inl value =>
                (evalRegion store (next + 1) onLeft ⟨left, value⟩).bind fun entry =>
                  (entry.read result).map fun read => ⟨result, read⟩
            | .inr value =>
                (evalRegion store (next + 1 + onLeft.levels) onRight ⟨right, value⟩).bind
                  fun entry => (entry.read result).map fun read => ⟨result, read⟩
      | _, _ => none
  | _ => none
termination_by op => 2 * op.size
decreasing_by
  all_goals
    simp only [Op.size_eq, Region.sizes] at *
    omega

/-- A list of value operations, each at the level it takes. -/
def evalOps (store : Store) (next : Nat) : List Op → Option Store
  | [] => some store
  | op :: rest =>
      (evalOp store next op).bind fun entry =>
        evalOps (store.set next entry) (next + op.levels) rest
termination_by ops => 2 * Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Op.sizes_cons] at *
    have positive := Op.size_positive op
    omega

/-- A region as the value it yields at one block argument. The argument takes
the region's first level and the body follows it. -/
def evalRegion (store : Store) (next : Nat) (region : Region)
    (argument : Entry) : Option Entry :=
  (evalOps (store.set next argument) (next + 1) region.body).bind fun final =>
    final region.result
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Region.size_eq] at *
    omega

end

/-- An operation unmatched by every value row has no deterministic answer. -/
abbrev evalOp_unmatched := evalOp.eq_73

-- Unfolding `evalOp` first realizes its equations, at the same cost as its
-- match. This lemma realizes them here, so later proofs that unfold it do not.
set_option maxHeartbeats 400000 in
/-- The unit operation stores the unit. -/
theorem evalOp_unit (store : Store) (next : Nat) (attributes : List (String × Attr)) :
    evalOp store next (.mk .unit [] .unit attributes []) = some ⟨.unit, ()⟩ := by
  simp only [evalOp]

set_option maxHeartbeats 400000 in
/-- The index operation stores the index its operands spell. -/
theorem evalOp_index (store : Store) (next : Nat) (operands : List Nat) (shape : Shape)
    (attributes : List (String × Attr)) :
    evalOp store next (.mk .index operands (.index shape) attributes []) =
      (readIndex store operands shape).map fun value => ⟨.index shape, value⟩ := by
  simp only [evalOp]
  rfl

set_option maxHeartbeats 400000 in
/-- The tensor operation stores the tensor its entries spell. -/
theorem evalOp_tensor (store : Store) (next : Nat) (shape : Shape) (element : Ty)
    (attributes : List (String × Attr)) :
    evalOp store next (.mk .tensor [] (.tensor shape element) attributes []) =
      ((attribute? attributes "entries").bind (readTensor element shape)).map fun table =>
        ⟨.tensor shape element, table⟩ := by
  simp only [evalOp]
  rfl

set_option maxHeartbeats 400000 in
/-- The natural operation stores the natural its attribute spells. -/
theorem evalOp_natural (store : Store) (next value : Nat) :
    evalOp store next (.mk .natural [] .nat [("value", .int (value : Int))] []) =
      some ⟨.nat, value⟩ := by
  simp only [evalOp, attribute?]
  rfl

/-! ### The draw

A uniform draw has no finite measure, so `church.uniform` cannot extend the
store with a value. What it does instead is split the interval it ranges over.
Between a `church.uniform` and the `church.ret` that closes its grade boundary,
the store is a decision tree: each operation runs at every leaf, and the one
operation that can read the draw is a comparison against a stored threshold,
which splits the leaf in two. The draw's level is never defined in any leaf, so every
other reader of it fails by ordinary store lookup and needs no special clause.
-/

/-- One operation under a live draw. A comparison of the draw against a stored
threshold splits; everything else is the deterministic clause, lifted to a
leaf. -/
def symOp (draw : Nat) (store : Store) (next : Nat) : Op → Option (Step Store)
  | .mk .intervalLt [left, right] .bool attributes [] =>
      if left = draw then
        (store.read right .unitInterval).map fun threshold =>
          .branch threshold.val
            (.leaf (store.set next ⟨.bool, true⟩))
            (.leaf (store.set next ⟨.bool, false⟩))
      else
        (evalOp store next (.mk .intervalLt [left, right] .bool attributes [])).map
          fun entry => .leaf (store.set next entry)
  | op => (evalOp store next op).map fun entry => .leaf (store.set next entry)

/-- Replace every leaf of a tree by a tree, or fail. -/
def Step.bindM {α β : Type} (tree : Step α) (continuation : α → Option (Step β)) :
    Option (Step β) :=
  (tree.mapM continuation).map fun nested => nested.bind fun inner => inner

/-- A run of operations under a live draw. -/
def symOps (draw : Nat) : Nat → List Op → Step Store → Option (Step Store)
  | _, [], tree => some tree
  | next, op :: rest, tree =>
      (tree.bindM fun store => symOp draw store next op).bind fun grown =>
        symOps draw (next + op.levels) rest grown

/-- Where a draw's grade boundary is: the operations before the first
`church.ret`, that operation, and the operations after it. -/
def splitRet : List Op → Option (List Op × Op × List Op)
  | [] => none
  | op :: rest =>
      match op.mnemonic with
      | .ret => some ([], op, rest)
      | _ =>
          match splitRet rest with
          | none => none
          | some (before, terminator, after) => some (op :: before, terminator, after)

theorem splitRet_sizes : ∀ (ops : List Op) {before : List Op} {terminator : Op}
    {after : List Op}, splitRet ops = some (before, terminator, after) →
    Op.sizes after < Op.sizes ops := by
  intro ops
  induction ops with
  | nil => intro before terminator after found; simp [splitRet] at found
  | cons op rest induction =>
      intro before terminator after found
      have positive := Op.size_positive op
      simp only [splitRet] at found
      split at found
      · simp only [Option.some.injEq, Prod.mk.injEq] at found
        have tail : rest = after := found.2.2
        subst tail
        simp only [Op.sizes_cons]
        omega
      · split at found
        · simp at found
        · rename_i innerBefore innerTerminator innerAfter recursed
          simp only [Option.some.injEq, Prod.mk.injEq] at found
          have tail : innerAfter = after := found.2.2
          subst tail
          have smaller := induction recursed
          simp only [Op.sizes_cons]
          omega

/-! ### The guarded loop

A `church.loop` runs its attempt region at most `bound` times. Every attempt
starts from the store the loop starts from, so the attempts are independent
draws of one measure over outcomes, and the loop's meaning is the accepted part
of `bound` of them: an attempt that rejects gives way to the next, an attempt
that accepts ends the loop with its payload, and the mass of `bound`
rejections in a row is not there at all. The loop's meaning is a
sub-probability, and the mass it lacks is the probability that every attempt
rejected. That is `Finite.Table.acceptedWithin`, the same function the term
table of `Code.retry` is read through (`Finite.Table.integral_retryWithin`), so
a statement relating the two is one about the attempt alone. -/

/-- The attempt budget a `church.loop` carries: its one attribute. -/
def boundOf : List (String × Attr) → Option Nat
  | [("bound", .int value)] => if 0 ≤ value then some value.toNat else none
  | _ => none

/-! ### The categorical draw

`church.categorical` has a finite measure, so unlike the uniform it extends the
store with a value at every lane of its law, as `church.vmap` does at every
table. Its law is the term evaluator's, `Finite.categoricalTable?`, which is
`laneDraw` over the term carrier: lane `i` at weight `w_i / W` at a total `W`
decided positive, every lane at `1 / count` at a total decided zero, and no law
at a total whose sign the terms do not decide. -/

/-- A forward fold of a measure-valued step over a list: the step at the
first element from `state`, then the rest from each state it reaches. This is
`church.list_iterate`'s law, the ordered kernel of the step. -/
def iterateTable? {element state : Type} (step : element → state → Option (Finite.Table state)) :
    List element → state → Option (Finite.Table state)
  | [], current => some (Finite.Table.dirac current)
  | head :: tail, current =>
      (step head current).bind fun table => Finite.bindTable? table (iterateTable? step tail)

/-! ### The measure layer

A code operation is measure valued. `church.ret` is the identity on values at a
grade boundary and stays in the deterministic layer; `church.case` selects a
region; `church.categorical` binds `Finite.categoricalTable?` at its weights;
`church.vmap` is the independent product of its region over the shape, in the
same `Shape.product` fold the finite output graph uses; and
`church.uniform` integrates the tree its grade boundary closes; `church.loop`
is the accepted part of `bound` attempts of its region. Sequencing is
the block itself, which is why the mirror has no `bind` operation and this
layer has no clause for one. -/

mutual

/-- A block of operations, as the measure over stores it produces. -/
def runOps (store : Store) (next : Nat) : List Op → Option (Finite.Table Store)
  | [] => some (Finite.Table.dirac store)
  | .mk .uniform [] .unitInterval _ [] :: rest =>
      match separated : splitRet rest with
      | none => none
      | some (before, terminator, after) =>
          let boundary := next + 1 + Op.levelsOf before
          ((symOps next (next + 1) before (.leaf store)).bind fun tree =>
              tree.mapM fun final =>
                (evalOp final boundary terminator).map fun entry => final.set boundary entry).bind
            fun tree =>
              (integrate (.rat 0) (.rat 1) tree).bind fun table =>
                Finite.bindTable? table fun final => runOps final (boundary + 1) after
  | .mk .categorical [weights] (.index [count]) _ [] :: rest =>
      (store.read weights (.tensor [count] .nnreal)).bind fun table =>
        (Finite.categoricalTable? count table).bind fun law =>
          Finite.bindTable? law fun lane =>
            runOps (store.set next ⟨.index [count], lane⟩) (next + 1) rest
  | .mk .codeCase [scrutinee] result _ [onLeft, onRight] :: rest =>
      match (onLeft.argument, onRight.argument) with
      | (some left, some right) =>
          (store.read scrutinee (.sum left right)).bind fun value =>
            (match value with
              | .inl value => runRegion store (next + 1) onLeft ⟨left, value⟩ result
              | .inr value =>
                  runRegion store (next + 1 + onLeft.levels) onRight ⟨right, value⟩ result).bind
            fun measure =>
              Finite.bindTable? measure fun answer =>
                runOps (store.set next ⟨result, answer⟩)
                  (next + (1 + onLeft.levels + onRight.levels)) rest
      | _ => none
  | .mk .vmap [values] (.tensor shape element) _ [region] :: rest =>
      match region.argument with
      | none => none
      | some argument =>
          (store.read values (.tensor shape argument)).bind fun table =>
            (Shape.product Finite.tableReturn Finite.tableBind shape fun index =>
                runRegion store (next + 1) region ⟨argument, table index⟩ element).bind
              fun measure =>
                Finite.bindTable? measure fun answer =>
                  runOps (store.set next ⟨.tensor shape element, answer⟩)
                    (next + (1 + region.levels)) rest
  | .mk .loop [] result attributes [.mk none body yielded] :: rest =>
      match boundOf attributes with
      | none => none
      | some bound =>
          (runOps store (next + 1) body).bind fun measure =>
            (Finite.bindTable? measure fun final =>
                (final.read yielded (.sum .unit result)).map Finite.Table.dirac).bind
              fun outcomes =>
                Finite.bindTable? (Finite.Table.acceptedWithin outcomes bound) fun answer =>
                  runOps (store.set next ⟨result, answer⟩) (next + (1 + Op.levelsOf body)) rest
  | .mk .listIterate [initial, values] result _ [region] :: rest =>
      match region.argument with
      | some (.product element state) =>
          if same : state = result then
            (store.read values (.list element)).bind fun list =>
              (store.read initial result).bind fun start =>
                (iterateTable? (fun head current =>
                    runRegion store (next + 1) region ⟨.product element state, (head, same ▸ current)⟩ result)
                  list start).bind fun measure =>
                  Finite.bindTable? measure fun answer =>
                    runOps (store.set next ⟨result, answer⟩) (next + (1 + region.levels)) rest
          else none
      | _ => none
  | op :: rest =>
      (evalOp store next op).bind fun entry =>
        runOps (store.set next entry) (next + op.levels) rest
termination_by ops => 2 * Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Op.sizes_cons, Op.size_eq, Region.sizes] at *
    first
      | (have smaller := splitRet_sizes rest separated; omega)
      | omega
      | (simp only [Region.size_eq, Region.body] at *; omega)
      | (have positive := Op.size_positive op; omega)

/-- A code region, as the measure over the value it yields at one block
argument. -/
def runRegion (store : Store) (next : Nat) (region : Region) (argument : Entry)
    (result : Ty) : Option (Finite.Table (Value result)) :=
  (runOps (store.set next argument) (next + 1) region.body).bind fun measure =>
    Finite.bindTable? measure fun final =>
      (final.read region.result result).map Finite.Table.dirac
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Region.size_eq] at *
    omega

end

/-! ### A module

A closed entry region takes no block argument and its body starts at level one:
Choir gives an operation its own value id before it enters that operation's
regions, and the writer wraps the entry region in a `church.program` operation,
which takes level zero. An open entry takes one argument at level one. The observation type is a parameter rather than
`module.result`, so that a statement about a module's meaning carries no
dependent rewrite. -/

def runModule (result : Ty) (module : Module) : Option (Finite.Table (Value result)) :=
  match module.entry.argument with
  | some _ => none
  | none =>
      (runOps Store.empty 1 module.entry.body).bind fun measure =>
        Finite.bindTable? measure fun final =>
          (final.read module.entry.result result).map Finite.Table.dirac

/-- An open module, run at one argument. The entry region's block argument takes
level one and its body starts at level two, exactly as `runRegion` runs any
region with an argument; a closed module has no argument to take. -/
def runModuleAt (result : Ty) (module : Module) (argument : Entry) :
    Option (Finite.Table (Value result)) :=
  match module.entry.argument with
  | none => none
  | some _ => runRegion Store.empty 1 module.entry argument result

end RePPL.Choir
