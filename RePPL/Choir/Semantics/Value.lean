module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Semantics.Draw.Step.Core
public import RePPL.Choir.Semantics.Data
public import RePPL.Choir.Semantics.DataChain
import RePPL.Choir.Semantics.Decode
public import RePPL.Choir.Dialect.Read
import RePPL.Choir.Semantics.Ground
public import RePPL.Meta.RuntimeOnly
public meta import RePPL.Meta.RuntimeOnly
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Syntax.List.Schema
public import Probability.Tree.Map
public import RePPL.Ch.Exact.Table.Algebra
public import RePPL.Ch.Exact.Check
public import RePPL.Ch.Exact.Table.StateLoop
import RePPL.Choir.Semantics.EvalAttr
meta import RePPL.Choir.Semantics.EvalAttr
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! A semantics of the `church` dialect, on arbitrary modules.

`RePPL/Choir/Dialect.lean` says what a module is and `RePPL/Choir/Lower.lean`
says which modules a phrase produces. Neither says what a module means. This
module says it, for every `Module` value and not only for the image of `lower`,
so that `lower_sound` compares two independently defined things.

The shape of the answer is fixed by three facts about the mirror.

* An operation carries no result level. Choir numbers values globally and an
  operation takes the next free level, so the evaluator threads the same
  counter `emitUnchecked` threads: an operation takes `next`, its regions follow from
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
evaluated in a decision tree whose only splits are `church.real_lt` against
a stored threshold, and that tree is integrated over the unit interval by the
same interval refinement the term evaluator uses. Any other consumer of a draw
leaves the dialect's domain, exactly as it leaves the graph's.
-/

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Value

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type
open Probability.Discrete
/-! ### The relation to lambda-Ch's carrier

Both carriers are read by the same evaluator only at an arrow, where one is
total and the other is not. The relation is therefore equality at every other
type, built structurally, and the arrow clause is the Kripke-style one: related
arguments go to related results, and the partial side is defined there. -/

mutual
/-- A dialect value stands for a lambda-Ch value. -/
noncomputable def Related : (ty : Ty) → Dialect.Value ty → ty.denote Exact.Core.base → Prop
  | .unit => fun stored semantic => stored = semantic
  | .bool => fun stored semantic => stored = semantic
  | .atom => fun stored semantic => stored = semantic
  | .nat => fun stored semantic => stored = semantic
  | .real _ => fun stored semantic => stored = semantic
  | .index _ => fun stored semantic => stored = semantic
  | .product left right =>
      fun stored semantic => Related left stored.1 semantic.1 ∧ Related right stored.2 semantic.2
  | .sum left right =>
      fun stored semantic =>
        match stored, semantic with
        | .inl stored, .inl semantic => Related left stored semantic
        | .inr stored, .inr semantic => Related right stored semantic
        | _, _ => False
  | .arrow argument result =>
      fun stored semantic =>
        ∀ storedArgument semanticArgument,
          Related argument storedArgument semanticArgument →
            ∃ storedResult,
              stored storedArgument = some storedResult ∧
                Related result storedResult (semantic semanticArgument)
  | .tensor _ element =>
      fun stored semantic => ∀ index, Related element (stored index) (semantic index)
  | .thunk _ _ => fun stored _ => stored.elim
  | .data children fields _ =>
      Probability.Tree.Lift (fun sort (ctor : (Children.signature children).Ctor sort) =>
        RelatedFields fields sort ctor.val)
/-- The relation at a constructor's field, by sort and constructor position. -/
noncomputable def RelatedFields :
    {children : Children} →
      (fields : Fields children) →
      (sort ctor : Nat) →
      Dialect.Value.FieldsValue fields sort ctor →
      fields.fieldDenote Exact.Core.base sort ctor →
      Prop
  | _, .nil, _ => fun _ _ _ => True
  | _, .cons head _, 0 => RelatedFieldList head
  | _, .cons _ tail, sort + 1 => RelatedFields tail sort
/-- The relation at a constructor's field, by position. -/
noncomputable def RelatedFieldList :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      (ctor : Nat) →
      Dialect.Value.FieldListValue fields ctor →
      fields.fieldDenote Exact.Core.base ctor →
      Prop
  | _, .nil, _ => fun _ _ => True
  | _, .cons field _, 0 => Related field
  | _, .cons _ tail, ctor + 1 => RelatedFieldList tail ctor
end

namespace ListData

private theorem fields_eq (element : Ty) :
    (fun sort ctor =>
        Dialect.Value.FieldsValue (Syntax.List.Declaration.fields element) sort ctor.val) =
      Syntax.List.Schema.Field (Dialect.Value element) := by
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor => cases ctor <;> rfl

theorem carrier_eq (element : Ty) :
    Dialect.Value (.list element) = Syntax.List.Schema.Carrier (Dialect.Value element) :=
  congrArg (fun field => Probability.Tree Syntax.List.Schema.signature field 0) (fields_eq element)

def encode {element : Ty} (values : List (Dialect.Value element)) : Dialect.Value (.list element) :=
  cast (carrier_eq element).symm (Syntax.List.Schema.encode values)

theorem encode_nil (element : Ty) :
    encode (element := element) [] =
      Data.rollData (Syntax.List.Declaration.fields element) 0 (Sum.inl ()) := by
  change cast (congrArg (fun family => Probability.Tree Syntax.List.Schema.signature family 0)
    (fields_eq element).symm) (Probability.Tree.node ⟨0, by decide⟩ () (fun index => index.elim0)) = _
  rw [Syntax.List.Schema.castTree_node (fields_eq element).symm]
  apply congrArg (Probability.Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      Dialect.Value.FieldsValue (Syntax.List.Declaration.fields element) sort ctor.val)
    (sort := 0) ⟨0, by decide⟩ ())
  funext index
  exact index.elim0

theorem encode_cons {element : Ty} (head : Dialect.Value element)
    (tail : List (Dialect.Value element)) :
    encode (head :: tail) =
      Data.rollData (Syntax.List.Declaration.fields element) 0 (Sum.inr (head, encode tail)) := by
  change cast (congrArg (fun family => Probability.Tree Syntax.List.Schema.signature family 0)
    (fields_eq element).symm) (Syntax.List.Schema.cons head (Syntax.List.Schema.encode tail)) = _
  unfold Syntax.List.Schema.cons
  rw [Syntax.List.Schema.castTree_node (fields_eq element).symm]
  apply congrArg (Probability.Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      Dialect.Value.FieldsValue (Syntax.List.Declaration.fields element) sort ctor.val)
    (sort := 0) ⟨1, by decide⟩ head)
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

theorem unroll_encode {element : Ty} (values : List (Dialect.Value element)) :
    Data.unrollData (Syntax.List.Declaration.fields element) 0 (encode values) =
      match values with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, encode tail) := by
  cases values with
  | nil =>
      rw [encode_nil]
      exact Data.unrollData_rollData (Syntax.List.Declaration.fields element) 0 _
  | cons head tail =>
      rw [encode_cons]
      exact Data.unrollData_rollData (Syntax.List.Declaration.fields element) 0 _

def algebra {element result : Ty} (step : Dialect.Value (.arrow element (.arrow result result)))
    (initial : Dialect.Value result) :
    Dialect.Value (Ty.algebra (Syntax.List.Declaration.fields element) [result])
  | .inl _ => some initial
  | .inr (head, tail) => (step head).bind fun next => next tail

theorem fold_encode {element result : Ty}
    (step : Dialect.Value (.arrow element (.arrow result result))) (initial : Dialect.Value result)
    (values : List (Dialect.Value element)) :
    Data.foldData
        (Data.algebraStep (Syntax.List.Declaration.fields element) [result] (algebra step initial))
        (encode values) =
      values.foldrM (fun head tail => (step head).bind fun next => next tail) initial := by
  induction values with
  | nil => rw [encode_nil]; rfl
  | cons head tail induction =>
      rw [encode_cons]
      rw [List.foldrM_cons, ← induction]
      let layer : Data.DataLayer Dialect.carrier (Syntax.List.Declaration.fields element)
          (fun sort =>
            Dialect.Value (.data Syntax.List.Declaration.children
              (Syntax.List.Declaration.fields element) sort))
          0 := ⟨⟨1, by decide⟩, head, Fin.cases (encode tail) (fun index => index.elim0)⟩
      have opened : Data.layerOpen (Syntax.List.Declaration.fields element)
            (.data Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)) 0
            (Sum.inr (head, encode tail)) = layer := by
        with_unfolding_all exact (Data.layerOpen_close (Syntax.List.Declaration.fields element)
          (.data Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)) 0 layer)
      with_unfolding_all
        rw [Data.foldData_rollData
          (fields := Syntax.List.Declaration.fields element) (results := [result]) (sort := 0)
          (Data.algebraStep (Syntax.List.Declaration.fields element) [result] (algebra step initial))
          (Sum.inr (head, encode tail)), opened]
        dsimp only [layer, Probability.Tree.Layer.map]
        cases folded : Data.foldData
          (Data.algebraStep (Syntax.List.Declaration.fields element) [result] (algebra step initial))
          (encode tail) <;>
          simp only [Data.foldNode, Children.signature, Children.ctors, List.get,
            Probability.Fin.optionPi, Fin.cases_zero, folded] <;> rfl

theorem eval_fold {store : Dialect.Value.Store} {element result : Ty}
    (step : Dialect.Value (.arrow element (.arrow result result))) (initial : Dialect.Value result)
    (values : List (Dialect.Value element)) {function tree : Nat}
    (treeAt : store tree = some ⟨.list element, encode values⟩)
    (algebraAt : store function =
      some ⟨Ty.algebra (Syntax.List.Declaration.fields element) [result], algebra step initial⟩) :
    Data.evalData store (.mk .dataFold [function, tree] result [] []) =
      (values.foldrM (fun head tail => (step head).bind fun next => next tail) initial).map
        fun answer => ⟨result, answer⟩ := by
  have evaluated := Data.evalData_fold (results := [result]) (length := rfl) treeAt algebraAt
  rw [fold_encode] at evaluated
  with_unfolding_all exact evaluated

end ListData

/-! ### Reading a value back

At an arrow-free type the two carriers agree, so a dialect value decodes to a
lambda-Ch value and `Related` becomes equality. `decode` is total and answers
`none` at an arrow, because no total function can be recovered from a partial
one. -/

/-! ### Decision trees over the unit interval

A uniform draw has no finite measure, so a value that depends on one is not a
value here but a tree: the draw's range is split at the thresholds it is
compared against, and each leaf is a value that holds on one subinterval.
`integrate` turns such a tree into the table of its leaves, weighted by width,
and it refines intervals exactly as `uniformValueTable?` does, including
answering the empty table on an empty interval and refusing an order it cannot
decide. -/

/-! ### Attributes

The IR keeps a rational literal as the two integers it is, and `emitUnchecked` writes it
that way. Only the writer's container rounds it, to a double. Reading one back
is the inverse of `RePPL.Choir.Lower.rational`, and it refuses a denominator of
zero. -/

/-- Read an index from one natural per axis, or refuse. A coordinate at or past
its extent is refused, so an index the store holds names an entry. -/
def readIndex (store : Dialect.Value.Store) :
    List Nat → (shape : Shape) → Option (Shape.Index shape)
  | [], [] => some ()
  | level :: levels, extent :: rest =>
      (store.read level .nat).bind fun (coordinate : Nat) =>
        if below : coordinate < extent then
          (readIndex store levels rest).map fun tail => (⟨coordinate, below⟩, tail)
        else none
  | _, _ => none

/-- Read a tensor entry at its declared recursive type. -/
def readScalar : (ty : Ty) → Dialect.Attr → Option (Dialect.Value ty)
  | .bool, attr => attr.bool?
  | .nat, attr => attr.int?.bind fun value => if 0 ≤ value then some value.toNat else none
  | .real d, attr =>
      attr.rational?.bind fun value =>
        if holds : d.HoldsRat value = true then
          some ((LiteralForm.real (place := .entry) d).denote Exact.Core.base ⟨value, holds⟩)
        else none
  | .index shape, .array items => Dialect.Read.readCoordinates shape items
  | .product left right, .array [first, second] =>
      (readScalar left first).bind fun a => (readScalar right second).map fun b => (a, b)
  | .tensor shape element, attr => Dialect.Read.readTensorWith (readScalar element) shape attr
  | .index _, _ | .product _ _, _ | .unit, _ | .atom, _
  | .sum _ _, _ | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => none

/-- Read tensor axes, then the declared element type. -/
def readTensor (element : Ty) :
    (shape : Shape) → Dialect.Attr → Option (Shape.Index shape → Dialect.Value element) :=
  Dialect.Read.readTensorWith (readScalar element)

/-! ### Sizes

`Op.size` and `Region.size` are the mirror's own structural measure. The
evaluator recurses over operations, over their regions, and over the bodies of
those regions, so it needs the three equations that relate them. -/

theorem _root_.RePPL.Choir.Dialect.Op.size_eq (mnemonic : Dialect.Mnemonic) (operands : List Nat)
    (result : Ty) (attributes : List (String × Dialect.Attr)) (regions : List Dialect.Region) :
    (Dialect.Op.mk mnemonic operands result attributes regions).size =
      1 + Dialect.Region.sizes regions :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.size_eq (region : Dialect.Region) :
    region.size = 1 + Dialect.Op.sizes region.body := by
  cases region
  rfl

theorem _root_.RePPL.Choir.Dialect.Region.sizes_cons (region : Dialect.Region)
    (rest : List Dialect.Region) :
    Dialect.Region.sizes (region :: rest) = region.size + Dialect.Region.sizes rest :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Op.sizes_cons (op : Dialect.Op) (rest : List Dialect.Op) :
    Dialect.Op.sizes (op :: rest) = op.size + Dialect.Op.sizes rest :=
  rfl

theorem _root_.RePPL.Choir.Dialect.Op.size_positive (op : Dialect.Op) : 0 < op.size := by
  cases op
  simp only [Dialect.Op.size]
  omega

/-- Reduce a stored tensor over the carrier its result type names. The
operand's entry has to be a tensor over that carrier; the term base reduces it
in the order every interpretation uses, and a maximum or minimum whose
comparisons the terms do not decide refuses. -/
structure ReduceReading (ty : Ty) where
  entry : Dialect.Value ty → Option Dialect.Value.Entry
  element : (shape : Shape) → (Shape.Index shape → Dialect.Value ty) → Option Dialect.Value.Entry

def ReduceReading.refuse (ty : Ty) : ReduceReading ty := ⟨fun _ => none, fun _ _ => none⟩

def reduceAlgebra (op : Reduction) (result : Ty) :
    TyFold.Lazy.Algebra ReduceReading (fun _ => Unit) (fun _ => Unit) where
  unit := .refuse .unit
  bool := .refuse .bool
  atom := .refuse .atom
  nat := .refuse .nat
  real := fun d =>
    { entry := fun _ => none
      element := fun _ table =>
        if same : Ty.real d = result then
          if row : Domain.numericRow d = true then
            if Exact.Check.reduceDecided op (.real d row) table then
              some ⟨result, same ▸ Exact.Core.base.reduce op (.real d row) table⟩
            else none
          else none
        else none }
  index := fun shape => .refuse (.index shape)
  product := fun left right _ _ => .refuse (.product left right)
  sum := fun left right _ _ => .refuse (.sum left right)
  arrow := fun argument result _ _ => .refuse (.arrow argument result)
  tensor := fun shape element child =>
    { entry := fun table => (child ()).element shape table
      element := (ReduceReading.refuse (.tensor shape element)).element }
  thunk := fun grade result _ => .refuse (.thunk grade result)
  data := fun children fields sort _ => .refuse (.data children fields sort)
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def reduceEntry (op : Reduction) (entry : Option Dialect.Value.Entry) (result : Ty) :
    Option Dialect.Value.Entry :=
  entry.bind fun entry => (TyFold.Lazy.walk (reduceAlgebra op result) entry.ty).entry entry.value

@[runtime_only] def dotGeneralEntry (store : Dialect.Value.Store)
    (lhsLevel rhsLevel : Nat) (result : Ty) (attributes : List (String × Dialect.Attr)) :
    Option Dialect.Value.Entry :=
  match result with
  | .tensor outShape (.real d) =>
      if row : Domain.numericRow d = true then
        (Dialect.Read.dotGeneralSpec? attributes).bind fun spec =>
          (store lhsLevel).bind fun lhsEntry =>
            (store rhsLevel).bind fun rhsEntry =>
              match lhsEntry, rhsEntry with
              | ⟨.tensor lhsShape (.real dL), lhsVal⟩, ⟨.tensor rhsShape (.real dR), rhsVal⟩ =>
                  if same : dL = d ∧ dR = d then
                    if valid : spec.outputShape? lhsShape rhsShape = some outShape then
                      some ⟨.tensor outShape (.real d),
                        Exact.Core.base.dotGeneral spec (.real d row) valid
                          (same.1 ▸ lhsVal) (same.2 ▸ rhsVal)⟩
                    else none
                  else none
              | _, _ => none
      else none
  | _ => none

@[runtime_only] def scatterAddEntry (store : Dialect.Value.Store)
    (baseLevel idxLevel updLevel : Nat) (result : Ty) : Option Dialect.Value.Entry :=
  match result with
  | .tensor targetShape (.real d) =>
      if row : Domain.numericRow d = true then
        (store.read baseLevel (.tensor targetShape (.real d))).bind fun baseVal =>
          (store idxLevel).bind fun idxEntry =>
            match idxEntry with
            | ⟨.tensor updateShape (.index targetShape'), idxVal⟩ =>
                if sameShape : targetShape' = targetShape then
                  (store.read updLevel (.tensor updateShape (.real d))).map fun updVal =>
                    ⟨.tensor targetShape (.real d),
                      Exact.Core.base.scatterAdd (.real d row) baseVal (sameShape ▸ idxVal) updVal⟩
                else none
            | _ => none
      else none
  | _ => none

/-- A unary operation of the term base where the terms decide it, and a refusal
elsewhere. The base answers a default where they do not, which is no fact. -/
@[runtime_only] def decidedUnary {operand result : Ty} (op : UnaryOp operand result)
    (value : operand.denote Exact.Core.base) : Option (result.denote Exact.Core.base) :=
  if Exact.Check.UnaryOp.decided op value then some (UnaryOp.eval Exact.Core.base op value)
  else none

/-- A binary operation of the term base where the terms decide it, and a refusal
elsewhere. -/
@[runtime_only] def decidedBinary {left right result : Ty} (op : BinaryOp left right result)
    (first : left.denote Exact.Core.base) (second : right.denote Exact.Core.base) :
    Option (result.denote Exact.Core.base) :=
  if Exact.Check.BinaryOp.decided op first second then
    some (BinaryOp.eval Exact.Core.base op first second)
  else none

@[runtime_only] def storedUnary :
    {operand result : Ty} →
      UnaryOp operand result →
      Dialect.Value operand →
      Option (Dialect.Value result)
  | _, _, .widen le, value => decidedUnary (.widen le) value
  | _, _, .clamp, value => decidedUnary (.clamp) value
  | _, _, .classify d, value => decidedUnary (.classify d) value
  | _, _, .sqrt row, value => decidedUnary (.sqrt row) value
  | _, _, .exp, value => decidedUnary (.exp) value
  | _, _, .log, value => decidedUnary (.log) value
  | _, _, .log1p, value => decidedUnary (.log1p) value
  | _, _, .natToReal, value => decidedUnary (.natToReal) value
  | _, _, .natFloor, value => decidedUnary (.natFloor) value
  | _, _, .neg, value => decidedUnary (.neg) value
  | _, _, .lgamma, value => decidedUnary (.lgamma) value
  | _, _, .sin, value => decidedUnary (.sin) value
  | _, _, .cos, value => decidedUnary (.cos) value
  | _, _, .atan, value => decidedUnary (.atan) value
  | _, _, .normalCdf, value => decidedUnary (.normalCdf) value
  | _, _, .logNormalCdf, value => decidedUnary (.logNormalCdf) value
  | _, _, .tanh, value => decidedUnary (.tanh) value
  | _, _, .logistic, value => decidedUnary (.logistic) value

@[runtime_only] def storedBinary :
    {left right result : Ty} →
      BinaryOp left right result →
      Dialect.Value left →
      Dialect.Value right →
      Option (Dialect.Value result)
  | _, _, _, .add row, first, second => decidedBinary (.add row) first second
  | _, _, _, .mul row, first, second => decidedBinary (.mul row) first second
  | _, _, _, .sub, first, second => decidedBinary (.sub) first second
  | _, _, _, .div row, first, second => decidedBinary (.div row) first second
  | _, _, _, .lt d, first, second => decidedBinary (.lt d) first second
  | _, _, _, .natEq, first, second => decidedBinary (.natEq) first second
  | _, _, _, .natAdd, first, second => decidedBinary (.natAdd) first second
  | _, _, _, .natSub, first, second => decidedBinary (.natSub) first second
  | _, _, _, .natMul, first, second => decidedBinary (.natMul) first second
  | _, _, _, .natDiv, first, second => decidedBinary (.natDiv) first second
  | _, _, _, .natMod, first, second => decidedBinary (.natMod) first second
  | _, _, _, .natLt, first, second => decidedBinary (.natLt) first second

@[runtime_only] def unaryEntry (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (child : Nat) (result : Ty) : Option Dialect.Value.Entry := do
  let first ← store child
  let op ← Dialect.Law.unaryOf mnemonic first.ty result
  let answer ← storedUnary op first.value
  return ⟨result, answer⟩

@[runtime_only] def binaryEntry (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (left right : Nat) (result : Ty) : Option Dialect.Value.Entry := do
  let first ← store left
  let second ← store right
  let op ← Dialect.Law.binaryOf mnemonic first.ty second.ty result
  let answer ← storedBinary op first.value second.value
  return ⟨result, answer⟩

theorem unaryEntry_unmatched (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (child : Nat) (result : Ty)
    (unmatched : ∀ operand (op : UnaryOp operand result), Dialect.Mnemonic.unary op ≠ mnemonic) :
    unaryEntry store mnemonic child result = none := by
  cases found : store child with
  | none => simp [unaryEntry, found]
  | some entry =>
      cases decoded : Dialect.Law.unaryOf mnemonic entry.ty result with
      | none => simp [unaryEntry, found, decoded]
      | some op => exact False.elim (unmatched entry.ty op (Dialect.Law.unaryOf_mnemonic decoded))

theorem binaryEntry_unmatched (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (left right : Nat) (result : Ty)
    (unmatched : ∀ first second (op : BinaryOp first second result),
      Dialect.Mnemonic.binary op ≠ mnemonic) :
    binaryEntry store mnemonic left right result = none := by
  cases first : store left with
  | none => simp [binaryEntry, first]
  | some a =>
      cases second : store right with
      | none => simp [binaryEntry, first, second]
      | some b =>
          cases decoded : Dialect.Law.binaryOf mnemonic a.ty b.ty result with
          | none => simp [binaryEntry, first, second, decoded]
          | some op =>
              exact False.elim (unmatched a.ty b.ty op (Dialect.Law.binaryOf_mnemonic decoded))

/-! ### The deterministic layer

Every operation of the value fragment extends the store with one value. A
region under `church.lam` or `church.tabulate` is the body of a function of its
block argument, so it is evaluated once per argument. A tensor's index set is
finite, so `Shape.product` in the `Option` effect turns one failure per index
into one failure; an arrow's is not, which is why `Value` is partial there. -/

/-- Checked arithmetic retains the source operation's exact natural arithmetic. -/
@[runtime_only] def evalIndexArith (store : Dialect.Value.Store) (op : IndexArith)
    (left right : Nat) (result : Ty) : Option Dialect.Value.Entry :=
  (store left).bind fun first =>
    (store right).bind fun second =>
      match first, second with
      | ⟨.index [n], a⟩, ⟨.index [_], b⟩ =>
          if same : Checked n = result then some ⟨result, same ▸ op.eval a b⟩ else none
      | _, _ => none

/-- Literal construction reads only its attributes and has no region recursion. -/
@[runtime_only] def evalLiteral : Dialect.Op → Option Dialect.Value.Entry
  | .mk .unit [] .unit _ [] => some ⟨.unit, ()⟩
  | .mk .boolean [] .bool attributes [] =>
      ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.bool?).map fun value =>
        ⟨.bool, value⟩
  | .mk .atom [] .atom attributes [] =>
      ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.string?).map fun value =>
        ⟨.atom, value⟩
  | .mk .natural [] .nat attributes [] =>
      ((Dialect.Read.attribute? attributes "value").bind Dialect.Attr.int?).bind fun value =>
        if 0 ≤ value then some ⟨.nat, value.toNat⟩ else none
  | .mk mnemonic [] (.real d) attributes [] =>
      if mnemonic == Dialect.realLiteralMnemonic d then
        (Dialect.Read.rational? attributes).bind fun value =>
          if holds : d.HoldsRat value = true then
            some
              ⟨.real d, (LiteralForm.real (place := .top) d).denote Exact.Core.base ⟨value, holds⟩⟩
          else none
      else none
  | .mk .tensor [] (.tensor shape element) attributes [] =>
      ((Dialect.Read.attribute? attributes "entries").bind (readTensor element shape)).map
        fun table => ⟨.tensor shape element, table⟩
  | _ => none

/-- Pure numeric operations read their typed operands from the store. -/
inductive NumericHead where
  | boolean
  | pi
  | other

def numericHeadAlgebra :
    TyFold.Lazy.Algebra (fun _ => NumericHead) (fun _ => Unit) (fun _ => Unit) where
  unit := .other
  bool := .boolean
  atom := .other
  nat := .other
  real := fun domain => if domain == .positive then .pi else .other
  index := fun _ => .other
  product := fun _ _ _ _ => .other
  sum := fun _ _ _ _ => .other
  arrow := fun _ _ _ _ => .other
  tensor := fun _ _ _ => .other
  thunk := fun _ _ _ => .other
  data := fun _ _ _ _ => .other
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def numericHead (ty : Ty) : NumericHead := TyFold.Lazy.walk numericHeadAlgebra ty

@[choir_eval] theorem numericHead_bool : numericHead .bool = .boolean := rfl

@[choir_eval] theorem numericHead_pi : numericHead (.real .positive) = .pi := rfl

def numericHeadSoundAlgebra :
    TyFold.Algebra
      (fun ty =>
        (numericHead ty = .boolean → ty = .bool) ∧ (numericHead ty = .pi → ty = .real .positive))
      (fun _ => True) (fun _ => True) where
  unit := by constructor <;> intros <;> contradiction
  bool := by constructor; exact fun _ => rfl; intros; contradiction
  atom := by constructor <;> intros <;> contradiction
  nat := by constructor <;> intros <;> contradiction
  real := by intro domain; cases domain <;> constructor <;> intros <;> first | rfl | contradiction
  index := by intros; constructor <;> intros <;> contradiction
  product := by intros; constructor <;> intros <;> contradiction
  sum := by intros; constructor <;> intros <;> contradiction
  arrow := by intros; constructor <;> intros <;> contradiction
  tensor := by intros; constructor <;> intros <;> contradiction
  thunk := by intros; constructor <;> intros <;> contradiction
  data := by intros; constructor <;> intros <;> contradiction
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem numericHead_boolean (ty : Ty) (found : numericHead ty = .boolean) : ty = .bool :=
  (TyFold.walk numericHeadSoundAlgebra ty).1 found

theorem numericHead_positive (ty : Ty) (found : numericHead ty = .pi) : ty = .real .positive :=
  (TyFold.walk numericHeadSoundAlgebra ty).2 found

@[runtime_only] def evalNumeric (store : Dialect.Value.Store) :
    Dialect.Op → Option Dialect.Value.Entry
  | .mk .atomEq [left, right] result _ [] =>
      match numericHead result with
      | .boolean =>
          (store.read left .atom).bind fun first =>
            (store.read right .atom).map fun second => ⟨.bool, (String.decEq first second).decide⟩
      | _ => binaryEntry store .atomEq left right result
  | .mk .realPi [child] result _ [] =>
      match numericHead result with
      | .pi => some ⟨.real .positive, NullaryOp.eval Exact.Core.base .pi⟩
      | _ => unaryEntry store .realPi child result
  | .mk .reduceSum [tensor] result _ [] => reduceEntry .sum (store tensor) result
  | .mk .reduceMax [tensor] result _ [] => reduceEntry .max (store tensor) result
  | .mk .reduceMin [tensor] result _ [] => reduceEntry .min (store tensor) result
  | .mk .reduceProd [tensor] result _ [] => reduceEntry .prod (store tensor) result
  | .mk mnemonic [left, right] result _ [] => binaryEntry store mnemonic left right result
  | .mk mnemonic [child] result _ [] => unaryEntry store mnemonic child result
  | _ => none

@[runtime_only] def evalCoercion (store : Dialect.Value.Store) :
    Dialect.Op → Option Dialect.Value.Entry
  | .mk mnemonic [child] result _ [] => unaryEntry store mnemonic child result
  | _ => none

/-- Structural value operations read stored data and stored functions. -/
def observedStructureAlgebra (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (other : Nat) (result : Ty) :
    TyFold.Lazy.Algebra (fun ty => Dialect.Value ty → Option Dialect.Value.Entry) (fun _ => Unit)
      (fun _ => Unit) where
  unit := fun _ => none
  bool := fun _ => none
  atom := fun _ => none
  nat := fun first =>
    if mnemonic == .indexEq then
      (store.read other .nat).map fun second => ⟨.bool, Nat.beq first second⟩
    else none
  real := fun _ _ => none
  index := fun shape first =>
    if mnemonic == .indexEq then
      (store.read other (.index shape)).map fun second =>
        ⟨.bool, Shape.indexEqual shape first second⟩
    else none
  product := fun left right _ _ value =>
    match mnemonic with
    | .first => if same : left = result then some ⟨result, same ▸ value.1⟩ else none
    | .second => if same : right = result then some ⟨result, same ▸ value.2⟩ else none
    | _ => none
  sum := fun _ _ _ _ _ => none
  arrow := fun domain codomain _ _ apply =>
    if mnemonic == .app then
      if same : codomain = result then
        (store.read other domain).bind fun value =>
          (apply value).map fun answer => ⟨result, same ▸ answer⟩
      else none
    else none
  tensor := fun shape element _ table =>
    if mnemonic == .tensorIndex then
      if same : element = result then
        (store.read other (.index shape)).map fun coordinate => ⟨result, same ▸ table coordinate⟩
      else none
    else none
  thunk := fun _ _ _ _ => none
  data := fun _ _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def observeStructure (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic) (child other : Nat)
    (result : Ty) : Option Dialect.Value.Entry :=
  (store child).bind fun entry =>
    TyFold.Lazy.walk (observedStructureAlgebra store mnemonic other result) entry.ty entry.value

def resultStructureAlgebra (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
    (operands : List Nat) :
    TyFold.Lazy.Algebra (fun _ => Option Dialect.Value.Entry) (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool :=
    match mnemonic, operands with
    | .indexEq, [left, right] => observeStructure store .indexEq left right .bool
    | _, _ => none
  atom := none
  nat := none
  real := fun _ => none
  index := fun shape =>
    if mnemonic == .index then
      (readIndex store operands shape).map fun value => ⟨.index shape, value⟩
    else none
  product := fun left right _ _ =>
    match mnemonic, operands with
    | .pair, [first, second] =>
        (store.read first left).bind fun head =>
          (store.read second right).map fun tail => ⟨.product left right, (head, tail)⟩
    | _, _ => none
  sum := fun left right _ _ =>
    match mnemonic, operands with
    | .inl, [child] => (store.read child left).map fun value => ⟨.sum left right, Sum.inl value⟩
    | .inr, [child] => (store.read child right).map fun value => ⟨.sum left right, Sum.inr value⟩
    | _, _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

private def StructureResultShape (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty) :
    Prop :=
  (∃ left right, mnemonic = .indexEq ∧ operands = [left, right] ∧ result = .bool) ∨
    (∃ shape, mnemonic = .index ∧ result = .index shape) ∨
    (∃ first second left right,
      mnemonic = .pair ∧ operands = [first, second] ∧ result = .product left right) ∨
    (∃ child left right, mnemonic = .inl ∧ operands = [child] ∧ result = .sum left right) ∨
    (∃ child left right, mnemonic = .inr ∧ operands = [child] ∧ result = .sum left right)

@[runtime_only] def evalStructure (store : Dialect.Value.Store) :
    Dialect.Op → Option Dialect.Value.Entry
  | .mk .indexEq [left, right] result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store .indexEq [left, right]) result
  | .mk .indexAdd [left, right] result _ [] => evalIndexArith store .add left right result
  | .mk .indexSub [left, right] result _ [] => evalIndexArith store .sub left right result
  | .mk .index operands result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store .index operands) result
  | .mk .pair [first, second] result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store .pair [first, second]) result
  | .mk .first [child] result _ [] => observeStructure store .first child 0 result
  | .mk .second [child] result _ [] => observeStructure store .second child 0 result
  | .mk .inl [child] result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store .inl [child]) result
  | .mk .inr [child] result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store .inr [child]) result
  | .mk .select [condition, onTrue, onFalse] result _ [] =>
      (store.read condition .bool).bind fun flag =>
        (store.read (match flag with
            | true => onTrue
            | false => onFalse) result).map fun value => ⟨result, value⟩
  | .mk .ret [value] result _ [] => (store.read value result).map fun read => ⟨result, read⟩
  | .mk .app [function, argument] result _ [] =>
      observeStructure store .app function argument result
  | .mk .tensorIndex [tensor, index] result _ [] =>
      observeStructure store .tensorIndex tensor index result
  | _ => none

@[runtime_only] def evalRequirement (store : Dialect.Value.Store) :
    Dialect.Op → Option Dialect.Value.Entry
  | .mk .requirePositiveTotal [child] (.tensor shape (.real .nonneg)) _ [] =>
      do
        let weights ← store.read child (.tensor shape (.real .nonneg))
        if (Shape.fold Exact.Term.NNTerm.add Exact.Term.NNTerm.zero weights).positive? ==
            some true then
          some ⟨.tensor shape (.real .nonneg), weights⟩
        else none
  | _ => none

@[runtime_only] def evalTensorNumeric (store : Dialect.Value.Store) :
    Dialect.Op → Option Dialect.Value.Entry
  | .mk .dotGeneral [lhsLevel, rhsLevel] result attributes [] =>
      dotGeneralEntry store lhsLevel rhsLevel result attributes
  | .mk .scatterAdd [baseLevel, idxLevel, updLevel] result _ [] =>
      scatterAddEntry store baseLevel idxLevel updLevel result
  | _ => none

/-- Dispatch non-region value operations by the data they read. -/
@[runtime_only] def evalPayload (store : Dialect.Value.Store) (operation : Dialect.Op) :
    Option Dialect.Value.Entry :=
  match operation.mnemonic with
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .tensor =>
      evalLiteral operation
  | .realWiden | .realClassify | .natToReal | .natFloor | .toNNReal => evalCoercion store operation
  | .indexEq | .indexAdd | .indexSub | .index | .pair | .first | .second | .inl | .inr
    | .select | .ret | .app | .tensorIndex => evalStructure store operation
  | .dataRoll | .dataUnroll | .dataFold | .positions => Data.evalData store operation
  | .requirePositiveTotal => evalRequirement store operation
  | .dotGeneral | .scatterAdd => evalTensorNumeric store operation
  | _ => evalNumeric store operation

attribute [choir_eval] RePPL.Choir.Dialect.Op.mnemonic Semantics.Value.evalLiteral Semantics.Value.evalNumeric Semantics.Value.evalCoercion Semantics.Value.evalStructure Semantics.Data.evalData
  Semantics.Value.evalPayload Semantics.Value.evalRequirement Semantics.Value.evalTensorNumeric

theorem evalNumeric_unmatched (store : Dialect.Value.Store) (operation : Dialect.Op)
    (atom : ∀ left right attributes,
      operation = .mk .atomEq [left, right] .bool attributes [] → False)
    (pi : ∀ child attributes,
      operation = .mk .realPi [child] (.real .positive) attributes [] → False)
    (sum : ∀ tensor result attributes,
      operation = .mk .reduceSum [tensor] result attributes [] → False)
    (max : ∀ tensor result attributes,
      operation = .mk .reduceMax [tensor] result attributes [] → False)
    (min : ∀ tensor result attributes,
      operation = .mk .reduceMin [tensor] result attributes [] → False)
    (prod : ∀ tensor result attributes,
      operation = .mk .reduceProd [tensor] result attributes [] → False)
    (binary : ∀ first second result (op : BinaryOp first second result) left right attributes,
      operation = .mk (Dialect.Mnemonic.binary op) [left, right] result attributes [] → False)
    (unary : ∀ operand result (op : UnaryOp operand result) child attributes,
      operation = .mk (Dialect.Mnemonic.unary op) [child] result attributes [] → False) :
    evalNumeric store operation = none := by
  unfold evalNumeric
  split
  · split
    · rename_i classified
      have typed := numericHead_boolean _ classified
      subst_vars
      exact False.elim (atom _ _ _ rfl)
    · apply binaryEntry_unmatched
      intro first second op named
      exact binary first second _ op _ _ _ (by simp only [named]; rfl)
  · split
    · rename_i classified
      have typed := numericHead_positive _ classified
      subst_vars
      exact False.elim (pi _ _ rfl)
    · apply unaryEntry_unmatched
      intro operand op named
      exact unary operand _ op _ _ (by simp only [named]; rfl)
  · exact False.elim (sum _ _ _ rfl)
  · exact False.elim (max _ _ _ rfl)
  · exact False.elim (min _ _ _ rfl)
  · exact False.elim (prod _ _ _ rfl)
  · apply binaryEntry_unmatched
    intro first second op named
    exact binary first second _ op _ _ _ (by simp only [named]; rfl)
  · apply unaryEntry_unmatched
    intro operand op named
    exact unary operand _ op _ _ (by simp only [named]; rfl)
  · rfl

end RePPL.Choir.Semantics.Value

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
