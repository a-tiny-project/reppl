module

public import RePPL.Api
public import RePPL.Choir.Lower.Proof
public meta import RePPL.Choir.Lower.Proof
public import RePPL.Choir.Dialect
public import RePPL.Choir.Lower.Fusion
public import RePPL.Choir.Lower.Fragment
public import RePPL.Choir.Lower.Region
public import RePPL.Choir.Lower.Thunk
public import RePPL.Ch.Syntax.Notation
meta import Trust.Claim
public import RePPL.Ch.Syntax.Type.Fold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The lowering from lambda-Ch's runnable fragment to the `church` dialect.

`emitUnchecked` is one recursion over `Phrase`, so it ranges over every context and
judgment at once and names its structural argument, exactly as `admitted`,
`size`, and `eval` do. It carries two pieces of state:

* `scope`, which sends a de Bruijn index to the SSA level holding that
  variable's value. The list parallels the typing context, so its head is the
  innermost binder;
* `next`, the level the next value produced will occupy. Choir numbers values
  globally across a module rather than per region, so one counter threads
  through the whole recursion and never resets.

`emitUnchecked` is total, and `lower` is `emitUnchecked` behind one guard: a phrase lowers when
`lowered` holds of it and `scope` is as long as its context, and not
otherwise. `lowered` is `admitted` without the forms Choir has no operation
for, the tensor literals `LiteralForm.lowered` refuses. Putting the whole
decision in one place, rather than threading `Option` through thirty-four
cases, is what makes `lower_lowered` an equivalence rather than an
implication -- the guard is the definition of which phrases lower, so there is
nothing left to prove about getting stuck. It also keeps the emitted term small
enough for the kernel to reduce, which is what the pinned modules below rely
on.

Two constructors emit no operation. A variable is already an SSA value, so it
lowers to the level `scope` names. A `bind` is sequencing, and sequencing is
what an SSA block is, so it lowers its source, extends the scope with the
source's level, and lowers its body. An index literal emits one `nat` per
axis and then the `index` that reads them. Every other lowered constructor
emits exactly one operation, a tensor literal included, whose entries are an
attribute.
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

/-- What lowering a phrase of each judgment yields: a level for a value, a
level for a computation's result, and a level per argument for a tuple. -/
@[implicit_reducible] def Lowered : Judgment → Type
  | .val _ => Nat
  | .code _ _ => Nat
  | .args _ => List Nat

/-- What `emitUnchecked` yields outside the runnable fragment.

`lower` never reaches it, because the guard rejects the phrase first. It is
here because `emitUnchecked` is total, and a total function has to say something
everywhere. -/
def outside (next : Nat) : Nat × List Dialect.Op × Nat := (next, [], next)

/-- The numerator and denominator attributes of a rational literal. The IR
keeps the literal exact as the two integers it is, and the writer rounds it
once, to the double the container carries. -/
def rational (value : Rat) : List (String × Dialect.Attr) :=
  [("num", .int value.num), ("den", .int (value.den : Int))]

def axisListAttr (axes : List Nat) : Dialect.Attr :=
  .array (axes.map fun (axis : Nat) => .int (Int.ofNat axis))

def dotGeneralAttrs (spec : DotGeneralSpec) : List (String × Dialect.Attr) :=
  [("lhs_batch", axisListAttr spec.lhsBatch),
    ("rhs_batch", axisListAttr spec.rhsBatch),
    ("lhs_contract", axisListAttr spec.lhsContract),
    ("rhs_contract", axisListAttr spec.rhsContract)]

/-- The operations that draw from a primitive, after its arguments. They stand
apart from `emitUnchecked` for the same reason as `realMnemonic`: `emitUnchecked`'s `prim` arm then
binds the primitive as a variable, and a primitive added later must name its
operation here. -/
@[simp] def primOps : Prim → List Nat → List Dialect.Op → Nat → Nat × List Dialect.Op × Nat
  | .uniform, argumentLevels, argumentOps, next =>
      (next, argumentOps ++ [.mk .uniform argumentLevels Prim.uniform.result [] []], next + 1)
  | .require (.positiveTotal shape), argumentLevels, argumentOps, next =>
      (next,
        argumentOps ++
          [.mk .requirePositiveTotal argumentLevels (.tensor shape (.real .nonneg)) [] []],
        next + 1)

/-- The coordinates of an index, one natural per axis, outermost first. -/
def indexCoordinates : (shape : Shape) → Shape.Index shape → List Nat
  | [], _ => []
  | _ :: rest, (coordinate, tail) => coordinate.val :: indexCoordinates rest tail

/-- An index has one coordinate per axis. -/
theorem indexCoordinates_length :
    (shape : Shape) →
      (value : Shape.Index shape) →
      (indexCoordinates shape value).length = shape.length
  | [], _ => by simp only [indexCoordinates, List.length_nil]
  | _ :: rest, (_, tail) => by
      simp only [indexCoordinates, List.length_cons, indexCoordinates_length rest tail]

/-- The operation that writes one natural, as the `nat` arm of `emitUnchecked` does. -/
def naturalOp (value : Nat) : Dialect.Op := .mk .natural [] .nat [("value", .int (value : Int))] []

/-- A rational as one attribute, the array of its numerator and denominator,
which is how a tensor literal's entry carries what `rational` writes as two
named attributes. -/
def rationalAttr (value : Rat) : Dialect.Attr := .array [.int value.num, .int (value.den : Int)]

/-- One attribute array per curried axis, with a typed encoder at each leaf. -/
def tensorAttributes {α : Type} (encode : α → Dialect.Attr) :
    (shape : Shape) → Shape.Curried shape α → Dialect.Attr
  | [], value => encode value
  | extent :: rest, tensor =>
      .array ((List.finRange extent).map fun coordinate =>
        tensorAttributes encode rest (tensor coordinate))

/-- A literal entry's recursive payload: coordinates in axis order, products
left then right, and nested tensors with one array per axis. -/
def scalarAttrAlgebra :
    TyFold.Algebra (fun ty => (form : LiteralForm .entry ty) → form.Carrier → Dialect.Attr)
      (fun _ => Unit) (fun _ => Unit) where
  unit := by intro form; cases form
  bool := by
    intro form
    cases form
    exact fun value => .bool value
  atom := by intro form; cases form
  nat := by
    intro form
    cases form
    exact fun value => .int (value : Int)
  real := by
    intro domain form
    cases form
    exact fun value => rationalAttr value.val
  index := by
    intro shape form
    cases form
    exact fun value => .array ((indexCoordinates shape value).map fun (n : Nat) => .int (n : Int))
  product := by
    intro left right first second form
    cases form with
    | product leftForm rightForm =>
        exact fun value => .array [first leftForm value.1, second rightForm value.2]
  sum := by intro left right first second form; cases form
  arrow := by intro left right first second form; cases form
  tensor := by
    intro shape element reading form
    cases form with
    | tensor _ elementForm => exact tensorAttributes (reading elementForm) shape
  thunk := by intro grade result reading form; cases form
  data := by intro children fields sort reading form; cases form
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def scalarAttr {ty : Ty} (form : LiteralForm .entry ty) : form.Carrier → Dialect.Attr :=
  TyFold.walk scalarAttrAlgebra ty form

def scalarAttrFields {children : Children} (fields : Fields children) : Unit :=
  TyFold.walkFields scalarAttrAlgebra fields

def scalarAttrFieldList {ctors : List (List Nat)} (fields : FieldList ctors) : Unit :=
  TyFold.walkList scalarAttrAlgebra fields

theorem scalarAttr_nat (value : Nat) : scalarAttr .nat value = .int (value : Int) := rfl

theorem scalarAttr_real (domain : Domain) (value : RatIn domain) :
    scalarAttr (.real domain) value = rationalAttr value.val :=
  rfl

theorem scalarAttr_product {left right : Ty} (first : LiteralForm .entry left)
    (second : LiteralForm .entry right) (value : first.Carrier × second.Carrier) :
    scalarAttr (.product first second) value =
      .array [scalarAttr first value.1, scalarAttr second value.2] :=
  rfl

theorem scalarAttr_tensor (shape : Shape) {element : Ty} (form : LiteralForm .entry element)
    (value : Shape.Curried shape form.Carrier) :
    scalarAttr (.tensor shape form) value = tensorAttributes (scalarAttr form) shape value :=
  rfl

run_meta FoldStep.addTyFoldUnfolding ``scalarAttr ``scalarAttrFields ``scalarAttrFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

def tensorEntries {ty : Ty} (form : LiteralForm .entry ty) :
    (shape : Shape) → Shape.Curried shape form.Carrier → Dialect.Attr :=
  tensorAttributes (scalarAttr form)

@[simp] def literalOps :
    {ty : Ty} → (form : LiteralForm .top ty) → form.Carrier → Nat → Nat × List Dialect.Op × Nat
  | _, .bool, value, next => (next, [.mk .boolean [] .bool [("value", .bool value)] []], next + 1)
  | _, .nat, value, next => (next, [naturalOp value], next + 1)
  | _, .real d, value, next =>
      (next, [.mk (Dialect.realLiteralMnemonic d) [] (.real d) (rational value.val) []], next + 1)
  | _, .atom, value, next => (next, [.mk .atom [] .atom [("value", .string value)] []], next + 1)
  | _, .index shape, value, next =>
      (next + shape.length,
        (indexCoordinates shape value).map naturalOp ++
          [.mk .index (List.range' next shape.length) (.index shape) [] []],
        next + shape.length + 1)
  | _, .tensor shape (element := element) form, value, next =>
      (next,
        [.mk .tensor [] (.tensor shape element) [("entries", tensorEntries form shape value)] []],
        next + 1)

/-- The operations of a nullary constant, beside `emitUnchecked` for the reason
`realMnemonic` is. `real_pi` is the constant function and ignores its one
operand, so a real zero feeds it. A shape's positions are one operation whose
result type names the shape, so the code does not grow with the shape. -/
@[simp] def nullaryOps : {result : Ty} → NullaryOp result → Nat → Nat × List Dialect.Op × Nat
  | _, .pi, next =>
      (next + 1,
        [.mk .real [] (.real .all) (rational 0) [], .mk .realPi [next] (.real .positive) [] []],
        next + 2)
  | _, .positions shape, next =>
      (next, [.mk .positions [] (.list (.index shape)) [] []], next + 1)

section Emit

variable (budget : Dialect.Loops)

/-- A lowered child as an arm above reads it: both its emitters, at a judgment
whose level is one `Nat`. -/
structure Route where
  run : List Nat → Nat → Nat × List Dialect.Op × Nat
  into : List Nat → Nat → List Dialect.Op → Nat × List Dialect.Op × Nat

/-- The route of what lies outside the fragment. -/
def Route.none : Route where
  run := fun _ next => outside next
  into := fun _ next acc => (next, acc, next)

/-- What an arm above reads of a child beyond its emitters: the operands of the
shapes `bind` and `promote` recognize, carried up as far as they matter.
An arm reads this and never walks its raw child. -/
inductive Reading where
  | other
  | ret (weights : Route)
  | bound (source : Route)
  | loop (route : Route)

/-- The step a state loop's body binds. Anything but a `bind` is outside. -/
def Reading.step : Reading → Route
  | .bound source => source
  | _ => Route.none

/-- The loop a `fix` lowers to. Anything else is outside. -/
def Reading.stateLoop : Reading → Route
  | .loop route => route
  | _ => Route.none

/-- A lowered phrase: `emitUnchecked` directly and onto an accumulator, and its reading. -/
structure Emission (judgment : Judgment) where
  run : List Nat → Nat → Lowered judgment × List Dialect.Op × Nat
  into : List Nat → Nat → List Dialect.Op → Lowered judgment × List Dialect.Op × Nat
  reading : Reading

/-- Whether a phrase is a shape's positions, written as them. A `foldM` over
such a list lowers to `shape_chain`, which holds no list. -/
def positional {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  match phrase with
  | .nullary op =>
      match op with
      | .positions _ => true
      | _ => false
  | _ => false

/-- The fold of `emitUnchecked` and `emitIntoUnchecked`. A promoted state loop lowers through the
reading its `fix` carries, and any other promoted code, and a lifted one, lowers
as itself. `fail` lowers to `church.fail`. -/
def emitAlgebra [Fusion.Fusions] : Phrase.Algebra (fun _ judgment _ => Emission judgment) where
  var := fun {_} {_} bound =>
    { run := fun scope next => (scope.getD (Fragment.varIndex bound) 0, [], next)
      into := fun scope next acc => (scope.getD (Fragment.varIndex bound) 0, acc, next)
      reading := .other }
  unit := fun {_} =>
    { run := fun _ next => (next, [.mk .unit [] .unit [] []], next + 1)
      into := fun _ next acc => (next, .mk .unit [] .unit [] [] :: acc, next + 1)
      reading := .other }
  atomEq := fun {_} _ _ left right =>
    { run := fun scope next =>
        let (leftLevel, leftOps, next) := left.run scope next
        let (rightLevel, rightOps, next) := right.run scope next
        (next, leftOps ++ rightOps ++ [.mk .atomEq [leftLevel, rightLevel] .bool [] []], next + 1)
      into := fun scope next acc =>
        let (leftLevel, acc, next) := left.into scope next acc
        let (rightLevel, acc, next) := right.into scope next acc
        (next, .mk .atomEq [leftLevel, rightLevel] .bool [] [] :: acc, next + 1)
      reading := .other }
  indexEq := fun {_} {_} _ _ left right =>
    { run := fun scope next =>
        let (leftLevel, leftOps, next) := left.run scope next
        let (rightLevel, rightOps, next) := right.run scope next
        (next, leftOps ++ rightOps ++ [.mk .indexEq [leftLevel, rightLevel] .bool [] []], next + 1)
      into := fun scope next acc =>
        let (leftLevel, acc, next) := left.into scope next acc
        let (rightLevel, acc, next) := right.into scope next acc
        (next, .mk .indexEq [leftLevel, rightLevel] .bool [] [] :: acc, next + 1)
      reading := .other }
  indexArith := fun {_} {n} {_} op _ _ left right =>
    { run := fun scope next =>
        let (leftLevel, leftOps, next) := left.run scope next
        let (rightLevel, rightOps, next) := right.run scope next
        (next,
          leftOps ++
            rightOps ++
            [.mk (Dialect.Mnemonic.indexArith op) [leftLevel, rightLevel] (Checked n) [] []],
          next + 1)
      into := fun scope next acc =>
        let (leftLevel, acc, next) := left.into scope next acc
        let (rightLevel, acc, next) := right.into scope next acc
        (next,
          .mk (Dialect.Mnemonic.indexArith op) [leftLevel, rightLevel] (Checked n) [] [] :: acc,
          next + 1)
      reading := .other }
  literal := fun {_} {_} form value =>
    { run := fun _ next => literalOps form value next
      into := fun _ next acc =>
        let (level, ops, next) := literalOps form value next
        (level, ops.reverse ++ acc, next)
      reading := .other }
  pair := fun {_} {left} {right} _ _ first second =>
    { run := fun scope next =>
        let (firstLevel, firstOps, next) := first.run scope next
        let (secondLevel, secondOps, next) := second.run scope next
        (next,
          firstOps ++
            secondOps ++
            [.mk .pair [firstLevel, secondLevel] (.product left right) [] []],
          next + 1)
      into := fun scope next acc =>
        let (firstLevel, acc, next) := first.into scope next acc
        let (secondLevel, acc, next) := second.into scope next acc
        (next, .mk .pair [firstLevel, secondLevel] (.product left right) [] [] :: acc, next + 1)
      reading := .other }
  projectFirst := fun {_} {left} {_} _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .first [childLevel] left [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .first [childLevel] left [] [] :: acc, next + 1)
      reading := .other }
  projectSecond := fun {_} {_} {right} _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .second [childLevel] right [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .second [childLevel] right [] [] :: acc, next + 1)
      reading := .other }
  inl := fun {_} {left} {right} _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .inl [childLevel] (.sum left right) [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .inl [childLevel] (.sum left right) [] [] :: acc, next + 1)
      reading := .other }
  inr := fun {_} {left} {right} _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .inr [childLevel] (.sum left right) [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .inr [childLevel] (.sum left right) [] [] :: acc, next + 1)
      reading := .other }
  valueSumCases := fun {_} {left} {right} {result} _ _ _ scrutinee onLeft onRight =>
    { run := fun scope next =>
        let (scrutineeLevel, scrutineeOps, self) := scrutinee.run scope next
        let (leftResult, leftOps, next) := onLeft.run ((self + 1) :: scope) (self + 2)
        let (rightResult, rightOps, next) := onRight.run (next :: scope) (next + 1)
        (self,
          scrutineeOps ++
            [.mk .valueCase [scrutineeLevel] result []
                [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]],
          next)
      into := fun scope next acc =>
        let (scrutineeLevel, acc, self) := scrutinee.into scope next acc
        let (leftResult, leftOps, next) := onLeft.into ((self + 1) :: scope) (self + 2) []
        let (rightResult, rightOps, next) := onRight.into (next :: scope) (next + 1) []
        (self,
          .mk .valueCase [scrutineeLevel] result []
              [.mk (some left) leftOps.reverse leftResult,
                .mk (some right) rightOps.reverse rightResult] :: acc,
          next)
      reading := .other }
  lam := fun {_} {argument} {result} _ body =>
    { run := fun scope next =>
        let (bodyResult, bodyOps, final) := body.run ((next + 1) :: scope) (next + 2)
        (next, [.mk .lam [] (.arrow argument result) [] [.mk (some argument) bodyOps bodyResult]],
          final)
      into := fun scope next acc =>
        let (bodyResult, bodyOps, final) := body.into ((next + 1) :: scope) (next + 2) []
        (next,
          .mk .lam [] (.arrow argument result) []
              [.mk (some argument) bodyOps.reverse bodyResult] :: acc,
          final)
      reading := .other }
  app := fun {_} {_} {result} _ _ function argument =>
    { run := fun scope next =>
        let (functionLevel, functionOps, next) := function.run scope next
        let (argumentLevel, argumentOps, next) := argument.run scope next
        (next, functionOps ++ argumentOps ++ [.mk .app [functionLevel, argumentLevel] result [] []],
          next + 1)
      into := fun scope next acc =>
        let (functionLevel, acc, next) := function.into scope next acc
        let (argumentLevel, acc, next) := argument.into scope next acc
        (next, .mk .app [functionLevel, argumentLevel] result [] [] :: acc, next + 1)
      reading := .other }
  ite := fun {_} {result} _ _ _ condition onTrue onFalse =>
    { run := fun scope next =>
        let (conditionLevel, conditionOps, next) := condition.run scope next
        let (trueLevel, trueOps, next) := onTrue.run scope next
        let (falseLevel, falseOps, next) := onFalse.run scope next
        (next,
          conditionOps ++
            trueOps ++
            falseOps ++
            [.mk .select [conditionLevel, trueLevel, falseLevel] result [] []],
          next + 1)
      into := fun scope next acc =>
        let (conditionLevel, acc, next) := condition.into scope next acc
        let (trueLevel, acc, next) := onTrue.into scope next acc
        let (falseLevel, acc, next) := onFalse.into scope next acc
        (next, .mk .select [conditionLevel, trueLevel, falseLevel] result [] [] :: acc, next + 1)
      reading := .other }
  nullary := fun {_} {_} op =>
    { run := fun _ next => nullaryOps op next
      into := fun _ next acc =>
        let (level, ops, next) := nullaryOps op next
        (level, ops.reverse ++ acc, next)
      reading := .other }
  unary := fun {_} {_} {result} op _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk (Dialect.Mnemonic.unary op) [childLevel] result [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk (Dialect.Mnemonic.unary op) [childLevel] result [] [] :: acc, next + 1)
      reading := .other }
  binary := fun {_} {_} {_} {result} op _ _ left right =>
    { run := fun scope next =>
        let (leftLevel, leftOps, next) := left.run scope next
        let (rightLevel, rightOps, next) := right.run scope next
        (next,
          leftOps ++
            rightOps ++
            [.mk (Dialect.Mnemonic.binary op) [leftLevel, rightLevel] result [] []],
          next + 1)
      into := fun scope next acc =>
        let (leftLevel, acc, next) := left.into scope next acc
        let (rightLevel, acc, next) := right.into scope next acc
        (next, .mk (Dialect.Mnemonic.binary op) [leftLevel, rightLevel] result [] [] :: acc,
          next + 1)
      reading := .other }
  reduce := fun {_} {_} {element} op _ _ tensor =>
    { run := fun scope next =>
        let (tensorLevel, tensorOps, next) := tensor.run scope next
        (next, tensorOps ++ [.mk (Dialect.Mnemonic.reduction op) [tensorLevel] element [] []],
          next + 1)
      into := fun scope next acc =>
        let (tensorLevel, acc, next) := tensor.into scope next acc
        (next, .mk (Dialect.Mnemonic.reduction op) [tensorLevel] element [] [] :: acc, next + 1)
      reading := .other }
  tabulate := fun {_} {shape} {element} _ body =>
    { run := fun scope next =>
        let (bodyResult, bodyOps, final) := body.run ((next + 1) :: scope) (next + 2)
        (next,
          [.mk .tabulate [] (.tensor shape element) []
              [.mk (some (.index shape)) bodyOps bodyResult]],
          final)
      into := fun scope next acc =>
        let (bodyResult, bodyOps, final) := body.into ((next + 1) :: scope) (next + 2) []
        (next,
          .mk .tabulate [] (.tensor shape element) []
              [.mk (some (.index shape)) bodyOps.reverse bodyResult] :: acc,
          final)
      reading := .other }
  tensorIndex := fun {_} {_} {element} _ _ tensor index =>
    { run := fun scope next =>
        let (tensorLevel, tensorOps, next) := tensor.run scope next
        let (indexLevel, indexOps, next) := index.run scope next
        (next, tensorOps ++ indexOps ++ [.mk .tensorIndex [tensorLevel, indexLevel] element [] []],
          next + 1)
      into := fun scope next acc =>
        let (tensorLevel, acc, next) := tensor.into scope next acc
        let (indexLevel, acc, next) := index.into scope next acc
        (next, .mk .tensorIndex [tensorLevel, indexLevel] element [] [] :: acc, next + 1)
      reading := .other }
  dotGeneral := fun {_} {_} {_} {outShape} {element} spec _ _ _ _ lhs rhs =>
    { run := fun scope next =>
        let (lhsLevel, lhsOps, next) := lhs.run scope next
        let (rhsLevel, rhsOps, next) := rhs.run scope next
        (next,
          lhsOps ++
            rhsOps ++
            [.mk .dotGeneral [lhsLevel, rhsLevel] (.tensor outShape element)
                (dotGeneralAttrs spec) []],
          next + 1)
      into := fun scope next acc =>
        let (lhsLevel, acc, next) := lhs.into scope next acc
        let (rhsLevel, acc, next) := rhs.into scope next acc
        (next,
          .mk .dotGeneral [lhsLevel, rhsLevel] (.tensor outShape element)
              (dotGeneralAttrs spec) [] :: acc,
          next + 1)
      reading := .other }
  scatterAdd := fun {_} {targetShape} {_} {element} _ _ _ _ baseTensor indices updates =>
    { run := fun scope next =>
        let (baseLevel, baseOps, next) := baseTensor.run scope next
        let (idxLevel, idxOps, next) := indices.run scope next
        let (updLevel, updOps, next) := updates.run scope next
        (next,
          baseOps ++
            idxOps ++
            updOps ++
            [.mk .scatterAdd [baseLevel, idxLevel, updLevel] (.tensor targetShape element) [] []],
          next + 1)
      into := fun scope next acc =>
        let (baseLevel, acc, next) := baseTensor.into scope next acc
        let (idxLevel, acc, next) := indices.into scope next acc
        let (updLevel, acc, next) := updates.into scope next acc
        (next,
          .mk .scatterAdd [baseLevel, idxLevel, updLevel] (.tensor targetShape element) [] [] :: acc,
          next + 1)
      reading := .other }
  argsNil := fun {_} =>
    { run := fun _ next => ([], [], next)
      into := fun _ next acc => ([], acc, next)
      reading := .other }
  argsCons := fun {_} {_} {_} _ _ first rest =>
    { run := fun scope next =>
        let (firstLevel, firstOps, next) := first.run scope next
        let (restLevels, restOps, next) := rest.run scope next
        (firstLevel :: restLevels, firstOps ++ restOps, next)
      into := fun scope next acc =>
        let (firstLevel, acc, next) := first.into scope next acc
        let (restLevels, acc, next) := rest.into scope next acc
        (firstLevel :: restLevels, acc, next)
      reading := .other }
  ret := fun {_} {result} _ value =>
    { run := fun scope next =>
        let (valueLevel, valueOps, next) := value.run scope next
        (next, valueOps ++ [.mk .ret [valueLevel] result [] []], next + 1)
      into := fun scope next acc =>
        let (valueLevel, acc, next) := value.into scope next acc
        (next, .mk .ret [valueLevel] result [] [] :: acc, next + 1)
      reading := .ret ⟨value.run, value.into⟩ }
  prim := fun {_} primitive _ arguments =>
    { run := fun scope next =>
        let (argumentLevels, argumentOps, next) := arguments.run scope next
        primOps primitive argumentLevels argumentOps next
      into := fun scope next acc =>
        let (argumentLevels, acc, next) := arguments.into scope next acc
        let (level, ops, next) := primOps primitive argumentLevels [] next
        (level, ops.reverse ++ acc, next)
      reading := .other }
  lift := fun {_} {_} _ code =>
    { run := fun scope next => (code.run scope next : Nat × List Dialect.Op × Nat)
      into := fun scope next acc => (code.into scope next acc : Nat × List Dialect.Op × Nat)
      reading := .other }
  bind := fun {_} {first} {_} {_} {_} _ rawbody source body =>
    { run := fun scope next =>
        match source.reading with
        | .ret weights =>
            let (weightsLevel, weightsOps, afterWeights) := weights.run scope next
            match Fusion.Fusions.fused? rawbody with
            | some fused => (afterWeights, weightsOps ++ [fused.op weightsLevel], afterWeights + 1)
            | none =>
                let sourceOps := weightsOps ++ [.mk .ret [weightsLevel] first [] []]
                let (bodyLevel, bodyOps, final) :=
                  body.run (afterWeights :: scope) (afterWeights + 1)
                (bodyLevel, sourceOps ++ bodyOps, final)
        | _ =>
            let (sourceLevel, sourceOps, next) := source.run scope next
            let (bodyLevel, bodyOps, next) := body.run (sourceLevel :: scope) next
            (bodyLevel, sourceOps ++ bodyOps, next)
      into := fun scope next acc =>
        match source.reading with
        | .ret weights =>
            let (weightsLevel, acc, afterWeights) := weights.into scope next acc
            match Fusion.Fusions.fused? rawbody with
            | some fused => (afterWeights, fused.op weightsLevel :: acc, afterWeights + 1)
            | none =>
                let (bodyLevel, acc, final) := body.into (afterWeights :: scope) (afterWeights + 1)
                  (.mk .ret [weightsLevel] first [] [] :: acc)
                (bodyLevel, acc, final)
        | _ =>
            let (sourceLevel, acc, next) := source.into scope next acc
            let (bodyLevel, acc, next) := body.into (sourceLevel :: scope) next acc
            (bodyLevel, acc, next)
      reading := .bound ⟨source.run, source.into⟩ }
  score := fun {_} _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  sumCases := fun {_} {left} {right} {result} {_} _ _ _ scrutinee onLeft onRight =>
    { run := fun scope next =>
        let (scrutineeLevel, scrutineeOps, self) := scrutinee.run scope next
        let (leftResult, leftOps, next) := onLeft.run ((self + 1) :: scope) (self + 2)
        let (rightResult, rightOps, next) := onRight.run (next :: scope) (next + 1)
        (self,
          scrutineeOps ++
            [.mk .codeCase [scrutineeLevel] result []
                [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]],
          next)
      into := fun scope next acc =>
        let (scrutineeLevel, acc, self) := scrutinee.into scope next acc
        let (leftResult, leftOps, next) := onLeft.into ((self + 1) :: scope) (self + 2) []
        let (rightResult, rightOps, next) := onRight.into (next :: scope) (next + 1) []
        (self,
          .mk .codeCase [scrutineeLevel] result []
              [.mk (some left) leftOps.reverse leftResult,
                .mk (some right) rightOps.reverse rightResult] :: acc,
          next)
      reading := .other }
  roll := fun {_} {children} {fields} {sort} _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .dataRoll [childLevel] (.data children fields sort) [] []],
          next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .dataRoll [childLevel] (.data children fields sort) [] [] :: acc, next + 1)
      reading := .other }
  unroll := fun {_} {_} {_} {_} {layer} _ _ child =>
    { run := fun scope next =>
        let (childLevel, childOps, next) := child.run scope next
        (next, childOps ++ [.mk .dataUnroll [childLevel] layer [] []], next + 1)
      into := fun scope next acc =>
        let (childLevel, acc, next) := child.into scope next acc
        (next, .mk .dataUnroll [childLevel] layer [] [] :: acc, next + 1)
      reading := .other }
  fold := fun {_} {_} {_} {_} {_} {result} _ _ _ algebra tree =>
    { run := fun scope next =>
        let (algebraLevel, algebraOps, next) := algebra.run scope next
        let (treeLevel, treeOps, next) := tree.run scope next
        (next, algebraOps ++ treeOps ++ [.mk .dataFold [algebraLevel, treeLevel] result [] []],
          next + 1)
      into := fun scope next acc =>
        let (algebraLevel, acc, next) := algebra.into scope next acc
        let (treeLevel, acc, next) := tree.into scope next acc
        (next, .mk .dataFold [algebraLevel, treeLevel] result [] [] :: acc, next + 1)
      reading := .other }
  superpose := fun {_} {_} {_} _ _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  mem := fun {_} {_} {_} _ _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  memRec := fun _ _ _ _ _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  rankFix := fun _ _ _ _ _ _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  vmap := fun {_} {shape} {argument} {result} {_} _ _ values body =>
    { run := fun scope next =>
        let (valuesLevel, valuesOps, self) := values.run scope next
        let (bodyResult, bodyOps, final) := body.run ((self + 1) :: scope) (self + 2)
        (self,
          valuesOps ++
            [.mk .vmap [valuesLevel] (.tensor shape result) []
                [.mk (some argument) bodyOps bodyResult]],
          final)
      into := fun scope next acc =>
        let (valuesLevel, acc, self) := values.into scope next acc
        let (bodyResult, bodyOps, final) := body.into ((self + 1) :: scope) (self + 2) []
        (self,
          .mk .vmap [valuesLevel] (.tensor shape result) []
              [.mk (some argument) bodyOps.reverse bodyResult] :: acc,
          final)
      reading := .other }
  thunk := fun {_} {_} {_} _ _body =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  promote := fun {_} {_} _ code =>
    { run := fun scope next =>
        match code.reading with
        | .loop route => route.run scope next
        | _ => code.run scope next
      into := fun scope next acc =>
        match code.reading with
        | .loop route => route.into scope next acc
        | _ => code.into scope next acc
      reading := .other }
  fail := fun {_} {result} =>
    { run := fun _ next => (next, [.mk .fail [] result [] []], next + 1)
      into := fun _ next acc => (next, .mk .fail [] result [] [] :: acc, next + 1)
      reading := .other }
  normalizeTotal := fun {_} {_} _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }
  fix := fun {_} {state} {result} _ _ init body =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .loop
        { run := fun scope next =>
            let (initLevel, initOps, self) := init.run scope next
            let (stepResult, stepOps, final) :=
              body.reading.step.run ((self + 1) :: 0 :: scope) (self + 2)
            (self,
              initOps ++
                [.mk .stateLoop [initLevel] result budget.attributes
                    [.mk (some state) stepOps stepResult]],
              final)
          into := fun scope next acc =>
            let (initLevel, acc, self) := init.into scope next acc
            let (stepResult, stepOps, final) :=
              body.reading.step.into ((self + 1) :: 0 :: scope) (self + 2) []
            (self,
              .mk .stateLoop [initLevel] result budget.attributes
                  [.mk (some state) stepOps.reverse stepResult] :: acc,
              final) } }
  foldM := fun {_} {element} {state} {_} _ _ raw initial step rows =>
    { run := fun scope next =>
        if positional raw = true then
          let (initialLevel, initialOps, self) := initial.run scope next
          let (stepResult, stepOps, final) :=
            step.run ((self + 4) :: (self + 5) :: scope) (self + 6)
          (self + 1,
            initialOps ++
              [.mk .unit [] .unit [] [],
                .mk .shapeChain [initialLevel, self] state []
                  [.mk (some (.product .unit (.product element state)))
                      (.mk .second [self + 2] (.product element state) [] [] ::
                        .mk .first [self + 3] element [] [] ::
                        .mk .second [self + 3] state [] [] ::
                        stepOps)
                      stepResult]],
            final)
        else
          let (initialLevel, initialOps, next) := initial.run scope next
          let (rowsLevel, rowsOps, self) := rows.run scope next
          let (stepResult, stepOps, final) :=
            step.run ((self + 4) :: (self + 5) :: scope) (self + 6)
          (self + 1,
            initialOps ++
              rowsOps ++
              [.mk .unit [] .unit [] [],
                .mk .dataChain [rowsLevel, initialLevel, self] state []
                  [.mk (some (.product .unit (.product element state)))
                      (.mk .second [self + 2] (.product element state) [] [] ::
                        .mk .first [self + 3] element [] [] ::
                        .mk .second [self + 3] state [] [] ::
                        stepOps)
                      stepResult]],
            final)
      into := fun scope next acc =>
        if positional raw = true then
          let (initialLevel, acc, self) := initial.into scope next acc
          let (stepResult, stepOps, final) :=
            step.into ((self + 4) :: (self + 5) :: scope) (self + 6) []
          (self + 1,
            .mk .shapeChain [initialLevel, self] state []
                [.mk (some (.product .unit (.product element state)))
                    (.mk .second [self + 2] (.product element state) [] [] ::
                      .mk .first [self + 3] element [] [] ::
                      .mk .second [self + 3] state [] [] ::
                      stepOps.reverse)
                    stepResult] ::
              .mk .unit [] .unit [] [] ::
              acc,
            final)
        else
          let (initialLevel, acc, next) := initial.into scope next acc
          let (rowsLevel, acc, self) := rows.into scope next acc
          let (stepResult, stepOps, final) :=
            step.into ((self + 4) :: (self + 5) :: scope) (self + 6) []
          (self + 1,
            .mk .dataChain [rowsLevel, initialLevel, self] state []
                [.mk (some (.product .unit (.product element state)))
                    (.mk .second [self + 2] (.product element state) [] [] ::
                      .mk .first [self + 3] element [] [] ::
                      .mk .second [self + 3] state [] [] ::
                      stepOps.reverse)
                    stepResult] ::
              .mk .unit [] .unit [] [] ::
              acc,
            final)
      reading := .other }
  force := fun {_} {_} {_} _ _ =>
    { run := fun _ next => outside next
      into := fun _ next acc => (next, acc, next)
      reading := .other }

/-- A phrase's emission. -/
def emissionUnchecked [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Emission judgment :=
  Phrase.walk (emitAlgebra budget) phrase

run_meta addFoldUnfolding ``emissionUnchecked

/-- Emit a phrase's operations. A closed program's lowering reduces by `rfl`, so
the pinned modules below are checkable by `decide`. -/
def emitUnchecked [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    Lowered judgment × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).run scope next

/-- `emitUnchecked` onto an accumulator. The operations come out reversed in front of
`acc`, so each is consed once rather than appended behind every operation before
it, which makes a spine of N operations cost N rather than N(N-1)/2 list cells. A
region starts an empty accumulator and reverses it once. `emitInto_eq` relates it
to `emitUnchecked`, and `emit_eq_emitFast` lets compiled code run it in `emitUnchecked`'s place. The
kernel still reduces `emitUnchecked`. -/
def emitIntoUnchecked [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    Lowered judgment × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).into scope next acc

/-- A state loop's operations. Anything but a `fix` is outside. -/
@[choir_emit] def emitStateLoop [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    Nat × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).reading.stateLoop.run scope next

/-- The step a state loop's body binds, emitted. Anything but a `bind` is outside. -/
@[choir_emit] def emitStateStep [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    Nat × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).reading.step.run scope next

/-- `emitStateLoop` onto an accumulator. -/
@[choir_emit] def emitIntoStateLoop [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    Nat × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).reading.stateLoop.into scope next acc

/-- `emitStateStep` onto an accumulator. -/
@[choir_emit] def emitIntoStateStep [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    Nat × List Dialect.Op × Nat :=
  (emissionUnchecked budget phrase).reading.step.into scope next acc

open Lean Meta in
/-- `emitUnchecked`'s and `emitIntoUnchecked`'s step at a constructor, with the children folded back. -/
meta def emissionStep (field : Name) (args : Array Expr) (rest : Array Expr) : MetaM Simp.DStep :=
  withDefault do
    unless (← isConstructorApp? (← whnfR args[4]!)).isSome do return .continue
    let some opened ← unfoldDefinition? (mkAppN (mkConst ``emissionUnchecked) args) | return .continue
    let some index := (getStructureFields (← getEnv) ``Emission).idxOf? field | return .continue
    let result := (opened.getAppArgs[1 + index]!).beta rest
    return .visit <| result.replace fun sub => Id.run do
      unless sub.getAppNumArgs ≥ 2 do return none
      let .const head _ := sub.getAppFn | return none
      let target := if head == ``Emission.run then some ``emitUnchecked
        else if head == ``Emission.into then some ``emitIntoUnchecked else none
      let some wrapper := target | return none
      let child := sub.getAppArgs[1]!
      unless child.getAppFn.isConstOf ``emissionUnchecked do return none
      some (mkAppN (mkConst wrapper) (child.getAppArgs ++ sub.getAppArgs.extract 2 sub.getAppNumArgs))

dsimproc [choir_emit] emit_step (@emitUnchecked _ (_ : Fusion.Fusions) _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  emissionStep `run (args.extract 0 5) (args.extract 5 args.size)

dsimproc [choir_emit] emitInto_step (@emitIntoUnchecked _ (_ : Fusion.Fusions) _ _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  emissionStep `into (args.extract 0 5) (args.extract 5 args.size)

dsimproc [choir_emit] reading_step (Emission.reading (@emissionUnchecked _ (_ : Fusion.Fusions) _ _ _)) := fun e => do
  emissionStep `reading e.getAppArgs[1]!.getAppArgs #[]

/-- A source phrase's accumulator equation, at every starting state. -/
private abbrev EmitsInReverse [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  ∀ (scope : List Nat) (next : Nat) (acc : List Dialect.Op),
    emitIntoUnchecked budget phrase scope next acc =
      ((emitUnchecked budget phrase scope next).1,
        (emitUnchecked budget phrase scope next).2.1.reverse ++ acc,
        (emitUnchecked budget phrase scope next).2.2)

private theorem reverse_var [Fusion.Fusions] {context : Ctx} {ty : Ty} (boundVar : Var context ty) :
    EmitsInReverse budget (context := context) (.var boundVar) := by
  intro scope next acc
  simp only [choir_emit, List.reverse_nil, List.nil_append]
  all_goals rfl

private theorem reverse_unit [Fusion.Fusions] {context : Ctx} :
    EmitsInReverse budget (context := context) .unit := by
  intro scope next acc
  simp only [choir_emit, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_atomEq [Fusion.Fusions] {context : Ctx} (first second : Val context .atom)
    (firstOK : EmitsInReverse budget first) (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.atomEq first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_indexEq [Fusion.Fusions] {context : Ctx} {shape : Shape}
    (first second : Val context (.index shape)) (firstOK : EmitsInReverse budget first)
    (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.indexEq first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_indexArith [Fusion.Fusions] {context : Ctx} {n m : Nat}
    (operation : IndexArith) (first : Val context (.index [n])) (second : Val context (.index [m]))
    (firstOK : EmitsInReverse budget first) (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.indexArith operation first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_literal [Fusion.Fusions] {context : Ctx} {result : Ty}
    (form : LiteralForm .top result) (value : form.Carrier) :
    EmitsInReverse budget (context := context) (.literal form value) := by
  intro scope next acc
  simp only [choir_emit]

private theorem reverse_pair [Fusion.Fusions] {context : Ctx} {left right : Ty}
    (first : Val context left) (second : Val context right) (firstOK : EmitsInReverse budget first)
    (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.pair first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_projectFirst [Fusion.Fusions] {context : Ctx} {left right : Ty}
    (child : Val context (.product left right)) (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (context := context) (.projectFirst child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_projectSecond [Fusion.Fusions] {context : Ctx} {left right : Ty}
    (child : Val context (.product left right)) (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (context := context) (.projectSecond child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_inl [Fusion.Fusions] {context : Ctx} {left right : Ty}
    (child : Val context left) (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (context := context) (.inl (right := right) child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_inr [Fusion.Fusions] {context : Ctx} {left right : Ty}
    (child : Val context right) (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (context := context) (.inr (left := left) child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_valueSumCases [Fusion.Fusions] {context : Ctx} {left right result : Ty}
    (tag : Val context (.sum left right)) (first : Val (left :: context) result)
    (second : Val (right :: context) result) (tagOK : EmitsInReverse budget tag)
    (firstOK : EmitsInReverse budget first) (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.valueSumCases tag first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [tagOK]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.nil_append, List.append_nil, List.cons_append]
  all_goals rfl

private theorem reverse_lam [Fusion.Fusions] {context : Ctx} {argument result : Ty}
    (body : Val (argument :: context) result) (bodyOK : EmitsInReverse budget body) :
    EmitsInReverse budget (context := context) (.lam body) := by
  intro scope next acc
  simp only [choir_emit]
  rw [bodyOK]
  simp only [List.reverse_cons, List.reverse_nil, List.reverse_reverse, List.nil_append,
    List.append_nil, List.cons_append]
  all_goals rfl

private theorem reverse_app [Fusion.Fusions] {context : Ctx} {argument result : Ty}
    (function : Val context (.arrow argument result)) (value : Val context argument)
    (functionOK : EmitsInReverse budget function) (valueOK : EmitsInReverse budget value) :
    EmitsInReverse budget (context := context) (.app function value) := by
  intro scope next acc
  simp only [choir_emit]
  rw [functionOK]
  rw [valueOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_ite [Fusion.Fusions] {context : Ctx} {result : Ty}
    (condition : Val context .bool) (first second : Val context result)
    (conditionOK : EmitsInReverse budget condition) (firstOK : EmitsInReverse budget first)
    (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.ite condition first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [conditionOK]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_binary [Fusion.Fusions] {context : Ctx} {left right result : Ty}
    (operation : BinaryOp left right result) (first : Val context left) (second : Val context right)
    (firstOK : EmitsInReverse budget first) (secondOK : EmitsInReverse budget second) :
    EmitsInReverse budget (context := context) (.binary operation first second) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [secondOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_nullary [Fusion.Fusions] {context : Ctx} {result : Ty}
    (operation : NullaryOp result) :
    EmitsInReverse budget (context := context) (.nullary operation) := by
  intro scope next acc
  simp only [choir_emit]

private theorem reverse_unary [Fusion.Fusions] {context : Ctx} {argument result : Ty}
    (operation : UnaryOp argument result) (child : Val context argument)
    (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (context := context) (.unary operation child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_reduce [Fusion.Fusions] {context : Ctx} {shape : Shape} {element : Ty}
    (operation : Reduction) (numeric : Numeric element)
    (tensor : Val context (.tensor shape element)) (tensorOK : EmitsInReverse budget tensor) :
    EmitsInReverse budget (context := context) (.reduce operation numeric tensor) := by
  intro scope next acc
  simp only [choir_emit]
  rw [tensorOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_tabulate [Fusion.Fusions] {context : Ctx} {shape : Shape} {element : Ty}
    (body : Val (.index shape :: context) element) (bodyOK : EmitsInReverse budget body) :
    EmitsInReverse budget (context := context) (.tabulate body) := by
  intro scope next acc
  simp only [choir_emit]
  rw [bodyOK]
  simp only [List.reverse_cons, List.reverse_nil, List.reverse_reverse, List.nil_append,
    List.append_nil, List.cons_append]
  all_goals rfl

private theorem reverse_tensorIndex [Fusion.Fusions] {context : Ctx} {shape : Shape} {element : Ty}
    (tensor : Val context (.tensor shape element)) (index : Val context (.index shape))
    (tensorOK : EmitsInReverse budget tensor) (indexOK : EmitsInReverse budget index) :
    EmitsInReverse budget (context := context) (.tensorIndex tensor index) := by
  intro scope next acc
  simp only [choir_emit]
  rw [tensorOK]
  rw [indexOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_dotGeneral [Fusion.Fusions] {context : Ctx}
    {lhsShape rhsShape outShape : Shape} {element : Ty} (spec : DotGeneralSpec)
    (numeric : Numeric element) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Val context (.tensor lhsShape element)) (rhs : Val context (.tensor rhsShape element))
    (lhsOK : EmitsInReverse budget lhs) (rhsOK : EmitsInReverse budget rhs) :
    EmitsInReverse budget (context := context) (.dotGeneral spec numeric valid lhs rhs) := by
  intro scope next acc
  simp only [choir_emit]
  rw [lhsOK]
  rw [rhsOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_scatterAdd [Fusion.Fusions] {context : Ctx}
    {targetShape updateShape : Shape} {element : Ty} (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element))
    (baseOK : EmitsInReverse budget baseTensor) (idxOK : EmitsInReverse budget indices)
    (updOK : EmitsInReverse budget updates) :
    EmitsInReverse budget (context := context) (.scatterAdd numeric baseTensor indices updates) := by
  intro scope next acc
  simp only [choir_emit]
  rw [baseOK]
  rw [idxOK]
  rw [updOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

private theorem reverse_argsNil [Fusion.Fusions] {context : Ctx} :
    EmitsInReverse budget (context := context) .argsNil := by
  intro scope next acc
  simp only [choir_emit, List.reverse_nil, List.nil_append]
  all_goals rfl

private theorem reverse_argsCons [Fusion.Fusions] {context : Ctx} {ty : Ty} {types : List Ty}
    (first : Val context ty) (rest : Args context types) (firstOK : EmitsInReverse budget first)
    (restOK : EmitsInReverse budget rest) :
    EmitsInReverse budget (context := context) (.argsCons first rest) := by
  intro scope next acc
  simp only [choir_emit]
  rw [firstOK]
  rw [restOK]
  simp only [List.reverse_append, List.append_assoc,]
  all_goals rfl

private theorem reverse_thunk [Fusion.Fusions] {context : Ctx} {grade : Grade} {result : Ty}
    (body : Code context grade result) :
    EmitsInReverse budget (context := context) (.thunk body) := by
  intro scope next acc
  simp only [choir_emit, outside, List.reverse_nil, List.nil_append]
  all_goals rfl

private theorem reverse_roll [Fusion.Fusions] {context : Ctx} {children : Children}
    {fields : Fields children} {sort : Nat} (child : Val context (Ty.layer children fields sort))
    (childOK : EmitsInReverse budget child) : EmitsInReverse budget (.roll child) := by
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_unroll [Fusion.Fusions] {context : Ctx} {children : Children}
    {fields : Fields children} {sort : Nat} {layer : Ty}
    (child : Val context (.data children fields sort))
    (same : PLift (Ty.layer children fields sort = layer)) (childOK : EmitsInReverse budget child) :
    EmitsInReverse budget (.unroll child same) := by
  obtain ⟨rfl⟩ := same
  intro scope next acc
  simp only [choir_emit]
  rw [childOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  all_goals rfl

private theorem reverse_fold [Fusion.Fusions] {context : Ctx} {children : Children}
    {fields : Fields children} {results : List Ty} {sort : Nat} {result : Ty}
    (algebra : Val context (Ty.algebra fields results))
    (tree : Val context (.data children fields sort))
    (same : PLift (results.getD sort .unit = result)) (algebraOK : EmitsInReverse budget algebra)
    (treeOK : EmitsInReverse budget tree) : EmitsInReverse budget (.fold algebra tree same) := by
  obtain ⟨rfl⟩ := same
  intro scope next acc
  simp only [choir_emit]
  rw [algebraOK]
  rw [treeOK]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
    List.nil_append, List.cons_append]
  all_goals rfl

/-- Value and argument emission do not read code-emission induction hypotheses. -/
private abbrev DataAgreement [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    Prop :=
  match judgment with
  | .code _ _ => True
  | .val _ | .args _ =>
      emitIntoUnchecked budget phrase scope next acc =
        ((emitUnchecked budget phrase scope next).1,
          (emitUnchecked budget phrase scope next).2.1.reverse ++ acc,
          (emitUnchecked budget phrase scope next).2.2)

private theorem emitInto_data_eq [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    DataAgreement budget phrase scope next acc := by
  induction phrase generalizing scope next acc
  case var => apply reverse_var budget <;> assumption
  case unit => apply reverse_unit budget <;> assumption
  case atomEq => apply reverse_atomEq budget <;> assumption
  case indexEq => apply reverse_indexEq budget <;> assumption
  case indexArith => apply reverse_indexArith budget <;> assumption
  case literal => apply reverse_literal budget <;> assumption
  case pair => apply reverse_pair budget <;> assumption
  case projectFirst => apply reverse_projectFirst budget <;> assumption
  case projectSecond => apply reverse_projectSecond budget <;> assumption
  case inl => apply reverse_inl budget <;> assumption
  case inr => apply reverse_inr budget <;> assumption
  case valueSumCases => apply reverse_valueSumCases budget <;> assumption
  case lam => apply reverse_lam budget <;> assumption
  case app => apply reverse_app budget <;> assumption
  case ite => apply reverse_ite budget <;> assumption
  case binary => apply reverse_binary budget <;> assumption
  case nullary => apply reverse_nullary budget <;> assumption
  case unary => apply reverse_unary budget <;> assumption
  case reduce => apply reverse_reduce budget <;> assumption
  case tabulate => apply reverse_tabulate budget <;> assumption
  case tensorIndex => apply reverse_tensorIndex budget <;> assumption
  case dotGeneral => apply reverse_dotGeneral budget <;> assumption
  case scatterAdd => apply reverse_scatterAdd budget <;> assumption
  case argsNil => apply reverse_argsNil budget <;> assumption
  case argsCons => apply reverse_argsCons budget <;> assumption
  case thunk => apply reverse_thunk budget <;> assumption
  case roll => apply reverse_roll budget <;> assumption
  case unroll => apply reverse_unroll budget <;> assumption
  case fold => apply reverse_fold budget <;> assumption
  all_goals exact True.intro

private theorem emitInto_value_eq [Fusion.Fusions] {context : Ctx} {result : Ty}
    (phrase : Val context result) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    emitIntoUnchecked budget phrase scope next acc =
      ((emitUnchecked budget phrase scope next).1,
        (emitUnchecked budget phrase scope next).2.1.reverse ++ acc,
        (emitUnchecked budget phrase scope next).2.2) :=
  emitInto_data_eq budget phrase scope next acc

private theorem emitInto_args_eq [Fusion.Fusions] {context : Ctx} {types : List Ty}
    (phrase : Args context types) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    emitIntoUnchecked budget phrase scope next acc =
      ((emitUnchecked budget phrase scope next).1,
        (emitUnchecked budget phrase scope next).2.1.reverse ++ acc,
        (emitUnchecked budget phrase scope next).2.2) :=
  emitInto_data_eq budget phrase scope next acc

/-- A route's accumulator emitter is its direct one reversed. -/
private def Route.Agrees (route : Route) : Prop :=
  ∀ (scope : List Nat) (next : Nat) (acc : List Dialect.Op),
    route.into scope next acc =
      ((route.run scope next).1, (route.run scope next).2.1.reverse ++ acc,
        (route.run scope next).2.2)

/-- Every route a reading carries agrees. -/
private def Reading.Agrees : Reading → Prop
  | .other => True
  | .ret weights => weights.Agrees
  | .bound source => source.Agrees
  | .loop route => route.Agrees

private theorem Reading.step_agrees {reading : Reading} (agrees : reading.Agrees) :
    reading.step.Agrees := by
  cases reading <;>
    first
      | exact agrees
      | (intro scope next acc; simp [Reading.step, Route.none, outside])

private theorem emission_agrees [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    (emissionUnchecked budget phrase).reading.Agrees ∧ EmitsInReverse budget phrase := by
  induction phrase
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | exact fun scope next acc => emitInto_value_eq budget _ scope next acc
    | exact fun scope next acc => emitInto_args_eq budget _ scope next acc
    | (simp only [choir_emit, Reading.Agrees]; done)
    | (simp only [choir_emit, Reading.Agrees, Route.Agrees]
       exact fun scope next acc => emitInto_value_eq budget _ scope next acc)
    | skip
  all_goals first
    | (simp only [choir_emit, Reading.Agrees, Route.Agrees]
       rename_i sourceIH _
       exact sourceIH.2)
    | (simp only [choir_emit]
       split <;> simp_all [Reading.Agrees, Route.Agrees, emitInto_value_eq]
       done)
    | skip
  case foldM.refine_2 initialIH stepIH rowsIH =>
    intro scope next acc
    simp only [choir_emit, initialIH.2 _ _ acc, stepIH.2 _ _ [], emitInto_value_eq]
    split <;> simp [List.reverse_append, List.append_assoc]
  case fix.refine_1 initIH bodyIH =>
    have step := Reading.step_agrees bodyIH.1
    unfold Route.Agrees at step
    simp only [choir_emit, Reading.Agrees, Route.Agrees]
    intro scope next acc
    simp only [emitInto_value_eq, step]
    simp [List.reverse_append]
  all_goals intro scope next acc
  all_goals first
    | (simp_all [emitInto_value_eq, emitInto_args_eq, choir_emit, outside,
        List.reverse_append, List.append_assoc]; done)
    | (simp only [choir_emit]
       split <;> simp_all [Reading.Agrees, Route.Agrees,
         choir_emit, List.reverse_append, List.append_assoc]
       done)
    | (cases ‹Prim› <;> (try cases ‹ExecutionRequirement _›) <;>
        simp_all [choir_emit, List.reverse_append, emitInto_args_eq] <;>
        omega)
    | (simp only [choir_emit]
       split
       · split <;> simp_all [Reading.Agrees, Route.Agrees,
           choir_emit, List.reverse_append, List.append_assoc]
       all_goals simp_all [Reading.Agrees, Route.Agrees,
         choir_emit, List.reverse_append, List.append_assoc]
       done)
    | skip

/-- `emitIntoUnchecked` is `emitUnchecked` reversed in front of the accumulator. -/
theorem emitInto_eq [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : List Dialect.Op) :
    emitIntoUnchecked budget phrase scope next acc =
      ((emitUnchecked budget phrase scope next).1,
        (emitUnchecked budget phrase scope next).2.1.reverse ++ acc,
        (emitUnchecked budget phrase scope next).2.2) :=
  (emission_agrees budget phrase).2 scope next acc

end Emit

mutual
/-- Direct single-pass lowering onto an `Array Dialect.Op` accumulator, without
building intermediate `Emission` closures or reversing lists per region. -/
def emitArr [Fusion.Fusions] (budget : Dialect.Loops) :
    {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → List Nat → Nat → Array Dialect.Op →
    Lowered judgment × Array Dialect.Op × Nat
  | _, _, .var bound, scope, next, acc =>
      (scope.getD (Fragment.varIndex bound) 0, acc, next)
  | _, _, .unit, _, next, acc =>
      (next, acc.push (.mk .unit [] .unit [] []), next + 1)
  | _, _, .atomEq left right, scope, next, acc =>
      let (leftLevel, acc, next) := emitArr budget left scope next acc
      let (rightLevel, acc, next) := emitArr budget right scope next acc
      (next, acc.push (.mk .atomEq [leftLevel, rightLevel] .bool [] []), next + 1)
  | _, _, .indexEq left right, scope, next, acc =>
      let (leftLevel, acc, next) := emitArr budget left scope next acc
      let (rightLevel, acc, next) := emitArr budget right scope next acc
      (next, acc.push (.mk .indexEq [leftLevel, rightLevel] .bool [] []), next + 1)
  | _, _, .indexArith (n := n) op left right, scope, next, acc =>
      let (leftLevel, acc, next) := emitArr budget left scope next acc
      let (rightLevel, acc, next) := emitArr budget right scope next acc
      (next, acc.push (.mk (Dialect.Mnemonic.indexArith op) [leftLevel, rightLevel] (Checked n) [] []), next + 1)
  | _, _, .literal form value, _, next, acc =>
      match form, value with
      | .bool, value =>
          (next, acc.push (.mk .boolean [] .bool [("value", .bool value)] []), next + 1)
      | .nat, value =>
          (next, acc.push (naturalOp value), next + 1)
      | .real d, value =>
          (next, acc.push (.mk (Dialect.realLiteralMnemonic d) [] (.real d) (rational value.val) []), next + 1)
      | .atom, value =>
          (next, acc.push (.mk .atom [] .atom [("value", .string value)] []), next + 1)
      | .index shape, value =>
          let acc := (indexCoordinates shape value).foldl (fun a n => a.push (naturalOp n)) acc
          (next + shape.length,
            acc.push (.mk .index (List.range' next shape.length) (.index shape) [] []),
            next + shape.length + 1)
      | .tensor shape (element := element) form, value =>
          (next,
            acc.push (.mk .tensor [] (.tensor shape element) [("entries", tensorEntries form shape value)] []),
            next + 1)
  | _, _, .pair (left := left) (right := right) first second, scope, next, acc =>
      let (firstLevel, acc, next) := emitArr budget first scope next acc
      let (secondLevel, acc, next) := emitArr budget second scope next acc
      (next, acc.push (.mk .pair [firstLevel, secondLevel] (.product left right) [] []), next + 1)
  | _, _, .projectFirst (left := left) child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .first [childLevel] left [] []), next + 1)
  | _, _, .projectSecond (right := right) child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .second [childLevel] right [] []), next + 1)
  | _, _, .inl (left := left) (right := right) child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .inl [childLevel] (.sum left right) [] []), next + 1)
  | _, _, .inr (left := left) (right := right) child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .inr [childLevel] (.sum left right) [] []), next + 1)
  | _, _, .valueSumCases (left := left) (right := right) (result := result) scrutinee onLeft onRight,
      scope, next, acc =>
      let (scrutineeLevel, acc, self) := emitArr budget scrutinee scope next acc
      let (leftResult, leftOps, next) := emitArr budget onLeft ((self + 1) :: scope) (self + 2) #[]
      let (rightResult, rightOps, next) := emitArr budget onRight (next :: scope) (next + 1) #[]
      (self,
        acc.push (.mk .valueCase [scrutineeLevel] result []
          [.mk (some left) leftOps.toList leftResult, .mk (some right) rightOps.toList rightResult]),
        next)
  | _, _, .lam (argument := argument) (result := result) body, scope, next, acc =>
      let (bodyResult, bodyOps, final) := emitArr budget body ((next + 1) :: scope) (next + 2) #[]
      (next,
        acc.push (.mk .lam [] (.arrow argument result) [] [.mk (some argument) bodyOps.toList bodyResult]),
        final)
  | _, _, .app (result := result) function argument, scope, next, acc =>
      let (functionLevel, acc, next) := emitArr budget function scope next acc
      let (argumentLevel, acc, next) := emitArr budget argument scope next acc
      (next, acc.push (.mk .app [functionLevel, argumentLevel] result [] []), next + 1)
  | _, _, .ite (result := result) condition onTrue onFalse, scope, next, acc =>
      let (conditionLevel, acc, next) := emitArr budget condition scope next acc
      let (trueLevel, acc, next) := emitArr budget onTrue scope next acc
      let (falseLevel, acc, next) := emitArr budget onFalse scope next acc
      (next, acc.push (.mk .select [conditionLevel, trueLevel, falseLevel] result [] []), next + 1)
  | _, _, .nullary op, _, next, acc =>
      match op with
      | .pi =>
          (next + 1,
            (acc.push (.mk .real [] (.real .all) (rational 0) [])).push
              (.mk .realPi [next] (.real .positive) [] []),
            next + 2)
      | .positions shape =>
          (next, acc.push (.mk .positions [] (.list (.index shape)) [] []), next + 1)
  | _, _, .unary (result := result) op child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk (Dialect.Mnemonic.unary op) [childLevel] result [] []), next + 1)
  | _, _, .binary (result := result) op left right, scope, next, acc =>
      let (leftLevel, acc, next) := emitArr budget left scope next acc
      let (rightLevel, acc, next) := emitArr budget right scope next acc
      (next, acc.push (.mk (Dialect.Mnemonic.binary op) [leftLevel, rightLevel] result [] []), next + 1)
  | _, _, .reduce (element := element) op _ tensor, scope, next, acc =>
      let (tensorLevel, acc, next) := emitArr budget tensor scope next acc
      (next, acc.push (.mk (Dialect.Mnemonic.reduction op) [tensorLevel] element [] []), next + 1)
  | _, _, .tabulate (shape := shape) (element := element) body, scope, next, acc =>
      let (bodyResult, bodyOps, final) := emitArr budget body ((next + 1) :: scope) (next + 2) #[]
      (next,
        acc.push (.mk .tabulate [] (.tensor shape element) [] [.mk (some (.index shape)) bodyOps.toList bodyResult]),
        final)
  | _, _, .tensorIndex (element := element) tensor index, scope, next, acc =>
      let (tensorLevel, acc, next) := emitArr budget tensor scope next acc
      let (indexLevel, acc, next) := emitArr budget index scope next acc
      (next, acc.push (.mk .tensorIndex [tensorLevel, indexLevel] element [] []), next + 1)
  | _, _, .dotGeneral (outShape := outShape) (element := element) spec _ _ lhs rhs, scope, next, acc =>
      let (lhsLevel, acc, next) := emitArr budget lhs scope next acc
      let (rhsLevel, acc, next) := emitArr budget rhs scope next acc
      (next,
        acc.push (.mk .dotGeneral [lhsLevel, rhsLevel] (.tensor outShape element)
          (dotGeneralAttrs spec) []),
        next + 1)
  | _, _, .scatterAdd (targetShape := targetShape) (element := element) _ baseTensor indices updates,
      scope, next, acc =>
      let (baseLevel, acc, next) := emitArr budget baseTensor scope next acc
      let (idxLevel, acc, next) := emitArr budget indices scope next acc
      let (updLevel, acc, next) := emitArr budget updates scope next acc
      (next,
        acc.push (.mk .scatterAdd [baseLevel, idxLevel, updLevel] (.tensor targetShape element) [] []),
        next + 1)
  | _, _, .argsNil, _, next, acc =>
      ([], acc, next)
  | _, _, .argsCons first rest, scope, next, acc =>
      let (firstLevel, acc, next) := emitArr budget first scope next acc
      let (restLevels, acc, next) := emitArr budget rest scope next acc
      (firstLevel :: restLevels, acc, next)
  | _, _, .ret (result := result) value, scope, next, acc =>
      let (valueLevel, acc, next) := emitArr budget value scope next acc
      (next, acc.push (.mk .ret [valueLevel] result [] []), next + 1)
  | _, _, .prim primitive arguments, scope, next, acc =>
      let (argumentLevels, acc, next) := emitArr budget arguments scope next acc
      match primitive with
      | .uniform =>
          (next, acc.push (.mk .uniform argumentLevels Prim.uniform.result [] []), next + 1)
      | .require (.positiveTotal shape) =>
          (next,
            acc.push (.mk .requirePositiveTotal argumentLevels (.tensor shape (.real .nonneg)) [] []),
            next + 1)
  | _, _, .lift code, scope, next, acc =>
      (emitArr budget code scope next acc : Nat × Array Dialect.Op × Nat)
  | _, _, .bind (first := first) source body, scope, next, acc =>
      match emitArrRet? budget source scope next acc with
      | some (weightsLevel, acc, afterWeights) =>
          match Fusion.Fusions.fused? body with
          | some fused => (afterWeights, acc.push (fused.op weightsLevel), afterWeights + 1)
          | none =>
              (emitArr budget body (afterWeights :: scope) (afterWeights + 1)
                (acc.push (.mk .ret [weightsLevel] first [] [])) : Nat × Array Dialect.Op × Nat)
      | none =>
          let (sourceLevel, acc, next) := (emitArr budget source scope next acc : Nat × Array Dialect.Op × Nat)
          (emitArr budget body (sourceLevel :: scope) next acc : Nat × Array Dialect.Op × Nat)
  | _, _, .score _, _, next, acc =>
      (next, acc, next)
  | _, _, .sumCases (left := left) (right := right) (result := result) scrutinee onLeft onRight,
      scope, next, acc =>
      let (scrutineeLevel, acc, self) := emitArr budget scrutinee scope next acc
      let (leftResult, leftOps, next) := emitArr budget onLeft ((self + 1) :: scope) (self + 2) #[]
      let (rightResult, rightOps, next) := emitArr budget onRight (next :: scope) (next + 1) #[]
      (self,
        acc.push (.mk .codeCase [scrutineeLevel] result []
          [.mk (some left) leftOps.toList leftResult, .mk (some right) rightOps.toList rightResult]),
        next)
  | _, _, .superpose _ _, _, next, acc =>
      (next, acc, next)
  | _, _, .mem _ _, _, next, acc =>
      (next, acc, next)
  | _, _, .vmap (shape := shape) (argument := argument) (result := result) values body,
      scope, next, acc =>
      let (valuesLevel, acc, self) := emitArr budget values scope next acc
      let (bodyResult, bodyOps, final) := emitArr budget body ((self + 1) :: scope) (self + 2) #[]
      (self,
        acc.push (.mk .vmap [valuesLevel] (.tensor shape result) [] [.mk (some argument) bodyOps.toList bodyResult]),
        final)
  | _, _, .thunk _, _, next, acc =>
      (next, acc, next)
  | _, _, .force _, _, next, acc =>
      (next, acc, next)
  | _, _, .promote code, scope, next, acc =>
      match emitArrFix? budget code scope next acc with
      | some res => res
      | none => (emitArr budget code scope next acc : Nat × Array Dialect.Op × Nat)
  | _, _, .fail (result := result), _, next, acc =>
      (next, acc.push (.mk .fail [] result [] []), next + 1)
  | _, _, .fix _ _, _, next, acc =>
      (next, acc, next)
  | _, _, .foldM (element := element) (state := state) initial step rows, scope, next, acc =>
      if positional rows = true then
        let (initialLevel, acc, self) := emitArr budget initial scope next acc
        let (stepResult, stepOps, final) := emitArr budget step ((self + 4) :: (self + 5) :: scope) (self + 6) #[]
        (self + 1,
          (acc.push (.mk .unit [] .unit [] [])).push
            (.mk .shapeChain [initialLevel, self] state []
              [.mk (some (.product .unit (.product element state)))
                (.mk .second [self + 2] (.product element state) [] [] ::
                  .mk .first [self + 3] element [] [] ::
                  .mk .second [self + 3] state [] [] ::
                  stepOps.toList)
                stepResult]),
          final)
      else
        let (initialLevel, acc, next) := emitArr budget initial scope next acc
        let (rowsLevel, acc, self) := emitArr budget rows scope next acc
        let (stepResult, stepOps, final) := emitArr budget step ((self + 4) :: (self + 5) :: scope) (self + 6) #[]
        (self + 1,
          (acc.push (.mk .unit [] .unit [] [])).push
            (.mk .dataChain [rowsLevel, initialLevel, self] state []
              [.mk (some (.product .unit (.product element state)))
                (.mk .second [self + 2] (.product element state) [] [] ::
                  .mk .first [self + 3] element [] [] ::
                  .mk .second [self + 3] state [] [] ::
                  stepOps.toList)
                stepResult]),
          final)
  | _, _, .normalizeTotal _, _, next, acc =>
      (next, acc, next)
  | _, _, .roll (children := children) (fields := fields) (sort := sort) child, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .dataRoll [childLevel] (.data children fields sort) [] []), next + 1)
  | _, _, .unroll (layer := layer) child _, scope, next, acc =>
      let (childLevel, acc, next) := emitArr budget child scope next acc
      (next, acc.push (.mk .dataUnroll [childLevel] layer [] []), next + 1)
  | _, _, .fold (result := result) algebra tree _, scope, next, acc =>
      let (algebraLevel, acc, next) := emitArr budget algebra scope next acc
      let (treeLevel, acc, next) := emitArr budget tree scope next acc
      (next, acc.push (.mk .dataFold [algebraLevel, treeLevel] result [] []), next + 1)
  | _, _, .memRec _ _ _ _, _, next, acc =>
      (next, acc, next)
  | _, _, .rankFix _ _ _ _, _, next, acc =>
      (next, acc, next)

def emitArrRet? [Fusion.Fusions] (budget : Dialect.Loops) :
    {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → List Nat → Nat → Array Dialect.Op →
    Option (Nat × Array Dialect.Op × Nat)
  | _, _, .ret weights, scope, next, acc =>
      some (emitArr budget weights scope next acc)
  | _, _, _, _, _, _ => none

def emitArrFix? [Fusion.Fusions] (budget : Dialect.Loops) :
    {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → List Nat → Nat → Array Dialect.Op →
    Option (Nat × Array Dialect.Op × Nat)
  | _, _, .fix (state := state) (result := result) init body, scope, next, acc =>
      let (initLevel, acc, self) := emitArr budget init scope next acc
      let (stepResult, stepOps, final) :=
        emitArrStep budget body ((self + 1) :: 0 :: scope) (self + 2)
      some (self,
        acc.push (.mk .stateLoop [initLevel] result budget.attributes
          [.mk (some state) stepOps.toList stepResult]),
        final)
  | _, _, _, _, _, _ => none

def emitArrStep [Fusion.Fusions] (budget : Dialect.Loops) :
    {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → List Nat → Nat →
    Nat × Array Dialect.Op × Nat
  | _, _, .bind source _, scope, next =>
      (emitArr budget source scope next #[] : Nat × Array Dialect.Op × Nat)
  | _, _, _, _, next => (next, #[], next)
end

private theorem array_push_toArray (a : Array Dialect.Op) (xs : List Dialect.Op) (op : Dialect.Op) :
    (a ++ xs.toArray).push op = a ++ (xs ++ [op]).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem array_append_toArray (a : Array Dialect.Op) (xs ys : List Dialect.Op) :
    (a ++ xs.toArray) ++ ys.toArray = a ++ (xs ++ ys).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem array_push_singleton (a : Array Dialect.Op) (op : Dialect.Op) :
    a.push op = a ++ [op].toArray := by
  apply Array.toList_inj.mp
  simp

private theorem toList_toArray (xs : List Dialect.Op) : xs.toArray.toList = xs := rfl

private theorem array_empty_toArray_toList (xs : List Dialect.Op) :
    (#[] ++ xs.toArray).toList = xs := by
  simp

private def ArrAgrees [Fusion.Fusions] (budget : Dialect.Loops)
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  (∀ scope next acc, emitArr budget phrase scope next acc =
    ((emitUnchecked budget phrase scope next).1,
      acc ++ (emitUnchecked budget phrase scope next).2.1.toArray,
      (emitUnchecked budget phrase scope next).2.2)) ∧
  (∀ scope next acc, emitArrRet? budget phrase scope next acc =
    match (emissionUnchecked budget phrase).reading with
    | .ret weights =>
        let u := weights.run scope next
        some (u.1, acc ++ u.2.1.toArray, u.2.2)
    | _ => none) ∧
  (∀ scope next acc, emitArrFix? budget phrase scope next acc =
    match (emissionUnchecked budget phrase).reading with
    | .loop route =>
        let u := route.run scope next
        some (u.1, acc ++ u.2.1.toArray, u.2.2)
    | _ => none) ∧
  (∀ scope next, emitArrStep budget phrase scope next =
    let u := (emissionUnchecked budget phrase).reading.step.run scope next
    (u.1, u.2.1.toArray, u.2.2))

private theorem arrAgrees [Fusion.Fusions] (budget : Dialect.Loops)
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    ArrAgrees budget phrase := by
  induction phrase with
  | var _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | unit =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, array_push_singleton],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | atomEq _ _ leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, leftIH.1, rightIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | indexEq _ _ leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, leftIH.1, rightIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | indexArith _ _ _ leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, leftIH.1, rightIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | literal form value =>
      refine ⟨fun _ _ acc => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      cases form with
      | index _ =>
          simp only [emitArr, choir_emit, literalOps]
          congr 1
          congr 1
          apply Array.toList_inj.mp
          simp
      | _ =>
          simp only [emitArr, choir_emit, literalOps, array_push_singleton]
  | pair _ _ firstIH secondIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, firstIH.1, secondIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | projectFirst _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | projectSecond _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | inl _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | inr _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, scrutineeIH.1, leftIH.1, rightIH.1,
          array_empty_toArray_toList, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | lam _ bodyIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, bodyIH.1, array_empty_toArray_toList, array_push_singleton],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | app _ _ fnIH argIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, fnIH.1, argIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | ite _ _ _ condIH trueIH falseIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, condIH.1, trueIH.1, falseIH.1,
          array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | nullary op =>
      refine ⟨fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      cases op with
      | pi =>
          simp only [emitArr, choir_emit, nullaryOps, array_push_singleton]
          rfl
      | positions _ =>
          simp only [emitArr, choir_emit, nullaryOps, array_push_singleton]
  | unary _ _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | binary _ _ _ leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, leftIH.1, rightIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | reduce _ _ _ tensorIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, tensorIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | tabulate _ bodyIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, bodyIH.1, array_empty_toArray_toList, array_push_singleton],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | tensorIndex _ _ tensorIH indexIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, tensorIH.1, indexIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | dotGeneral _ _ _ _ _ lhsIH rhsIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, lhsIH.1, rhsIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | scatterAdd _ _ _ _ baseIH idxIH updIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, baseIH.1, idxIH.1, updIH.1,
          array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | argsNil =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | argsCons _ _ firstIH restIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, firstIH.1, restIH.1, array_append_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | ret _ valueIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, valueIH.1, array_push_toArray],
        fun _ _ _ => by simp only [emitArrRet?, choir_emit, valueIH.1],
        fun _ _ _ => rfl, fun _ _ => rfl⟩
  | prim primitive _ argsIH =>
      cases primitive with
      | uniform =>
          exact ⟨fun _ _ _ => by
            simp only [emitArr, choir_emit, primOps, argsIH.1, array_push_toArray],
            fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      | require req =>
          cases req with
          | positiveTotal _ =>
              exact ⟨fun _ _ _ => by
                simp only [emitArr, choir_emit, primOps, argsIH.1, array_push_toArray],
                fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | lift _ codeIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, codeIH.1],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | bind source _ sourceIH bodyIH =>
      refine ⟨fun scope next acc => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun scope next => ?_⟩
      · have hret := sourceIH.2.1 scope next acc
        have hsrc := sourceIH.1 scope next acc
        simp only [emitArr, choir_emit]
        cases hread : (emissionUnchecked budget source).reading with
        | ret weights =>
            rw [hread] at hret
            simp only [hret]
            split
            · simp only [array_push_toArray]
            · simp only [bodyIH.1, array_push_toArray, array_append_toArray]
        | _ =>
            rw [hread] at hret
            simp only [hret, hsrc, bodyIH.1, array_append_toArray]
      · simp only [emitArrStep, choir_emit, Reading.step, sourceIH.1, Array.empty_append]
  | score _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, scrutineeIH.1, leftIH.1, rightIH.1,
          array_empty_toArray_toList, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | superpose _ _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | mem _ _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | vmap _ _ valuesIH bodyIH =>
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, valuesIH.1, bodyIH.1,
          array_empty_toArray_toList, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | thunk _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | force _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | promote code codeIH =>
      refine ⟨fun scope next acc => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      have hfix := codeIH.2.2.1 scope next acc
      simp only [emitArr, choir_emit]
      cases hread : (emissionUnchecked budget code).reading with
      | loop route =>
          rw [hread] at hfix
          simp only [hfix]
      | _ =>
          rw [hread] at hfix
          simp only [hfix, codeIH.1]
  | fail =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, array_push_singleton],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | fix _ _ initIH bodyIH =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl,
        fun _ _ _ => by
          simp only [emitArrFix?, choir_emit, initIH.1, bodyIH.2.2.2,
            toList_toArray, array_push_toArray],
        fun _ _ => rfl⟩
  | foldM _ _ _ initialIH stepIH rowsIH =>
      refine ⟨fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      simp only [emitArr, choir_emit]
      split
      · simp only [initialIH.1, stepIH.1, array_empty_toArray_toList,
          array_push_toArray, List.append_assoc, List.singleton_append]
      · simp only [initialIH.1, rowsIH.1, stepIH.1, array_empty_toArray_toList,
          array_append_toArray, array_push_toArray, List.append_assoc, List.singleton_append]
  | normalizeTotal _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | roll _ childIH =>
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | unroll _ same childIH =>
      obtain ⟨rfl⟩ := same
      exact ⟨fun _ _ _ => by simp only [emitArr, choir_emit, childIH.1, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | fold _ _ same algebraIH treeIH =>
      obtain ⟨rfl⟩ := same
      exact ⟨fun _ _ _ => by
        simp only [emitArr, choir_emit, algebraIH.1, treeIH.1, array_append_toArray, array_push_toArray],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | memRec _ _ _ _ _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | rankFix _ _ _ _ _ _ _ =>
      exact ⟨fun _ _ _ => by simp [emitArr, choir_emit, outside],
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- `emitArr` agrees with `emitUnchecked`, appending operations directly onto `acc`. -/
theorem emitArr_eq (budget : Dialect.Loops) [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) (acc : Array Dialect.Op) :
    emitArr budget phrase scope next acc =
      ((emitUnchecked budget phrase scope next).1,
        acc ++ (emitUnchecked budget phrase scope next).2.1.toArray,
        (emitUnchecked budget phrase scope next).2.2) :=
  (arrAgrees budget phrase).1 scope next acc

/-- `emitUnchecked` through the array accumulator, as compiled code runs it. -/
def emitFast (budget : Dialect.Loops) [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    Lowered judgment × List Dialect.Op × Nat :=
  let (level, ops, next) := emitArr budget phrase scope next #[]
  (level, ops.toList, next)

@[csimp] theorem emit_eq_emitFast : @emitUnchecked = @emitFast := by
  funext budget fusions context judgment phrase scope next
  simp [emitFast, emitArr_eq]

/-- A bind of a returned value into a body a registered fusion reads emits the
value, then the fusion's operation on it. -/
theorem emit_bind_of_fused [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {bound result : Ty}
    {grade : Grade} (value : Val context bound) (body : Code (bound :: context) grade result)
    {fused : Fusion.Fused result} (found : Fusion.Fusions.fused? body = some fused)
    (scope : List Nat) (next : Nat) :
    emitUnchecked budget (.bind (.ret value) body) scope next =
      ((emitUnchecked budget value scope next).2.2,
        (emitUnchecked budget value scope next).2.1 ++
          [fused.op (emitUnchecked budget value scope next).1],
        (emitUnchecked budget value scope next).2.2 + 1) := by
  simp only [choir_emit, found]

/-- Only a `fix` reads as a loop. -/
private theorem read_loop [Fusion.Fusions] {context : Ctx} {judgment : Judgment} (budget : Dialect.Loops)
    (code : Phrase context judgment) (scope : List Nat) (next : Nat)
    (other : Nat × List Dialect.Op × Nat) :
    (match (emissionUnchecked budget code).reading with
      | .loop route => route.run scope next
      | _ => other) =
      if Fragment.IsFix code = true then emitStateLoop budget code scope next else other := by
  cases code <;>
    simp only [choir_emit, Fragment.IsFix, Reading.stateLoop, Bool.false_eq_true, ite_false,
      ite_true]
  all_goals repeat' first | rfl | (simp_all; done) | split at *

/-- `promote` lowers a `fix` as a state loop, and any other code as itself. -/
theorem emit_promote [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {result : Ty}
    (code : Phrase context (.code .sfin result)) (scope : List Nat) (next : Nat) :
    emitUnchecked budget (.promote code) scope next =
      if Fragment.IsFix code = true then emitStateLoop budget code scope next
      else emitUnchecked budget code scope next := by
  simp only [choir_emit]
  exact read_loop budget code scope next _

/-- A bind no registered fusion reads emits its source, then its body. -/
theorem emit_bind_of_miss [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {first result : Ty}
    {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result)
    (miss : Fusion.Fusions.fuses (.bind source body) = false) (scope : List Nat) (next : Nat) :
    emitUnchecked budget (.bind source body) scope next =
      ((emitUnchecked budget body ((emitUnchecked budget source scope next).1 :: scope)
          (emitUnchecked budget source scope next).2.2).1,
        (emitUnchecked budget source scope next).2.1 ++
          (emitUnchecked budget body ((emitUnchecked budget source scope next).1 :: scope)
            (emitUnchecked budget source scope next).2.2).2.1,
        (emitUnchecked budget body ((emitUnchecked budget source scope next).1 :: scope)
          (emitUnchecked budget source scope next).2.2).2.2) := by
  cases source with
  | ret weights =>
      cases found : Fusion.Fusions.fused? body with
      | none => simp only [choir_emit, found]
      | some fused => simp [Fusion.Fusions.fuses_ret, found] at miss
  | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)

/-- Lower a phrase, or refuse it.

A phrase lowers exactly when it is in the lowered fragment, `Lowerable`, and
`scope` names a level for every variable in its context. Every state loop it
holds runs as `budget` says: at most that many times within a bound, or until it
answers when exact. -/
def lower [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    Option (Lowered judgment × List Dialect.Op × Nat) :=
  if Fragment.Lowerable phrase = true ∧ context.length ≤ scope.length then
    some (emitUnchecked budget phrase scope next)
  else none

/-! ### What lowers

The guard is the whole answer, so both directions come out of `simp`. The
forward direction is the one the contract names: a program the user believes
is runnable is a program the lowering accepts. -/

/-- `lower` accepts exactly the runnable fragment, given a scope for the
context. -/
@[simp, trust_claim] theorem lower_isSome [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    (lower budget phrase scope next).isSome = true ↔
      (Fragment.Lowerable phrase = true ∧ context.length ≤ scope.length) := by
  simp [lower]

/-- Every lowered phrase lowers, given a scope as long as its context. -/
@[trust_claim] theorem lower_lowered [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (scope : List Nat) (next : Nat)
    (long : context.length ≤ scope.length) (lowered : phrase.lowered = true) :
    (lower budget phrase scope next).isSome = true :=
  (lower_isSome budget phrase scope next).mpr ⟨Fragment.lowerable_of_lowered phrase lowered, long⟩

/-- Nothing outside the fragment lowers. -/
@[trust_claim] theorem lower_not_lowerable [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment} (scope : List Nat) (next : Nat)
    (rejected : Fragment.Lowerable phrase = false) : lower budget phrase scope next = none := by
  simp [lower, rejected]

/-- A closed probability program's module: one region taking no argument,
holding every operation the program emits, yielding the program's result.

Numbering starts at one, not zero. Choir gives an operation's own result the
next value id before it enters that operation's regions, and the writer wraps
this region in a `church.program` operation whose result is the program's
value. That wrapper takes level zero, so the region's own operations begin at
one.

This is the strict loop-free entry: it lowers the code as written, so a program
with a thunk is refused here and lowers through `lowerWithin`. -/
def lowerModule [Fusion.Fusions] {result : Ty} (code : ⊢ Prob result) : Option Dialect.Module :=
  if code.lowered = true then
    let (level, ops, _) := emitUnchecked 0 code [] 1
    some { entry := .mk none ops level, result := result }
  else none

/-- A lowered closed program has a module. -/
@[trust_claim] theorem lowerModule_lowered [Fusion.Fusions] {result : Ty} (code : ⊢ Prob result)
    (lowered : code.lowered = true) : (lowerModule code).isSome = true := by
  simp [lowerModule, lowered]

/-- The module a runnable closed program lowers to, named rather than
destructured. A statement about `lowerModule code` has to transport through
`Module.result`; a statement about `moduleOf code` does not, because its result
type is the program's result type by construction. -/
def moduleOf [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty} (code : ⊢ Prob result) :
    Dialect.Module :=
  let emitted := emitUnchecked budget code [] 1
  { entry := .mk none emitted.2.1 emitted.1,
    result := result }

/-- The module an open program lowers to: its entry takes the program's one
argument at level one, and the body starts at level two. -/
def moduleAt [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) : Dialect.Module :=
  let emitted := emitUnchecked budget code [1] 2
  { entry := .mk (some argument) emitted.2.1 emitted.1,
    result := result }

/-- Structured explanation for why a `λCh` probability program could not be
lowered into Choir IR for compilation: either finite-region preparation refused
a construct (`.region reason`), or the prepared program falls outside the
supported executable fragment (`.unsupportedFragment`). -/
inductive LowerRefusal where
  | region : Dialect.Region.Refusal → LowerRefusal
  | unsupportedFragment
  deriving Repr, BEq, DecidableEq

def LowerRefusal.label : LowerRefusal → String
  | .region reason => reason.label
  | .unsupportedFragment => "unsupported-fragment"

/-- Translate a closed `λCh` sampler (`⊢ Prob result`) into a Choir IR module
ready for native or WebAssembly compilation under loop policy `budget`,
returning an explicit `LowerRefusal` diagnostic if any construct cannot be
lowered.

**Obligations.** Requires a `[Fusion.Fusions]` instance (supplied by
`RePPL.Choir.Lower.Fusion.Default`). The program `code` must pass region
preparation and the lowerable-fragment guard (`Fragment.Lowerable`), otherwise
lowering returns `.error (.region _)` or `.error .unsupportedFragment`.

**Surface spelling.** Called directly for IR inspection
(`lowerWithinResult 128 mySampler`) or indirectly via
`Church.Sampler.compileClosed`. -/
@[api execution]
def lowerWithinResult [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty} (code : ⊢ Prob result) :
    Except LowerRefusal Dialect.Module :=
  match Dialect.Region.prepareRegions code with
  | .error reason => .error (.region reason)
  | .ok prepared =>
      if Fragment.Lowerable prepared = true then .ok (moduleOf budget prepared)
      else .error .unsupportedFragment

/-- Translate a parameterized `λCh` sampler taking one input argument
(`[argument] ⊢ Prob result`) into a Choir IR module under loop policy `budget`,
returning an explicit `LowerRefusal` diagnostic if any construct cannot be
lowered.

**Obligations.** Requires `[Fusion.Fusions]`, region preparation, and
`Fragment.Lowerable`. Programs taking multiple parameters are packed into one
product argument via `Church.Sampler.compileAt`.

**Surface spelling.** Called directly for IR inspection
(`lowerWithinAtResult 128 exactAt`) or indirectly via
`Church.Sampler.compileOpen`. -/
@[api execution]
def lowerWithinAtResult [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) : Except LowerRefusal Dialect.Module :=
  match Dialect.Region.prepareRegions code with
  | .error reason => .error (.region reason)
  | .ok prepared =>
      if Fragment.Lowerable prepared = true then .ok (moduleAt budget prepared)
      else .error .unsupportedFragment

/-- Lower a closed `λCh` sampler (`⊢ Prob result`) into a Choir IR module under
loop policy `budget`, returning `none` if lowering is refused.

Convenience wrapper discarding the `LowerRefusal` payload of
`lowerWithinResult`. -/
def lowerWithin [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty} (code : ⊢ Prob result) :
    Option Dialect.Module :=
  (lowerWithinResult budget code).toOption

/-- Lower a single-argument `λCh` sampler (`[argument] ⊢ Prob result`) into a
Choir IR module under loop policy `budget`, returning `none` if lowering is
refused.

Convenience wrapper discarding the `LowerRefusal` payload of
`lowerWithinAtResult`. -/
def lowerWithinAt [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) : Option Dialect.Module :=
  (lowerWithinAtResult budget code).toOption

/-- A lowerable closed program has a module at every budget. -/
@[trust_claim] theorem lowerWithin_lowerable [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty}
    (code : ⊢ Prob result) (lowerable : Fragment.Lowerable code = true) :
    (lowerWithin budget code).isSome = true := by
  have prepared : Fragment.Lowerable (Thunk.prepare code) = true :=
    (Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable
  simp [lowerWithin, lowerWithinResult, Dialect.Region.prepareRegions_of_lowerable prepared,
    Thunk.prepare_of_lowerable lowerable, lowerable, Except.toOption, Option.isSome_some]

end RePPL.Choir.Lower

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
