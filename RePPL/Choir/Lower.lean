import RePPL.Choir.Dialect
import RePPL.Choir.Fragment
import RePPL.Choir.Region
import RePPL.Choir.Thunk
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The lowering from lambda-Ch's runnable fragment to the `church` dialect.

`emit` is one recursion over `Phrase`, so it ranges over every context and
judgment at once and names its structural argument, exactly as `admitted`,
`size`, and `eval` do. It carries two pieces of state:

* `scope`, which sends a de Bruijn index to the SSA level holding that
  variable's value. The list parallels the typing context, so its head is the
  innermost binder;
* `next`, the level the next value produced will occupy. Choir numbers values
  globally across a module rather than per region, so one counter threads
  through the whole recursion and never resets.

`emit` is total, and `lower` is `emit` behind one guard: a phrase lowers when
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

namespace RePPL.Choir

open RePPL.Ch
open RePPL.Distributions

/-- What lowering a phrase of each judgment yields: a level for a value, a
level for a computation's result, and a level per argument for a tuple. -/
@[implicit_reducible] def Lowered : Judgment → Type
  | .val _ => Nat
  | .code _ _ => Nat
  | .args _ => List Nat

/-- What `emit` yields outside the runnable fragment.

`lower` never reaches it, because the guard rejects the phrase first. It is
here because `emit` is total, and a total function has to say something
everywhere. -/
def outside (next : Nat) : Nat × List Op × Nat := (next, [], next)

/-- The numerator and denominator attributes of a rational literal. The IR
keeps the literal exact as the two integers it is, and the writer rounds it
once, to the double the container carries. -/
def rational (value : Rat) : List (String × Attr) :=
  [("num", .int value.num), ("den", .int (value.den : Int))]

/-- The operation that applies a real function. It stands apart from `emit`
so that `emit`'s `realFn` arm holds no `match`, which keeps that arm one
equation. Both helpers are `simp` lemmas, so `simp [emit]`
at a known function or primitive reaches the operation as it did when `emit`
named it. -/
@[simp] def realMnemonic : RealFunction → Mnemonic
  | .exp => .realExp
  | .log => .realLog
  | .sqrt => .realSqrt
  | .pi => .realPi

/-- A categorical draw's attributes. A marked draw carries `positive`, so the
native code refuses the call unless every floating weight is finite and
nonnegative and their serial floating sum is finite and strictly positive. An
unmarked draw carries none and lowers as it always did. -/
@[simp] def categoricalAttributes : Bool → List (String × Attr)
  | true => [("positive", .bool true)]
  | false => []

/-- The operations that draw from a primitive, after its arguments. They stand
apart from `emit` for the same reason as `realMnemonic`: `emit`'s `prim` arm then
binds the primitive as a variable, and a primitive added later must name its
operation here. -/
@[simp] def primOps : Prim → List Nat → List Op → Nat → Nat × List Op × Nat
  | .uniform, argumentLevels, argumentOps, next =>
      (next, argumentOps ++ [.mk .uniform argumentLevels Prim.uniform.result [] []], next + 1)
  | .categorical count _ positive, argumentLevels, argumentOps, next =>
      (next, argumentOps ++
        [.mk .categorical argumentLevels (.index [count]) (categoricalAttributes positive) []],
        next + 1)

/-- The operations of a nullary constant, beside `emit` for the reason
`realMnemonic` is. `real_pi` is the constant function and ignores its one
operand, so a real zero feeds it. -/
@[simp] def nullaryOps : {result : Ty} → NullaryOp result → Nat → Nat × List Op × Nat
  | _, .positivePi, next =>
      (next + 1, [.mk .real [] .real (rational 0) [], .mk .realPi [next] .positive [] []],
        next + 2)

/-- The coordinates of an index, one natural per axis, outermost first. -/
def indexCoordinates : (shape : Shape) → Shape.Index shape → List Nat
  | [], _ => []
  | _ :: rest, (coordinate, tail) => coordinate.val :: indexCoordinates rest tail

/-- An index has one coordinate per axis. -/
theorem indexCoordinates_length : (shape : Shape) → (value : Shape.Index shape) →
    (indexCoordinates shape value).length = shape.length
  | [], _ => by simp only [indexCoordinates, List.length_nil]
  | _ :: rest, (_, tail) => by
      simp only [indexCoordinates, List.length_cons, indexCoordinates_length rest tail]

/-- The operation that writes one natural, as the `nat` arm of `emit` does. -/
def naturalOp (value : Nat) : Op :=
  .mk .natural [] .nat [("value", .int (value : Int))] []

/-- A rational as one attribute, the array of its numerator and denominator,
which is how a tensor literal's entry carries what `rational` writes as two
named attributes. -/
def rationalAttr (value : Rat) : Attr :=
  .array [.int value.num, .int (value.den : Int)]

/-- One attribute array per curried axis, with a typed encoder at each leaf. -/
def tensorAttributes {α : Type} (encode : α → Attr) :
    (shape : Shape) → Shape.Curried shape α → Attr
  | [], value => encode value
  | extent :: rest, tensor =>
      .array ((List.finRange extent).map fun coordinate =>
        tensorAttributes encode rest (tensor coordinate))

/-- A literal entry's recursive payload: coordinates in axis order, products
left then right, and nested tensors with one array per axis. -/
def scalarAttr : {ty : Ty} → (kind : LiteralType ty) → kind.Carrier → Attr
  | _, .bool, value => .bool value
  | _, .nat, value => .int (value : Int)
  | _, .real, value => rationalAttr value
  | _, .nnreal, value => rationalAttr value.val
  | _, .positive, value => rationalAttr value.val
  | _, .unitInterval, value => rationalAttr value.value.val
  | _, .index shape, value => .array ((indexCoordinates shape value).map fun (n : Nat) => .int (n : Int))
  | _, .product left right, value => .array [scalarAttr left value.1, scalarAttr right value.2]
  | _, .tensor shape element, value => tensorAttributes (scalarAttr element) shape value

/-- A tensor's typed entries, one array per axis, outermost first. -/
def tensorEntries {ty : Ty} (kind : LiteralType ty) :
    (shape : Shape) → Shape.Curried shape kind.Carrier → Attr :=
  tensorAttributes (scalarAttr kind)

/-- The operations of a literal, beside `emit` for the reason `realMnemonic`
is. An index writes its coordinates at `next` onwards, one level each, and the
`index` after them reads those levels back. A tensor is one `tensor` that
carries its entries. -/
@[simp] def literalOps : {ty : Ty} → (form : LiteralForm ty) → form.kind.Carrier → Nat →
    Nat × List Op × Nat
  | _, .index shape, value, next =>
      (next + shape.length,
        (indexCoordinates shape value).map naturalOp ++
          [.mk .index (List.range' next shape.length) (.index shape) [] []],
        next + shape.length + 1)
  | _, .tensor shape (element := element) kind, value, next =>
      (next, [.mk .tensor [] (.tensor shape element) [("entries", tensorEntries kind shape value)] []],
        next + 1)

section Emit

-- The attempt budget every `church.loop` of one lowering carries.
variable (budget : Nat)

/-- Emit a phrase's operations.

`termination_by structural` names the phrase, so a closed program's lowering
reduces by `rfl` and the pinned modules below are checkable by `decide`. -/
def emit : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → (scope : List Nat) → (next : Nat) →
    Lowered judgment × List Op × Nat
  | _, _, .var bound, scope, next => (scope.getD (varIndex bound) 0, [], next)
  | _, _, .unit, _, next =>
      (next, [.mk .unit [] .unit [] []], next + 1)
  | _, _, .bool value, _, next =>
      (next, [.mk .boolean [] .bool [("value", .bool value)] []], next + 1)
  | _, _, .atom value, _, next =>
      (next, [.mk .atom [] .atom [("value", .string value)] []], next + 1)
  | _, _, .atomEq left right, scope, next =>
      let (leftLevel, leftOps, next) := emit left scope next
      let (rightLevel, rightOps, next) := emit right scope next
      (next, leftOps ++ rightOps ++
        [.mk .atomEq [leftLevel, rightLevel] .bool [] []], next + 1)
  | _, _, .indexEq left right, scope, next =>
      let (leftLevel, leftOps, next) := emit left scope next
      let (rightLevel, rightOps, next) := emit right scope next
      (next, leftOps ++ rightOps ++
        [.mk .indexEq [leftLevel, rightLevel] .bool [] []], next + 1)
  | _, _, .indexArith (n := n) op left right, scope, next =>
      let (leftLevel, leftOps, next) := emit left scope next
      let (rightLevel, rightOps, next) := emit right scope next
      (next, leftOps ++ rightOps ++
        [.mk (Mnemonic.indexArith op) [leftLevel, rightLevel] (Checked n) [] []], next + 1)
  | _, _, .literal form value, _, next => literalOps form value next
  | _, _, .nat value, _, next =>
      (next, [.mk .natural [] .nat [("value", .int (value : Int))] []], next + 1)
  | _, _, .real value, _, next =>
      (next, [.mk .real [] .real (rational value) []], next + 1)
  | _, _, .nnrat value, _, next =>
      (next, [.mk .nonnegative [] .nnreal (rational value.val) []], next + 1)
  | _, _, .positive value, _, next =>
      (next, [.mk .positive [] .positive (rational value.val) []], next + 1)
  | _, _, .interval value, _, next =>
      (next, [.mk .interval [] .unitInterval (rational value.value.val) []], next + 1)
  | _, _, .pair (left := left) (right := right) first second, scope, next =>
      let (firstLevel, firstOps, next) := emit first scope next
      let (secondLevel, secondOps, next) := emit second scope next
      (next, firstOps ++ secondOps ++
        [.mk .pair [firstLevel, secondLevel] (.product left right) [] []], next + 1)
  | _, _, .projectFirst (left := left) child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++ [.mk .first [childLevel] left [] []], next + 1)
  | _, _, .projectSecond (right := right) child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++ [.mk .second [childLevel] right [] []], next + 1)
  | _, _, .inl (left := left) (right := right) child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++
        [.mk .inl [childLevel] (.sum left right) [] []], next + 1)
  | _, _, .inr (left := left) (right := right) child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++
        [.mk .inr [childLevel] (.sum left right) [] []], next + 1)
  | _, _, .valueSumCases (left := left) (right := right) (result := result)
      scrutinee onLeft onRight, scope, next =>
      let (scrutineeLevel, scrutineeOps, self) := emit scrutinee scope next
      let (leftResult, leftOps, next) := emit onLeft ((self + 1) :: scope) (self + 2)
      let (rightResult, rightOps, next) := emit onRight (next :: scope) (next + 1)
      (self, scrutineeOps ++
        [.mk .valueCase [scrutineeLevel] result []
          [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]],
        next)
  | _, _, .lam (argument := argument) (result := result) body, scope, next =>
      let (bodyResult, bodyOps, final) := emit body ((next + 1) :: scope) (next + 2)
      (next, [.mk .lam [] (.arrow argument result) []
        [.mk (some argument) bodyOps bodyResult]], final)
  | _, _, .app (result := result) function argument, scope, next =>
      let (functionLevel, functionOps, next) := emit function scope next
      let (argumentLevel, argumentOps, next) := emit argument scope next
      (next, functionOps ++ argumentOps ++
        [.mk .app [functionLevel, argumentLevel] result [] []], next + 1)
  | _, _, .ite (result := result) condition onTrue onFalse, scope, next =>
      let (conditionLevel, conditionOps, next) := emit condition scope next
      let (trueLevel, trueOps, next) := emit onTrue scope next
      let (falseLevel, falseOps, next) := emit onFalse scope next
      (next, conditionOps ++ trueOps ++ falseOps ++
        [.mk .select [conditionLevel, trueLevel, falseLevel] result [] []], next + 1)
  | _, _, .binary (result := result) op left right, scope, next =>
      let (leftLevel, leftOps, next) := emit left scope next
      let (rightLevel, rightOps, next) := emit right scope next
      (next, leftOps ++ rightOps ++
        [.mk (Mnemonic.binary op) [leftLevel, rightLevel] result [] []], next + 1)
  | _, _, .nullary op, _, next => nullaryOps op next
  | _, _, .unary (result := result) op child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++ [.mk (Mnemonic.unary op) [childLevel] result [] []], next + 1)
  | _, _, .reduce (element := element) op _ tensor, scope, next =>
      let (tensorLevel, tensorOps, next) := emit tensor scope next
      (next, tensorOps ++ [.mk (Mnemonic.reduction op) [tensorLevel] element [] []], next + 1)
  | _, _, .tabulate (shape := shape) (element := element) body, scope, next =>
      let (bodyResult, bodyOps, final) := emit body ((next + 1) :: scope) (next + 2)
      (next, [.mk .tabulate [] (.tensor shape element) []
        [.mk (some (.index shape)) bodyOps bodyResult]], final)
  | _, _, .tensorIndex (element := element) tensor index, scope, next =>
      let (tensorLevel, tensorOps, next) := emit tensor scope next
      let (indexLevel, indexOps, next) := emit index scope next
      (next, tensorOps ++ indexOps ++
        [.mk .tensorIndex [tensorLevel, indexLevel] element [] []], next + 1)
  | _, _, .listNil (element := element), _, next =>
      (next, [.mk .listNil [] (.list element) [] []], next + 1)
  | _, _, .listCons (element := element) head tail, scope, next =>
      let (headLevel, headOps, next) := emit head scope next
      let (tailLevel, tailOps, next) := emit tail scope next
      (next, headOps ++ tailOps ++
        [.mk .listCons [headLevel, tailLevel] (.list element) [] []], next + 1)
  | _, _, .listView (element := element) child, scope, next =>
      let (childLevel, childOps, next) := emit child scope next
      (next, childOps ++
        [.mk .listView [childLevel] (.sum .unit (.product element (.list element))) [] []], next + 1)
  | _, _, .listFold (result := result) step initial values, scope, next =>
      let (stepLevel, stepOps, next) := emit step scope next
      let (initialLevel, initialOps, next) := emit initial scope next
      let (valuesLevel, valuesOps, next) := emit values scope next
      (next, stepOps ++ initialOps ++ valuesOps ++
        [.mk .listFold [stepLevel, initialLevel, valuesLevel] result [] []], next + 1)
  | _, _, .argsNil, _, next => ([], [], next)
  | _, _, .argsCons first rest, scope, next =>
      let (firstLevel, firstOps, next) := emit first scope next
      let (restLevels, restOps, next) := emit rest scope next
      (firstLevel :: restLevels, firstOps ++ restOps, next)
  | _, _, .ret (result := result) value, scope, next =>
      let (valueLevel, valueOps, next) := emit value scope next
      (next, valueOps ++ [.mk .ret [valueLevel] result [] []], next + 1)
  | _, _, .realFn function argument, scope, next =>
      let (argumentLevel, argumentOps, next) := emit argument scope next
      (next, argumentOps ++ [.mk (realMnemonic function) [argumentLevel] .real [] []], next + 1)
  | _, _, .prim primitive arguments, scope, next =>
      let (argumentLevels, argumentOps, next) := emit arguments scope next
      primOps primitive argumentLevels argumentOps next
  | _, _, .lift _, _, next => outside next
  | _, _, .bind (first := first) source body, scope, next =>
      match source with
      | .ret weights =>
          let (weightsLevel, weightsOps, afterWeights) := emit weights scope next
          match Categorical.tail? body with
          | some tail =>
              (afterWeights, weightsOps ++
                [.mk .categorical [weightsLevel] (.index [tail.count]) [] []], afterWeights + 1)
          | none =>
              let sourceOps := weightsOps ++ [.mk .ret [weightsLevel] first [] []]
              let (bodyLevel, bodyOps, final) := emit body (afterWeights :: scope) (afterWeights + 1)
              (bodyLevel, sourceOps ++ bodyOps, final)
      | source =>
          let (sourceLevel, sourceOps, next) := emit source scope next
          let (bodyLevel, bodyOps, next) := emit body (sourceLevel :: scope) next
          (bodyLevel, sourceOps ++ bodyOps, next)
  | _, _, .score _, _, next => outside next
  | _, _, .normalize _, _, next => outside next
  | _, _, .sumCases (left := left) (right := right) (result := result)
      scrutinee onLeft onRight, scope, next =>
      let (scrutineeLevel, scrutineeOps, self) := emit scrutinee scope next
      let (leftResult, leftOps, next) := emit onLeft ((self + 1) :: scope) (self + 2)
      let (rightResult, rightOps, next) := emit onRight (next :: scope) (next + 1)
      (self, scrutineeOps ++
        [.mk .codeCase [scrutineeLevel] result []
          [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]],
        next)
  | _, _, .superpose _ _, _, next => outside next
  | _, _, .mem _ _, _, next => outside next
  | _, _, .vmap (shape := shape) (argument := argument) (result := result)
      values body, scope, next =>
      let (valuesLevel, valuesOps, self) := emit values scope next
      let (bodyResult, bodyOps, final) := emit body ((self + 1) :: scope) (self + 2)
      (self, valuesOps ++
        [.mk .vmap [valuesLevel] (.tensor shape result) []
          [.mk (some argument) bodyOps bodyResult]], final)
  | _, _, .thunk _, _, next => outside next
  | _, _, .force (grade := grade) (result := result) value, scope, next =>
      match value with
      | .app (argument := state) chain start =>
          match chain with
          | .listFold (element := element) cons _ values =>
              match cons with
              | .lam cons =>
                  match cons with
                  | .lam cons =>
                      match cons with
                      | .lam cons =>
                          match cons with
                          | .thunk body =>
                              match grade, body with
                              | _, .bind step _ =>
                                  let (valuesLevel, valuesOps, next) := emit values scope next
                                  let (startLevel, startOps, self) := emit start scope next
                                  let (stepResult, stepOps, final) :=
                                    emit step ((self + 3) :: 0 :: (self + 2) :: scope) (self + 4)
                                  (self, valuesOps ++ startOps ++
                                    [.mk .listIterate [startLevel, valuesLevel] result []
                                      [.mk (some (.product element state))
                                        (.mk .first [self + 1] element [] [] ::
                                          .mk .second [self + 1] state [] [] :: stepOps)
                                        stepResult]], final)
                              | _, _ => outside next
                          | _ => outside next
                      | _ => outside next
                  | _ => outside next
              | _ => outside next
          | _ => outside next
      | _ => outside next
  | _, _, .recur (grade := grade) (result := result) body, scope, next =>
      match grade, body with
      | _, .bind source _ =>
          let (sourceLevel, sourceOps, final) := emit source (0 :: scope) (next + 1)
          (next, [.mk .loop [] result [("bound", .int budget)] [.mk none sourceOps sourceLevel]],
            final)
      | _, _ => outside next
termination_by structural _ _ phrase => phrase

end Emit

/-- The protected-body reader is the hit partition used by the call view. -/
theorem emit_bind_of_tail (budget : Nat) {context : Ctx} {bound result : Ty} {grade : Grade}
    (weights : Val context bound) (body : Code (bound :: context) grade result)
    (tail : Categorical.Tail body) (found : Categorical.tail? body = some tail)
    (scope : List Nat) (next : Nat) :
    emit budget (.bind (.ret weights) body) scope next =
      ((emit budget weights scope next).2.2,
       (emit budget weights scope next).2.1 ++
         [.mk .categorical [(emit budget weights scope next).1] (.index [tail.count]) [] []],
       (emit budget weights scope next).2.2 + 1) := by
  simp only [emit, found]

/-- A checked library call emits the existing fused operation after its weights. -/
@[trust_claim] theorem emit_categorical_call (budget : Nat) {context : Ctx} {count : Nat}
    [NeZero count] (weights : Val context (.tensor [count] .nnreal))
    (scope : List Nat) (next : Nat) :
    emit budget (Categorical.code count weights) scope next =
      ((emit budget weights scope next).2.2,
       (emit budget weights scope next).2.1 ++
         [.mk .categorical [(emit budget weights scope next).1] (.index [count]) [] []],
       (emit budget weights scope next).2.2 + 1) := by
  obtain ⟨tail, found⟩ := Option.isSome_iff_exists.mp
    (Categorical.tail?_beneath (count := count) (context := context))
  have sameCount : tail.count = count := by
    have same := tail.sameResult
    exact (List.cons.inj (Ty.index.inj same)).1.symm
  simp only [Categorical.code, emit, found, sameCount]

/-- Both source presentations supply exactly the same native compilation input. -/
@[trust_claim] theorem emit_categorical_primitive (budget : Nat) {context : Ctx} {count : Nat}
    [NeZero count] (weights : Val context (.tensor [count] .nnreal)) (scope : List Nat) (next : Nat) :
    emit budget (Categorical.code count weights) scope next =
      emit budget (Code.categorical weights) scope next := by
  rw [emit_categorical_call]
  simp only [Code.categorical, emit, primOps, categoricalAttributes, List.append_nil]

/-- A view miss preserves ordinary source/body sequencing. -/
theorem emit_bind_of_miss (budget : Nat) {context : Ctx} {first result : Ty}
    {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result)
    (miss : Categorical.call? (.bind source body) = none) (scope : List Nat) (next : Nat) :
    emit budget (.bind source body) scope next =
      ((emit budget body ((emit budget source scope next).1 :: scope)
          (emit budget source scope next).2.2).1,
       (emit budget source scope next).2.1 ++
         (emit budget body ((emit budget source scope next).1 :: scope)
           (emit budget source scope next).2.2).2.1,
       (emit budget body ((emit budget source scope next).1 :: scope)
         (emit budget source scope next).2.2).2.2) := by
  cases source with
  | ret weights =>
      cases found : Categorical.tail? body with
      | none => simp only [emit, found]
      | some tail => simp [Categorical.call?, found] at miss
  | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)

/-- Lower a phrase, or refuse it.

A phrase lowers exactly when it is in the lowered fragment, `Lowerable`, and
`scope` names a level for every variable in its context. Every guarded loop it
holds tries its attempt at most `budget` times. -/
def lower (budget : Nat) {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (scope : List Nat) (next : Nat) : Option (Lowered judgment × List Op × Nat) :=
  if Lowerable phrase = true ∧ context.length ≤ scope.length then
    some (emit budget phrase scope next)
  else
    none

/-! ### What lowers

The guard is the whole answer, so both directions come out of `simp`. The
forward direction is the one the contract names: a program the user believes
is runnable is a program the lowering accepts. -/

/-- `lower` accepts exactly the runnable fragment, given a scope for the
context. -/
@[simp, trust_claim] theorem lower_isSome (budget : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) :
    (lower budget phrase scope next).isSome = true ↔
      (Lowerable phrase = true ∧ context.length ≤ scope.length) := by
  simp [lower]

/-- Every lowered phrase lowers, given a scope as long as its context. -/
@[trust_claim] theorem lower_lowered (budget : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat)
    (long : context.length ≤ scope.length) (lowered : phrase.lowered = true) :
    (lower budget phrase scope next).isSome = true :=
  (lower_isSome budget phrase scope next).mpr ⟨lowerable_of_lowered phrase lowered, long⟩

/-- Nothing outside the fragment lowers. -/
@[trust_claim] theorem lower_not_lowerable (budget : Nat) {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (scope : List Nat) (next : Nat)
    (rejected : Lowerable phrase = false) : lower budget phrase scope next = none := by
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
def lowerModule {result : Ty} (code : ⊢ Prob result) : Option Module :=
  if code.lowered = true then
    let (level, ops, _) := emit 0 code [] 1
    some { entry := .mk none ops level, result := result }
  else
    none

/-- A lowered closed program has a module. -/
@[trust_claim] theorem lowerModule_lowered {result : Ty} (code : ⊢ Prob result)
    (lowered : code.lowered = true) : (lowerModule code).isSome = true := by
  simp [lowerModule, lowered]

/-- The module a runnable closed program lowers to, named rather than
destructured. A statement about `lowerModule code` has to transport through
`Module.result`; a statement about `moduleOf code` does not, because its result
type is the program's result type by construction. -/
def moduleOf (budget : Nat) {result : Ty} (code : ⊢ Prob result) : Module :=
  { entry := .mk none (emit budget code [] 1).2.1 (emit budget code [] 1).1, result := result }

/-- The module an open program lowers to: its entry takes the program's one
argument at level one, and the body starts at level two. -/
def moduleAt (budget : Nat) {argument result : Ty} (code : [argument] ⊢ Prob result) :
    Module :=
  { entry := .mk (some argument) (emit budget code [1] 2).2.1 (emit budget code [1] 2).1,
    result := result }

/-- A closed probability program with guarded loops, each trying its attempt
at most `budget` times. Statically known thunks are inlined first
(`Thunk.prepare`), and code the fragment already holds is lowered as written. A
program refused that way has its regions rewritten to their samplers first, when
it can (`Region.prepareRegions`). `lowerModule` is the loop-free case: lowered
code holds no loop, so no budget reaches its module. -/
def lowerWithin (budget : Nat) {result : Ty} (code : ⊢ Prob result) : Option Module :=
  let code := Region.prepareRegions code
  if Lowerable code = true then some (moduleOf budget code) else none

/-- An open probability program in one argument, with guarded loops. Its entry
region takes the argument as its block argument: the argument spends level one,
after the `church.program` operation the writer wraps the entry in, and the
program's one variable reads it there. Statically known thunks are inlined
first, and regions rewritten where that is refused, as in `lowerWithin`. -/
def lowerWithinAt (budget : Nat) {argument result : Ty} (code : [argument] ⊢ Prob result) :
    Option Module :=
  let code := Region.prepareRegions code
  if Lowerable code = true then some (moduleAt budget code) else none

/-- A lowerable closed program has a module at every budget. -/
@[trust_claim] theorem lowerWithin_lowerable (budget : Nat) {result : Ty} (code : ⊢ Prob result)
    (lowerable : Lowerable code = true) : (lowerWithin budget code).isSome = true := by
  have prepared : Lowerable (Thunk.prepare code) = true :=
    (Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable
  simp [lowerWithin, Region.prepareRegions_of_lowerable prepared,
    Thunk.prepare_of_lowerable lowerable, lowerable]

end RePPL.Choir
