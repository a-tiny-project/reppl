module

public import RePPL.Ch.Meaning.Safe.Constructs
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

section Rules

variable {context : Syntax.Core.Ctx} {region : Region context}

/-! ### Readings on a region

The value constructs read on any region as they read everywhere: each reads
its children on the same region at the same point. -/

/-- A variable on a region reads its environment's entry. -/
@[trust_claim] theorem varOn_apply {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty)
    (safe : Safe (Syntax.Core.Phrase.var boundVar) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.var boundVar) region safe point =
      Space.Types.lookup boundVar point.val :=
  (rfl)

/-- A left injection on a region injects its child's meaning there. -/
@[trust_claim] theorem inlOn_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val left))
    (safe : Safe (Syntax.Core.Phrase.inl (right := right) child) region)
    (childSafe : Safe child region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.inl (right := right) child) region safe point =
      Sum.inl (meaningOn child region childSafe point) :=
  (rfl)

/-- A right injection on a region injects its child's meaning there. -/
@[trust_claim] theorem inrOn_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.inr (left := left) child) region)
    (childSafe : Safe child region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.inr (left := left) child) region safe point =
      Sum.inr (meaningOn child region childSafe point) :=
  (rfl)

/-- A pair on a region pairs its components' meanings there. -/
@[trust_claim] theorem pairOn_apply {left right : Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val left))
    (second : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.pair first second) region) (firstSafe : Safe first region)
    (secondSafe : Safe second region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.pair first second) region safe point =
      (meaningOn first region firstSafe point, meaningOn second region secondSafe point) :=
  (rfl)

/-- A first projection on a region is the first component of its pair's meaning. -/
@[trust_claim] theorem projectFirstOn_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right)))
    (safe : Safe (Syntax.Core.Phrase.projectFirst child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.projectFirst child) region safe point =
      (meaningOn child region childSafe point).1 :=
  (rfl)

/-- A second projection on a region is the second component of its pair's meaning. -/
@[trust_claim] theorem projectSecondOn_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right)))
    (safe : Safe (Syntax.Core.Phrase.projectSecond child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.projectSecond child) region safe point =
      (meaningOn child region childSafe point).2 :=
  (rfl)

/-- The unit literal on a region is the unit point. -/
@[trust_claim] theorem unitOn_apply
    (safe : Safe (Syntax.Core.Phrase.unit (context := context)) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.unit (context := context)) region safe point = () :=
  (rfl)

/-- A boolean literal on a region is its value. -/
@[trust_claim] theorem boolOn_apply (value : Bool)
    (safe : Safe (Syntax.Core.Phrase.bool (context := context) value) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.bool (context := context) value) region safe point = value :=
  (rfl)

/-- An atom literal on a region is its value. -/
@[trust_claim] theorem atomOn_apply (value : String)
    (safe : Safe (Syntax.Core.Phrase.atom (context := context) value) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.atom (context := context) value) region safe point = value :=
  (rfl)

/-- A natural literal on a region is its value. -/
@[trust_claim] theorem natOn_apply (value : Nat)
    (safe : Safe (Syntax.Core.Phrase.nat (context := context) value) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.nat (context := context) value) region safe point = value :=
  (rfl)

@[trust_claim] theorem literalOn_apply {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier)
    (safe : Safe (Syntax.Core.Phrase.literal (context := context) form value) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.literal (context := context) form value) region safe point =
      Space.Values.literalPoint form value :=
  (rfl)

/-- A nullary operation on a region is its value. -/
@[trust_claim] theorem nullaryOn_apply {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result)
    (safe : Safe (Syntax.Core.Phrase.nullary (context := context) op) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.nullary (context := context) op) region safe point =
      Space.Operations.nullaryValue op :=
  (rfl)

/-- An atom comparison on a region compares its operands' meanings there. -/
@[trust_claim] theorem atomEqOn_apply (left : Syntax.Core.Phrase context (.val .atom))
    (right : Syntax.Core.Phrase context (.val .atom))
    (safe : Safe (Syntax.Core.Phrase.atomEq left right) region) (leftSafe : Safe left region)
    (rightSafe : Safe right region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.atomEq left right) region safe point =
      Space.Atoms.atomEq
        (meaningOn left region leftSafe point, meaningOn right region rightSafe point) :=
  (rfl)

/-- An index comparison on a region compares its operands' meanings there. -/
@[trust_claim] theorem indexEqOn_apply {shape : Syntax.Type.Shape}
    (left : Syntax.Core.Phrase context (.val (.index shape)))
    (right : Syntax.Core.Phrase context (.val (.index shape)))
    (safe : Safe (Syntax.Core.Phrase.indexEq left right) region) (leftSafe : Safe left region)
    (rightSafe : Safe right region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.indexEq left right) region safe point =
      Space.Atoms.indexEq shape
        (meaningOn left region leftSafe point, meaningOn right region rightSafe point) :=
  (rfl)

/-- Index arithmetic on a region combines its operands' meanings there. -/
@[trust_claim] theorem indexArithOn_apply {n m : Nat} (op : Syntax.Core.IndexArith)
    (left : Syntax.Core.Phrase context (.val (.index [n])))
    (right : Syntax.Core.Phrase context (.val (.index [m])))
    (safe : Safe (Syntax.Core.Phrase.indexArith op left right) region) (leftSafe : Safe left region)
    (rightSafe : Safe right region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.indexArith op left right) region safe point =
      Space.Atoms.indexArith op
        (meaningOn left region leftSafe point, meaningOn right region rightSafe point) :=
  (rfl)

/-- A binary operation on a region applies its value to its operands' meanings there. -/
@[trust_claim] theorem binaryOn_apply {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) (first : Syntax.Core.Phrase context (.val left))
    (second : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.binary op first second) region) (firstSafe : Safe first region)
    (secondSafe : Safe second region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.binary op first second) region safe point =
      Space.Operations.binaryValue op
        (meaningOn first region firstSafe point, meaningOn second region secondSafe point) :=
  (rfl)

/-- A unary operation on a region applies its value to its operand's meaning there. -/
@[trust_claim] theorem unaryOn_apply {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result) (child : Syntax.Core.Phrase context (.val argument))
    (safe : Safe (Syntax.Core.Phrase.unary op child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.unary op child) region safe point =
      Space.Operations.unaryValue op (meaningOn child region childSafe point) :=
  (rfl)

/-- A reduction on a region reduces its tensor's meaning there. -/
@[trust_claim] theorem reduceOn_apply {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
    (child : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (safe : Safe (Syntax.Core.Phrase.reduce op numeric child) region)
    (childSafe : Safe child region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.reduce op numeric child) region safe point =
      Space.Operations.reduce shape op numeric (meaningOn child region childSafe point) :=
  (rfl)

/-- An application on a region applies its function's meaning to its argument's there. -/
@[trust_claim] theorem appOn_apply {argument result : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase context (.val (.arrow argument result)))
    (value : Syntax.Core.Phrase context (.val argument))
    (safe : Safe (Syntax.Core.Phrase.app function value) region)
    (functionSafe : Safe function region) (valueSafe : Safe value region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.app function value) region safe point =
      meaningOn function region functionSafe point (meaningOn value region valueSafe point) :=
  (rfl)

/-- A tensor read on a region applies its tensor's meaning to its coordinate's there. -/
@[trust_claim] theorem tensorIndexOn_apply {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (index : Syntax.Core.Phrase context (.val (.index shape)))
    (safe : Safe (Syntax.Core.Phrase.tensorIndex tensor index) region)
    (tensorSafe : Safe tensor region) (indexSafe : Safe index region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.tensorIndex tensor index) region safe point =
      meaningOn tensor region tensorSafe point (meaningOn index region indexSafe point) :=
  (rfl)

/-- A tensor contraction on a region contracts its operands' meanings there. -/
@[trust_claim] theorem dotGeneralOn_apply {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element)))
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element)))
    (safe : Safe (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region)
    (lhsSafe : Safe lhs region) (rhsSafe : Safe rhs region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region safe point =
      Space.Operations.dotGeneral spec numeric valid.down
        (meaningOn lhs region lhsSafe point, meaningOn rhs region rhsSafe point) :=
  (rfl)

/-- A sparse additive update on a region scatters its updates into its base tensor there. -/
@[trust_claim] theorem scatterAddOn_apply {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element)))
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape))))
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element)))
    (safe : Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region)
    (baseSafe : Safe baseTensor region) (indicesSafe : Safe indices region)
    (updatesSafe : Safe updates region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region safe point =
      Space.Operations.scatterAdd numeric
        (meaningOn baseTensor region baseSafe point,
          (meaningOn indices region indicesSafe point, meaningOn updates region updatesSafe point)) :=
  (rfl)

/-- A tabulation on a region, read at a coordinate, is its body's meaning at the
coordinate beside the environment. -/
@[trust_claim] theorem tabulateOn_apply {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.index shape :: context) (.val element))
    (safe : Safe (Syntax.Core.Phrase.tabulate body) region)
    (bodySafe : Safe body (region.extend (.index shape))) (point : region.space.Carrier)
    (index : (Space.Types.space (.index shape)).Carrier) :
    meaningOn (Syntax.Core.Phrase.tabulate body) region safe point index =
      meaningOn body (region.extend (.index shape)) bodySafe ⟨(index, point.val), point.property⟩ :=
  (rfl)

/-- A function on a region, applied to a value, is its body's meaning at the
value beside the environment. -/
@[trust_claim] theorem lamOn_apply {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.lam body) region)
    (bodySafe : Safe body (region.extend argument)) (point : region.space.Carrier)
    (value : (Space.Types.space argument).Carrier) :
    meaningOn (Syntax.Core.Phrase.lam body) region safe point value =
      meaningOn body (region.extend argument) bodySafe ⟨(value, point.val), point.property⟩ :=
  (rfl)

/-- A suspension on a region is its body's law there. -/
@[trust_claim] theorem thunkOn_apply {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.thunk body) region) (bodySafe : Safe body region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.thunk body) region safe point =
      meaningOn body region bodySafe point :=
  (rfl)

/-- Forcing a suspension on a region is the suspended law there. -/
@[trust_claim] theorem forceOn_apply {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.thunk grade result)))
    (safe : Safe (Syntax.Core.Phrase.force child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.force child) region safe point =
      meaningOn child region childSafe point :=
  (rfl)

/-- An argument tuple on a region pairs its first argument's meaning with the
rest's there. -/
@[trust_claim] theorem argsConsOn_apply {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val ty)) (rest : Syntax.Core.Phrase context (.args types))
    (safe : Safe (Syntax.Core.Phrase.argsCons first rest) region) (firstSafe : Safe first region)
    (restSafe : Safe rest region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.argsCons first rest) region safe point =
      (meaningOn first region firstSafe point, meaningOn rest region restSafe point) :=
  (rfl)

/-- At an allowed environment, scoring denotes a point mass at the unit value
with total mass equal to the interpreted nonnegative weight. Both the score
and weight must be semantically safe on `region`. `scoreValue` constructs this
s-finite law, including the zero law when the weight is zero. -/
@[trust_claim] theorem scoreOn_apply (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (safe : Safe (Syntax.Core.Phrase.score weight) region) (weightSafe : Safe weight region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.score weight) region safe point =
      Space.Primitive.scoreValue (meaningOn weight region weightSafe point) :=
  (rfl)

/-- A primitive call on a region is the primitive's law at its arguments'
meaning there. -/
@[trust_claim] theorem primOn_apply (primitive : Syntax.Core.Prim)
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters))
    (safe : Safe (Syntax.Core.Phrase.prim primitive arguments) region)
    (argumentsSafe : Safe arguments region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.prim primitive arguments) region safe point =
      Space.Primitive.primitiveValue primitive (meaningOn arguments region argumentsSafe point) :=
  (rfl)

theorem requireOn_apply {ty : Syntax.Type.Ty} (requirement : Syntax.Core.ExecutionRequirement ty)
    (value : Syntax.Core.Val context ty)
    (safe : Safe (Syntax.Core.Code.require requirement value) region)
    (valueSafe : Safe value region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Code.require requirement value) region safe point =
      Space.Monad.Laws.unit .prob _ (meaningOn value region valueSafe point) := by
  have argumentsSafe := Safe.argsCons valueSafe Safe.argsNil
  exact (primOn_apply (.require requirement) (.argsCons value .argsNil) safe argumentsSafe
      point).trans
    (by
      rw [Space.Primitive.primitiveValue_require_apply,
        argsConsOn_apply value .argsNil argumentsSafe valueSafe Safe.argsNil point])

/-- The empty argument tuple on a region is the unit point. -/
@[trust_claim] theorem argsNilOn_apply
    (safe : Safe (Syntax.Core.Phrase.argsNil (context := context)) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.argsNil (context := context)) region safe point = () :=
  (rfl)

/-- A roll on a region builds the tree of its layer's meaning there. -/
@[trust_claim] theorem rollOn_apply {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    (child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort)))
    (safe : Safe (Syntax.Core.Phrase.roll child) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.roll child) region safe point =
      Space.Data.roll fields sort (meaningOn child region childSafe point) :=
  (rfl)

/-- An unroll on a region reads the root layer of its tree's meaning there. -/
@[trust_claim] theorem unrollOn_apply {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    (child : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (safe : Safe (Syntax.Core.Phrase.unroll child ⟨rfl⟩) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.unroll child ⟨rfl⟩) region safe point =
      Space.Data.unroll fields sort (meaningOn child region childSafe point) :=
  (rfl)

/-- A fold on a region folds its tree's meaning there under its algebra's. -/
@[trust_claim] theorem foldOn_apply {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results)))
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (safe : Safe (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩) region)
    (algebraSafe : Safe algebra region) (treeSafe : Safe tree region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩) region safe point =
      Space.Data.fold fields results sort
        (meaningOn tree region treeSafe point, meaningOn algebra region algebraSafe point) :=
  (rfl)

@[trust_claim] theorem denoteOn_bind_lift_source {first result : Syntax.Type.Ty}
    (program : Syntax.Core.Code context .prob first)
    (rest : Syntax.Core.Code (first :: context) .sfin result) (region : Region context) :
    denoteOn (@Syntax.Core.Phrase.bind context first result .prob .sfin program rest) region =
      denoteOn (@Syntax.Core.Phrase.bind context first result .sfin .sfin (.lift program) rest)
        region :=
  (rfl)

@[trust_claim] theorem denoteOn_bind_lift_body {first result : Syntax.Type.Ty}
    (program : Syntax.Core.Code context .sfin first)
    (rest : Syntax.Core.Code (first :: context) .prob result) (region : Region context) :
    denoteOn (@Syntax.Core.Phrase.bind context first result .sfin .prob program rest) region =
      denoteOn (@Syntax.Core.Phrase.bind context first result .sfin .sfin program (.lift rest))
        region :=
  (rfl)

/-- A safe bind's source is safe. -/
@[trust_claim] theorem bind_source {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Phrase context (.code left first)}
    {body : Syntax.Core.Phrase (first :: context) (.code right result)} {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) : Safe source region :=
  safe.1

/-- A bind is safe on a region when its source is, and its continuation is safe
on a measurable region of binder values on which the source puts all its mass. -/
@[trust_claim] theorem bind_safe_on {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    (sourceSafe : Safe source region) (continuation : Region (first :: context))
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation)
    (enters : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (meaningOn source region sourceSafe))
        (region.bindRegion continuation) point) :
    Safe (Syntax.Core.Phrase.bind source body) region :=
  ⟨sourceSafe, continuation, measurable, bodySafe, enters⟩

/-- The converse: a bind safe on a region has a safe source and a continuation
region of that kind. -/
@[trust_claim] theorem bind_safe_witness {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} {source : Syntax.Core.Phrase context (.code left first)}
    {body : Syntax.Core.Phrase (first :: context) (.code right result)} {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) :
    ∃ sourceSafe : Safe source region,
      ∃ continuation : Region (first :: context),
        (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
            (region.bindRegion continuation) ∧
          Safe body continuation ∧
          ∀ point,
            SFinite.safe
              (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
                (meaningOn source region sourceSafe))
              (region.bindRegion continuation) point :=
  safe

/-- A safe return's value is safe. -/
@[trust_claim] theorem ret_value {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)} {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.ret value) region) : Safe value region :=
  safe

/-- A safe lift's body is safe. -/
@[trust_claim] theorem lift_body {ty : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code .prob ty)} {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.lift body) region) : Safe body region :=
  safe

/-- A return is safe on a region where its value is. -/
@[trust_claim] theorem ret {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val result)} {region : Region context}
    (valueSafe : Safe value region) : Safe (Syntax.Core.Phrase.ret value) region :=
  valueSafe

/-- Inclusion in the measure grade is safe on a region where its probability
child is. -/
@[trust_claim] theorem lift {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code .prob result)} {region : Region context}
    (bodySafe : Safe body region) : Safe (Syntax.Core.Phrase.lift body) region :=
  bodySafe

/-- A return means the Dirac law of its value.

Safety of the return supplies safety of its value on `region`. At each
allowed input `point`, `unit .prob` is the probability law concentrated at the
value's meaning: that value has probability one. -/
@[trust_claim] theorem ret_apply {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.ret value) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.ret value) region safe point =
      Space.Monad.Laws.unit .prob _ (meaningOn value region safe.ret_value point) :=
  (rfl)

/-- A lift means its body's law, read as s-finite.

The safety premise supplies a probability meaning for the body on `region`.
`ofProbability` forgets its mass-one certification and keeps the same
underlying law. No weights or normalization change at the input `point`. -/
@[trust_claim] theorem lift_apply {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .prob ty)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.lift body) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.lift body) region safe point =
      SFinite.ofProbability (meaningOn body region safe.lift_body point) :=
  (rfl)

/-- A bind on a region sequences its source's meaning with its body's, read on
the continuation region its safety witness chooses.

The safety witness contains a continuation region that is measurable over
the input environments and has full source mass at each input. `glueSequence`
integrates the continuation's law against the source law, extending it by zero
outside that region. `region.bindMap` passes the sampled value together with
the outer environment to the continuation. The resulting effect is probability
only when both source and continuation have the probability grade. -/
@[trust_claim] theorem bindOn_apply {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.bind source body) region safe point =
      glueSequence left right (meaningOn source region safe.bind_source)
        (Classical.choose_spec (bind_safe_witness safe).2).1
        (Hom.comp (meaningOn body _ (Classical.choose_spec (bind_safe_witness safe).2).2.1)
          (region.bindMap (Classical.choose (bind_safe_witness safe).2)))
        (Classical.choose_spec (bind_safe_witness safe).2).2.2 point :=
  (rfl)

/-- A value case split on a region reads, at each point, the branch its
scrutinee selects there, on that side's cases region. -/
@[trust_claim] theorem valueSumCasesOn_apply {left right result : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.val result))
    (second : Syntax.Core.Phrase (right :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.valueSumCases scrutinee first second) region safe point =
      Hom.cases (Hom.leftRegion_measurable (meaningOn scrutinee region scrutineeSafe))
        (Hom.comp (meaningOn first _ firstSafe)
          (region.leftCasesMap (meaningOn scrutinee region scrutineeSafe)))
        (Hom.comp (meaningOn second _ secondSafe)
          (region.rightCasesMap (meaningOn scrutinee region scrutineeSafe)))
        point :=
  (rfl)

/-- A conditional on a region reads, at each point, the branch its condition
selects there, on that branch's restricted region. -/
@[trust_claim] theorem iteOn_apply {result : Syntax.Type.Ty}
    (condition : Syntax.Core.Phrase context (.val .bool))
    (first second : Syntax.Core.Phrase context (.val result))
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region)
    (conditionSafe : Safe condition region)
    (firstSafe : Safe first
      (region.restrict (region.holds (meaningOn condition region conditionSafe))))
    (secondSafe : Safe second
      (region.restrict
        (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe)))))
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.ite condition first second) region safe point =
      Hom.cases (region.holds_measurable (meaningOn condition region conditionSafe))
        (Hom.comp (meaningOn first _ firstSafe)
          (region.restrictMap (region.holds (meaningOn condition region conditionSafe))))
        (Hom.comp (meaningOn second _ secondSafe)
          (region.restrictMap
            (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe)))))
        point :=
  (rfl)

/-- A case split on a region reads, at each point, the branch its scrutinee
selects there, on that side's cases region.

The scrutinee is a value in a sum type. `leftCases` and `rightCases` contain
only the branch payloads reached from allowed environments. Each branch needs
safety only on its corresponding set. `Hom.cases` selects the branch at `point`
and its associated map supplies the payload and unchanged outer environment. -/
@[trust_claim] theorem sumCasesOn_apply {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.sumCases scrutinee first second) region safe point =
      Hom.cases (Hom.leftRegion_measurable (meaningOn scrutinee region scrutineeSafe))
        (Hom.comp (meaningOn first _ firstSafe)
          (region.leftCasesMap (meaningOn scrutinee region scrutineeSafe)))
        (Hom.comp (meaningOn second _ secondSafe)
          (region.rightCasesMap (meaningOn scrutinee region scrutineeSafe)))
        point :=
  (rfl)

/-- Promoted code on a region, read as an s-finite law, is its body's law.

`promote` changes an s-finite computation to probability code only where its
law has total mass one. Its safety premise includes that condition at each
input. `ofProbability` views the result as s-finite again, so the equation
states that promotion changes the grade without changing the law. -/
@[trust_claim] theorem promoteOn_apply {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result) {region : Region context}
    (safe : Safe (Syntax.Core.Code.promote body) region) (bodySafe : Safe body region)
    (point : region.space.Carrier) :
    SFinite.ofProbability (meaningOn (Syntax.Core.Code.promote body) region safe point) =
      meaningOn body region bodySafe point :=
  SFinite.Law.ext rfl

/-- A `fix` on a region is the least law of its body's reading on the invariant
its safety chose, read at the initial point beside the environment. This is the
case at the chosen invariant, which holds by definition; `fix_get_eq_with`
states the reading at any invariant the rule accepts, through coherence. -/
@[trust_claim] theorem fixOn_apply {state result : Syntax.Type.Ty}
    (init : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    {region : Region context} (safe : Safe (Syntax.Core.Phrase.fix init body) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.fix init body) region safe point =
      SFinite.least
        (((fixChild (FixScope.root state result context) body
              (denoteOn body (Classical.choose safe.fix_held).body)
              (fixRead body (FixScope.root state result context) (Classical.choose safe.fix_held)
                (Classical.choose safe.fix_held).body)).get
            (Classical.choose_spec safe.fix_held).2.2).precomp
          (Classical.choose safe.fix_held).entry)
        ⟨(meaningOn init region safe.fix_init point, point.val),
          by rw [meaningOn_eq_get]; exact (Classical.choose_spec safe.fix_held).2.1 point⟩ :=
  (rfl)

/-- The total normalizer on a region is the Dirac law of its body's class. -/
@[trust_claim] theorem normalizeTotal_apply {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result) {region : Region context}
    (safe : Safe (Syntax.Core.Code.normalizeTotal body) region) (bodySafe : Safe body region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Code.normalizeTotal body) region safe point =
      Space.Monad.Laws.unit .prob _
        (normalizedValue result (SFinite.normalizeTotal (meaningOn body region bodySafe) point)) :=
  (rfl)

/-- Failure on a region is the zero law. -/
@[trust_claim] theorem failOn_apply {result : Syntax.Type.Ty} {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.fail (context := context) (result := result)) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.fail (context := context) (result := result)) region safe point =
      SFinite.zero (Space.Types.space result) :=
  (rfl)

end Rules

end RePPL.Ch.Meaning.Safe
