import RePPL.Ag.Math
import RePPL.Refinement
import RePPL.Ag.Summary
import RePPL.Ag.ValueRun
import RePPL.Ch.TypeNotation

/-! Finite producers.

One dependent fold computes both the premise type of a phrase and its
reconstruction. Each recursive child admits a summary at its exact source index.
A value that code reads also needs its `Pure` evidence, which the fold asks for
beside the child's premise.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

variable {semantics : Semantics}

namespace TableRep

def ret (math : MathPremises semantics) {context : Ctx} {ty : Ty} {value : context ⊢ ty}
    (run : ValRun value) (pure : Pure value) : TableRep semantics (Ch.Code.ret value) where
  table environment := Finite.Table.dirac (run.run environment)
  evaluation := math.finiteReturn context ty value run pure

def score (math : MathPremises semantics) {context : Ctx} {value : context ⊢ ℝ≥0}
    (run : ValRun value) (pure : Pure value) : TableRep semantics (Ch.Code.score value) where
  table environment := (Finite.Table.dirac ()).scale (run.run environment)
  evaluation := math.finiteScore context value run pure

def lift (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    {source : context ⊢ Prob ty} (representation : TableRep semantics source) :
    TableRep semantics (Ch.Code.lift source) where
  table := representation.table
  evaluation := math.finiteLift context ty source representation

def bind (math : MathPremises semantics) {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Ch.Code context left first} {body : Ch.Code (first :: context) right result}
    (sourceRep : TableRep semantics source) (bodyRep : TableRep semantics body) :
    TableRep semantics (Ch.Code.bind source body) where
  table environment :=
    (sourceRep.table environment).bind fun value => bodyRep.table (value, environment)
  evaluation := math.finiteBind context first result left right source body sourceRep bodyRep

def cases (math : MathPremises semantics) {context : Ctx} {left right result : Ty} {grade : Grade}
    {value : context ⊢ left ⊕ right} {onLeft : Ch.Code (left :: context) grade result}
    {onRight : Ch.Code (right :: context) grade result} (run : ValRun value) (pure : Pure value)
    (leftRep : TableRep semantics onLeft) (rightRep : TableRep semantics onRight) :
    TableRep semantics (Ch.Code.sumCases value onLeft onRight) where
  table environment :=
    Sum.elim (fun value => leftRep.table (value, environment))
      (fun value => rightRep.table (value, environment)) (run.run environment)
  evaluation :=
    math.finiteCases context left right result grade value onLeft onRight run pure leftRep rightRep

def superposeBool (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    {body : (context, 𝔹) ⊢ Measure ty} (representation : TableRep semantics body) :
    TableRep semantics (Ch.Code.superpose .bool body) where
  table environment :=
    representation.table (false, environment) + representation.table (true, environment)
  evaluation := math.finiteBoolSuperpose context ty body representation

/-- Superposition over any index whose values enumerate: the table is the sum
of the body's tables at the listed values. `superposeBool` is the `.bool`
instance of this combinator, kept because its premise, its claims, and its
derive step are pinned. -/
def superposeFinite (math : MathPremises semantics) {context : Ctx} {index ty : Ty}
    {countable : Countable index} {body : (context, index) ⊢ Measure ty}
    (values : List (index.denote Finite.base))
    (listed : Finite.enumerate countable = some values)
    (representation : TableRep semantics body) :
    TableRep semantics (Ch.Code.superpose countable body) where
  table environment :=
    Finite.superposeTable (fun value => representation.table (value, environment)) values
  evaluation :=
    math.finiteSuperpose context index ty countable body values listed representation

/-- A vectorized map: the table is the product of the body's tables, one factor
per index of the shape, read at the tensor's entry there. -/
def vmap (math : MathPremises semantics) {context : Ctx} {shape : Shape}
    {argument result : Ty} {grade : Grade} {values : context ⊢ argument^shape}
    {body : Ch.Code (argument :: context) grade result} (run : ValRun values) (pure : Pure values)
    (bodyRep : TableRep semantics body) : TableRep semantics (Ch.Code.vmap values body) where
  table environment :=
    Finite.productTable shape fun index => bodyRep.table (run.run environment index, environment)
  evaluation :=
    math.finiteVmap context shape argument result grade values body run pure bodyRep

end TableRep

/-- What a finite producer delivers at each judgment: a runner for a value, a
table for code, and nothing for an argument tuple. -/
def ProducerResult (semantics : Semantics) (context : Ctx) :
    (judgment : Judgment) → Phrase context judgment → Type
  | .val _, value => ValRun value
  | .code _ _, source => TableRep semantics source
  | .args _, _ => Unit

/-- A plan whose first premise is that a type holds no function. A runner
reads a variable, or fills one side of a sum, only at such a type, so its
table never applies a function the checker would have to certify. -/
def firstOrderPlan {Result : Type} (ty : Ty)
    (tail : Finite.functional ty = false → Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  Refinement.dependent (PLift (Finite.functional ty = false)) fun firstOrder => tail firstOrder.down

/-- Superposition over `Bool` is a two-row sum. Every other countable index
carries its enumeration as the head of the premise, so the fold's premise type
reduces only once the index is a concrete type: `.nat` and anything holding it
enumerate to `none` and leave an uninhabited head. -/
def finiteSuperpose (semantics : Semantics) (math : MathPremises semantics) (context : Ctx)
    (result : Ty) : {index : Ty} → (countable : Countable index) →
      (body : (context, index) ⊢ Measure result) →
      Refinement.{1, 1} (TableRep semantics body) →
      Refinement.{1, 1} (TableRep semantics (Ch.Code.superpose countable body))
  | _, .bool, _, plan => plan.withCut.map (TableRep.superposeBool math)
  | index, countable, _, plan =>
      Refinement.dependent
        ((values : List (index.denote Finite.base)) ×'
          PLift (Finite.enumerate countable = some values))
        fun listed => plan.withCut.map (TableRep.superposeFinite math listed.1 listed.2.down)

/-- The premise of every phrase and the reconstruction of its finite summary.
Every scalar operation is the term evaluator's, so the fold has one arm for each
arity. A binary operation asks that the base decide it, which only a comparison
can fail, the guard asks the same, and a reduction asks it of its comparisons. -/
def finiteFold (semantics : Semantics) (math : MathPremises semantics) :
    {context : Ctx} → {judgment : Judgment} → (phrase : Phrase context judgment) →
      Refinement.{1, 1} (ProducerResult semantics context judgment phrase)
  | _, _, .var (ty := ty) boundVar =>
      firstOrderPlan ty fun firstOrder => Refinement.solved (ValRun.var boundVar firstOrder)
  | _, _, .unit => Refinement.solved (ValRun.unit _)
  | _, _, .bool value => Refinement.solved (ValRun.bool _ value)
  | _, _, .atom value => Refinement.solved (ValRun.atom _ value)
  | _, _, .atomEq _ _ => Refinement.unsupported
  | _, _, .indexEq _ _ => Refinement.unsupported
  | _, _, .indexArith _ _ _ => Refinement.unsupported
  | _, _, .nat value => Refinement.solved (ValRun.nat _ value)
  | _, _, .real value => Refinement.solved (ValRun.real _ value)
  | _, _, .nnrat value => Refinement.solved (ValRun.nnrat _ value)
  | _, _, .positive value => Refinement.solved (ValRun.positive _ value)
  | _, _, .interval value => Refinement.solved (ValRun.interval _ value)
  | _, _, .literal form value => Refinement.solved (ValRun.literal _ form value)
  | _, _, .pair first second =>
      ((finiteFold semantics math first).withCut.pair (finiteFold semantics math second).withCut).map
        fun runs => ValRun.pair runs.1 runs.2
  | _, _, .projectFirst child => (finiteFold semantics math child).withCut.map ValRun.first
  | _, _, .projectSecond child => (finiteFold semantics math child).withCut.map ValRun.second
  | _, _, .inl (right := right) child =>
      firstOrderPlan right fun firstOrder =>
        (finiteFold semantics math child).withCut.map fun run => ValRun.inl run firstOrder
  | _, _, .inr (left := left) child =>
      firstOrderPlan left fun firstOrder =>
        (finiteFold semantics math child).withCut.map fun run => ValRun.inr run firstOrder
  | _, _, .valueSumCases _ _ _ => Refinement.unsupported
  | _, _, .lam _ => Refinement.unsupported
  | _, _, .app _ _ => Refinement.unsupported
  | _, _, .ite condition first second =>
      ((finiteFold semantics math condition).withCut.pair
          ((finiteFold semantics math first).withCut.pair
            (finiteFold semantics math second).withCut)).map
        fun runs => ValRun.ite runs.1 runs.2.1 runs.2.2
  | _, _, .nullary op => Refinement.solved (ValRun.nullary _ op)
  | _, _, .unary op child =>
      Refinement.dependent (PLift (UnaryDecides op child)) fun decides =>
        (finiteFold semantics math child).withCut.map fun run => ValRun.unary op run decides.down
  | _, _, .binary op left right =>
      Refinement.dependent (PLift (Decides op left right)) fun decides =>
        ((finiteFold semantics math left).withCut.pair
            (finiteFold semantics math right).withCut).map
          fun runs => ValRun.binary op runs.1 runs.2 decides.down
  | _, _, .reduce op numeric tensor =>
      Refinement.dependent (PLift (ReduceDecides op numeric tensor)) fun decides =>
        (finiteFold semantics math tensor).withCut.map
          fun run => ValRun.reduce op numeric run decides.down
  | _, _, .tabulate body => (finiteFold semantics math body).withCut.map ValRun.tabulate
  | _, _, .tensorIndex tensor index =>
      ((finiteFold semantics math tensor).withCut.pair
          (finiteFold semantics math index).withCut).map
        fun runs => ValRun.tensorIndex runs.1 runs.2
  | _, _, .argsNil => Refinement.solved ()
  | _, _, .argsCons _ _ => Refinement.solved ()
  | _, _, .ret child =>
      ((finiteFold semantics math child).withCut.pair (Refinement.identity (PLift (Pure child)))).map
        fun premise => TableRep.ret math premise.1 premise.2.down
  | _, _, .realFn _ _ => Refinement.unsupported
  | _, _, .prim _ _ => Refinement.unsupported
  | _, _, .lift child => (finiteFold semantics math child).withCut.map (TableRep.lift math)
  | _, _, .bind source body =>
      ((finiteFold semantics math source).withCut.pair (finiteFold semantics math body).withCut).map
        fun summaries => TableRep.bind math summaries.1 summaries.2
  | _, _, .score child =>
      ((finiteFold semantics math child).withCut.pair (Refinement.identity (PLift (Pure child)))).map
        fun premise => TableRep.score math premise.1 premise.2.down
  | _, _, .normalize _ => Refinement.unsupported
  | _, _, .sumCases scrutinee first second =>
      (((finiteFold semantics math scrutinee).withCut.pair
            (Refinement.identity (PLift (Pure scrutinee)))).pair
          ((finiteFold semantics math first).withCut.pair
            (finiteFold semantics math second).withCut)).map
        fun summaries =>
          TableRep.cases math summaries.1.1 summaries.1.2.down summaries.2.1 summaries.2.2
  | _, _, .superpose countable body =>
      finiteSuperpose semantics math _ _ countable body (finiteFold semantics math body)
  | _, _, .mem _ _ => Refinement.unsupported
  | _, _, .vmap values body =>
      (((finiteFold semantics math values).withCut.pair
            (Refinement.identity (PLift (Pure values)))).pair
          (finiteFold semantics math body).withCut).map
        fun summaries => TableRep.vmap math summaries.1.1 summaries.1.2.down summaries.2
  | _, _, .listNil | _, _, .listCons _ _ | _, _, .listView _ | _, _, .listFold _ _ _ =>
      Refinement.unsupported
  | _, _, .thunk _ => Refinement.unsupported
  | _, _, .force _ => Refinement.unsupported
  | _, _, .recur _ => Refinement.unsupported
termination_by structural _ _ phrase => phrase

/-- Either a summary for the whole phrase or the premises of its fold. -/
def finitePlan (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) :
    Refinement.{1, 1} (ProducerResult semantics context judgment phrase) :=
  (finiteFold semantics math phrase).withCut

/-- What a finite producer still needs for a phrase. -/
def Need (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) : Type :=
  (finitePlan semantics math phrase).Premise

/-- Cut the fold with a summary for the whole phrase. -/
def finiteCut (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment)
    (summary : ProducerResult semantics context judgment phrase) : Need semantics math phrase :=
  PSum.inl summary

/-- Descend into the phrase and supply the premises of its fold. -/
def finiteDescend (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment)
    (premises : (finiteFold semantics math phrase).Premise) : Need semantics math phrase :=
  PSum.inr premises

def finiteTable (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {grade : Grade} {ty : Ty} (source : Ch.Code context grade ty)
    (need : Need semantics math source) : TableRep semantics source :=
  (finitePlan semantics math source).reconstruct need

def finiteBool (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {grade : Grade} (source : Ch.Code context grade (ty% 𝔹))
    (need : Need semantics math source) : TableRep semantics source :=
  finiteTable semantics math source need

namespace Need

/-- A variable of a type that holds no function. The premise is decided by
`rfl` at a concrete type. -/
def var (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    (boundVar : Var context ty) (firstOrder : Finite.functional ty = false := by rfl) :
    Need semantics math (Val.var boundVar) :=
  finiteDescend semantics math (Val.var boundVar) ⟨⟨firstOrder⟩, ()⟩

def unit (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) :
    Need semantics math (Val.unit (context := context)) :=
  finiteDescend semantics math Val.unit ()

def bool (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) (value : Bool) :
    Need semantics math (Val.bool (context := context) value) :=
  finiteDescend semantics math (Val.bool value) ()

def atom (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) (value : String) :
    Need semantics math (Val.atom (context := context) value) :=
  finiteDescend semantics math (Val.atom value) ()

def nat (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) (value : Nat) :
    Need semantics math (Val.nat (context := context) value) :=
  finiteDescend semantics math (Val.nat value) ()

def nnrat (semantics : Semantics) (math : MathPremises semantics) (context : Ctx)
    (value : Problib.Probability.NNRat) :
    Need semantics math (Val.nnrat (context := context) value) :=
  finiteDescend semantics math (Val.nnrat value) ()

def positive (semantics : Semantics) (math : MathPremises semantics) (context : Ctx)
    (value : PosRat) :
    Need semantics math (Val.positive (context := context) value) :=
  finiteDescend semantics math (Val.positive value) ()

def real (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) (value : Rat) :
    Need semantics math (Val.real (context := context) value) :=
  finiteDescend semantics math (Val.real value) ()

def interval (semantics : Semantics) (math : MathPremises semantics) (context : Ctx)
    (value : IntervalLiteral) :
    Need semantics math (Val.interval (context := context) value) :=
  finiteDescend semantics math (Val.interval value) ()

def literal (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) {ty : Ty}
    (form : LiteralForm ty) (value : form.kind.Carrier) :
    Need semantics math (Val.literal (context := context) form value) :=
  finiteDescend semantics math (Val.literal form value) ()

def pair (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right : Ty} (first : context ⊢ left) (second : context ⊢ right)
    (firstNeed : Need semantics math first) (secondNeed : Need semantics math second) :
    Need semantics math (Val.pair first second) :=
  finiteDescend semantics math (Val.pair first second) ⟨firstNeed, secondNeed⟩

def nullary (semantics : Semantics) (math : MathPremises semantics) (context : Ctx)
    {result : Ty} (op : NullaryOp result) :
    Need semantics math (Phrase.nullary (context := context) op) :=
  finiteDescend semantics math (Phrase.nullary op) ()

/-- A unary operation with the base's decision at its operand. `unary_decides`
gives the decision where the operation always decides and where its operand
reads no environment; a guard of an operand that does leaves it a premise. -/
def unary (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {operand result : Ty} (op : UnaryOp operand result) (child : context ⊢ operand)
    (need : Need semantics math child) (decides : UnaryDecides op child := by unary_decides) :
    Need semantics math (Phrase.unary op child) :=
  finiteDescend semantics math (Phrase.unary op child) ⟨⟨decides⟩, need⟩

/-- A binary operation with the base's decision at its operands. `decides_op`
gives the decision where the operation always decides and where both operands
read no environment; a comparison of operands that do leaves it a premise. -/
def binary (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right result : Ty} (op : BinaryOp left right result) (leftValue : context ⊢ left)
    (rightValue : context ⊢ right) (leftNeed : Need semantics math leftValue)
    (rightNeed : Need semantics math rightValue)
    (decides : Decides op leftValue rightValue := by decides_op) :
    Need semantics math (Phrase.binary op leftValue rightValue) :=
  finiteDescend semantics math (Phrase.binary op leftValue rightValue)
    ⟨⟨decides⟩, ⟨leftNeed, rightNeed⟩⟩

/-- A reduction with the base's decision at every comparison it makes.
`reduce_decides` gives it for a sum and a product. -/
def reduce (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {shape : Shape} {element : Ty} (op : Reduction) (numeric : Numeric element)
    (tensor : context ⊢ element^shape) (need : Need semantics math tensor)
    (decides : ReduceDecides op numeric tensor := by reduce_decides) :
    Need semantics math (Val.reduce op numeric tensor) :=
  finiteDescend semantics math (Val.reduce op numeric tensor) ⟨⟨decides⟩, need⟩

def first (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right : Ty} (source : context ⊢ left × right)
    (need : Need semantics math source) : Need semantics math (Val.fst source) :=
  finiteDescend semantics math (Val.fst source) need

def second (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right : Ty} (source : context ⊢ left × right)
    (need : Need semantics math source) : Need semantics math (Val.snd source) :=
  finiteDescend semantics math (Val.snd source) need

/-- The left injection, where the right side holds no function. -/
def inl (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right : Ty} (value : context ⊢ left) (need : Need semantics math value)
    (firstOrder : Finite.functional right = false := by rfl) :
    Need semantics math (Val.inl (right := right) value) :=
  finiteDescend semantics math (Val.inl value) ⟨⟨firstOrder⟩, need⟩

/-- The right injection, where the left side holds no function. -/
def inr (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right : Ty} (value : context ⊢ right) (need : Need semantics math value)
    (firstOrder : Finite.functional left = false := by rfl) :
    Need semantics math (Val.inr (left := left) value) :=
  finiteDescend semantics math (Val.inr value) ⟨⟨firstOrder⟩, need⟩

def ite (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    (condition : context ⊢ 𝔹) (first second : context ⊢ ty)
    (conditionNeed : Need semantics math condition) (firstNeed : Need semantics math first)
    (secondNeed : Need semantics math second) :
    Need semantics math (Val.ite condition first second) :=
  finiteDescend semantics math (Val.ite condition first second)
    ⟨conditionNeed, firstNeed, secondNeed⟩

/-- An argument tuple carries no finite artifact, so the fold asks nothing of
its children and neither does this combinator. -/
def argsNil (semantics : Semantics) (math : MathPremises semantics) (context : Ctx) :
    Need semantics math (Phrase.argsNil (context := context)) :=
  finiteDescend semantics math Phrase.argsNil ()

/-- As with `argsNil`, the head and tail are named only to fix the conclusion. -/
def argsCons (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    {types : List Ty} (head : context ⊢ ty) (tail : Ch.Args context types) :
    Need semantics math (Phrase.argsCons head tail) :=
  finiteDescend semantics math (Phrase.argsCons head tail) ()

def ret (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    (value : context ⊢ ty) (need : Need semantics math value) (pure : Pure value) :
    Need semantics math (Ch.Code.ret value) :=
  finiteDescend semantics math (Ch.Code.ret value) ⟨need, ⟨pure⟩⟩

def score (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    (value : context ⊢ ℝ≥0) (need : Need semantics math value) (pure : Pure value) :
    Need semantics math (Ch.Code.score value) :=
  finiteDescend semantics math (Ch.Code.score value) ⟨need, ⟨pure⟩⟩

def lift (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {ty : Ty}
    (source : context ⊢ Prob ty) (need : Need semantics math source) :
    Need semantics math (Ch.Code.lift source) :=
  finiteDescend semantics math (Ch.Code.lift source) need

def bind (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {first result : Ty} {left right : Grade} (source : Ch.Code context left first)
    (body : Ch.Code (first :: context) right result) (sourceNeed : Need semantics math source)
    (bodyNeed : Need semantics math body) : Need semantics math (Ch.Code.bind source body) :=
  finiteDescend semantics math (Ch.Code.bind source body) ⟨sourceNeed, bodyNeed⟩

def cases (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {left right result : Ty} {grade : Grade} (scrutinee : context ⊢ left ⊕ right)
    (onLeft : Ch.Code (left :: context) grade result)
    (onRight : Ch.Code (right :: context) grade result)
    (scrutineeNeed : Need semantics math scrutinee) (pure : Pure scrutinee)
    (leftNeed : Need semantics math onLeft) (rightNeed : Need semantics math onRight) :
    Need semantics math (Ch.Code.sumCases scrutinee onLeft onRight) :=
  finiteDescend semantics math (Ch.Code.sumCases scrutinee onLeft onRight)
    ⟨⟨scrutineeNeed, ⟨pure⟩⟩, ⟨leftNeed, rightNeed⟩⟩

def superposeBool (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {ty : Ty} (body : (context, 𝔹) ⊢ Measure ty) (need : Need semantics math body) :
    Need semantics math (Ch.Code.superpose .bool body) :=
  finiteDescend semantics math (Ch.Code.superpose .bool body) need

/-- Superposition over an index whose finite values enumerate. The fold's
premise record appears in the signature because its shape is a computation on
the index: the caller supplies the enumeration and its `rfl`, and a step that
cannot supply them leaves the goal named. -/
def superposeFinite (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {index ty : Ty} (countable : Countable index) (body : (context, index) ⊢ Measure ty)
    (premises : (finiteFold semantics math (Ch.Code.superpose countable body)).Premise) :
    Need semantics math (Ch.Code.superpose countable body) :=
  finiteDescend semantics math (Ch.Code.superpose countable body) premises

def tabulate (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {shape : Shape} {element : Ty} (body : (context, Fin shape) ⊢ element)
    (need : Need semantics math body) : Need semantics math (Val.tabulate body) :=
  finiteDescend semantics math (Val.tabulate body) need

def tensorIndex (semantics : Semantics) (math : MathPremises semantics) {context : Ctx}
    {shape : Shape} {element : Ty} (tensor : context ⊢ element^shape)
    (index : context ⊢ Fin shape) (tensorNeed : Need semantics math tensor)
    (indexNeed : Need semantics math index) :
    Need semantics math (Val.tensorIndex tensor index) :=
  finiteDescend semantics math (Val.tensorIndex tensor index) ⟨tensorNeed, indexNeed⟩

def vmap (semantics : Semantics) (math : MathPremises semantics) {context : Ctx} {shape : Shape}
    {argument result : Ty} {grade : Grade} (values : context ⊢ argument^shape)
    (body : Ch.Code (argument :: context) grade result) (valuesNeed : Need semantics math values)
    (pure : Pure values) (bodyNeed : Need semantics math body) :
    Need semantics math (Ch.Code.vmap values body) :=
  finiteDescend semantics math (Ch.Code.vmap values body)
    ⟨⟨valuesNeed, ⟨pure⟩⟩, bodyNeed⟩

/-- The Uniform-threshold cut at the goal's premise record. The summary's
premise record does not occur in its type, so a bare `finiteCut` cannot infer
it. -/
def uniformThreshold (semantics : Semantics) (math : MathPremises semantics)
    {context : Ctx} (threshold : Ch.IntervalLiteral) :
    Need semantics math (Ch.Code.flip (context := context) threshold) :=
  finiteCut semantics math _ (Ch.uniformThreshold semantics math threshold)

end Need

end RePPL.Ag
