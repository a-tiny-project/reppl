import RePPL.Ag.Value
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Finite runners for the first-order value constructors.

Every scalar operation runs on the term evaluator's carriers, so a real, an
interval, a positive and a nonnegative operation each have a runner. A
comparison runs where the base decides it at every value its operands take,
`Decides`, and the guard where it decides at every value its operand takes,
`UnaryDecides`. A maximum or minimum reduction runs where every comparison it makes
decides, `ReduceDecides`. A sum, a product and every other operation decide
everywhere, which `Decides.total` and `ReduceDecides.total` state at a concrete
operation by `rfl`.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

/-- Whether the base decides a unary operation at every value its operand
takes. Only the guard can fail it. -/
def UnaryDecides {context : Ctx} {operand result : Ty} (op : UnaryOp operand result)
    (child : context ⊢ operand) : Prop :=
  ∀ environment found, Phrase.value child environment = some found →
    Finite.UnaryOp.decided op found = true

/-- An operation the base decides at every operand. -/
@[trust_claim] theorem UnaryDecides.total {context : Ctx} {operand result : Ty}
    {op : UnaryOp operand result} {child : context ⊢ operand}
    (always : ∀ found, Finite.UnaryOp.decided op found = true) : UnaryDecides op child :=
  fun _ found _ => always found

/-- A guard of a value that reads no environment, decided at its value. -/
@[trust_claim] theorem UnaryDecides.constant {context : Ctx} {operand result : Ty}
    {op : UnaryOp operand result} {child : context ⊢ operand} (found : operand.denote Finite.base)
    (constant : ∀ environment, Phrase.value child environment = some found)
    (decided : Finite.UnaryOp.decided op found = true) : UnaryDecides op child := by
  intro environment other evaluates
  rw [constant environment] at evaluates
  cases evaluates
  exact decided

/-- Whether the base decides a binary operation at every pair of values its
operands take. Only the two comparisons can fail it. -/
def Decides {context : Ctx} {left right result : Ty} (op : BinaryOp left right result)
    (leftValue : context ⊢ left) (rightValue : context ⊢ right) : Prop :=
  ∀ environment leftFound rightFound, Phrase.value leftValue environment = some leftFound →
    Phrase.value rightValue environment = some rightFound →
      Finite.BinaryOp.decided op leftFound rightFound = true

/-- An operation the base decides at every pair of operands. -/
@[trust_claim] theorem Decides.total {context : Ctx} {left right result : Ty}
    {op : BinaryOp left right result} {leftValue : context ⊢ left} {rightValue : context ⊢ right}
    (always : ∀ leftFound rightFound, Finite.BinaryOp.decided op leftFound rightFound = true) :
    Decides op leftValue rightValue :=
  fun _ leftFound rightFound _ _ => always leftFound rightFound

/-- A comparison of two values that read no environment, decided at their
values. -/
@[trust_claim] theorem Decides.constant {context : Ctx} {left right result : Ty}
    {op : BinaryOp left right result} {leftValue : context ⊢ left} {rightValue : context ⊢ right}
    (leftFound : left.denote Finite.base) (rightFound : right.denote Finite.base)
    (leftConstant : ∀ environment, Phrase.value leftValue environment = some leftFound)
    (rightConstant : ∀ environment, Phrase.value rightValue environment = some rightFound)
    (decided : Finite.BinaryOp.decided op leftFound rightFound = true) :
    Decides op leftValue rightValue := by
  intro environment leftOther rightOther leftEvaluates rightEvaluates
  rw [leftConstant environment] at leftEvaluates
  rw [rightConstant environment] at rightEvaluates
  cases leftEvaluates
  cases rightEvaluates
  exact decided

/-- Whether the base decides every comparison of a reduction at every tensor
its operand takes. -/
def ReduceDecides {context : Ctx} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) (tensor : context ⊢ element^shape) : Prop :=
  ∀ environment (found : (Ty.tensor shape element).denote Finite.base),
    Phrase.value tensor environment = some found → Finite.reduceDecided op numeric found = true

/-- A reduction the base decides at every tensor. -/
@[trust_claim] theorem ReduceDecides.total {context : Ctx} {shape : Shape} {element : Ty}
    {op : Reduction} {numeric : Numeric element} {tensor : context ⊢ element^shape}
    (always : ∀ found : (Ty.tensor shape element).denote Finite.base,
      Finite.reduceDecided op numeric found = true) :
    ReduceDecides op numeric tensor :=
  fun _ found _ => always found

/-- Discharge `Decides` at a concrete operation: by `rfl` where the operation
always decides, and at the operands' values where both read no environment. -/
macro "decides_op" : tactic =>
  `(tactic| first
    | exact RePPL.Ag.Decides.total fun _ _ => rfl
    | exact RePPL.Ag.Decides.constant _ _ (fun _ => rfl) (fun _ => rfl) rfl)

/-- Discharge `UnaryDecides` at a concrete operation: by `rfl` where the
operation always decides, and at the operand's value where it reads no
environment. -/
macro "unary_decides" : tactic =>
  `(tactic| first
    | exact RePPL.Ag.UnaryDecides.total fun _ => rfl
    | exact RePPL.Ag.UnaryDecides.constant _ (fun _ => rfl) rfl)

/-- Discharge `ReduceDecides` at a sum or a product. -/
macro "reduce_decides" : tactic =>
  `(tactic| exact RePPL.Ag.ReduceDecides.total fun _ => rfl)

/-- A literal holds no function. -/
@[trust_claim] theorem LiteralType.firstOrder : {ty : Ty} → LiteralType ty → Finite.functional ty = false
  | _, .bool | _, .nat | _, .real | _, .nnreal | _, .positive | _, .unitInterval
  | _, .index _ => rfl
  | _, .product left right => by
      simp only [Finite.functional, LiteralType.firstOrder left, LiteralType.firstOrder right,
        Bool.or_self]
  | _, .tensor _ element => by simp only [Finite.functional, LiteralType.firstOrder element]

namespace ValRun

def var {context : Ctx} {ty : Ty} (boundVar : Var context ty)
    (firstOrder : Finite.functional ty = false) : ValRun (Val.var boundVar) where
  run := boundVar.get Finite.base
  evaluates _ := rfl
  firstOrder := firstOrder

def unit (context : Ctx) : ValRun (Val.unit (context := context)) where
  run _ := ()
  evaluates _ := rfl
  firstOrder := rfl

def bool (context : Ctx) (value : Bool) : ValRun (Val.bool (context := context) value) where
  run _ := value
  evaluates _ := rfl
  firstOrder := rfl

def nat (context : Ctx) (value : Nat) : ValRun (Val.nat (context := context) value) where
  run _ := value
  evaluates _ := rfl
  firstOrder := rfl

def atom (context : Ctx) (value : String) : ValRun (Val.atom (context := context) value) where
  run _ := value
  evaluates _ := rfl
  firstOrder := rfl

def real (context : Ctx) (value : Rat) : ValRun (Val.real (context := context) value) where
  run _ := Finite.base.realLiteral value
  evaluates _ := rfl
  firstOrder := rfl

def nnrat (context : Ctx) (value : Problib.Probability.NNRat) :
    ValRun (Val.nnrat (context := context) value) where
  run _ := Finite.base.nnrealLiteral value
  evaluates _ := rfl
  firstOrder := rfl

def positive (context : Ctx) (value : PosRat) :
    ValRun (Val.positive (context := context) value) where
  run _ := Finite.base.positiveLiteral value
  evaluates _ := rfl
  firstOrder := rfl

def interval (context : Ctx) (value : IntervalLiteral) :
    ValRun (Val.interval (context := context) value) where
  run _ := Finite.base.intervalLiteral value
  evaluates _ := rfl
  firstOrder := rfl

def literal (context : Ctx) {ty : Ty} (form : LiteralForm ty) (value : form.kind.Carrier) :
    ValRun (Val.literal (context := context) form value) where
  run _ := form.kind.denote Finite.base value
  evaluates _ := rfl
  firstOrder := LiteralType.firstOrder form.kind

def pair {context : Ctx} {left right : Ty} {first : context ⊢ left}
    {second : context ⊢ right} (firstRun : ValRun first) (secondRun : ValRun second) :
    ValRun (Val.pair first second) where
  run environment := (firstRun.run environment, secondRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, firstRun.evaluates, secondRun.evaluates]
    rfl
  firstOrder := by
    simp only [Finite.functional, firstRun.firstOrder, secondRun.firstOrder, Bool.or_self]

def first {context : Ctx} {left right : Ty} {pair : context ⊢ left × right}
    (run : ValRun pair) : ValRun (Val.fst pair) where
  run environment := (run.run environment).1
  evaluates environment := by
    simp only [Phrase.value, run.evaluates]
    rfl
  firstOrder := (Bool.or_eq_false_iff.mp run.firstOrder).1

def second {context : Ctx} {left right : Ty} {pair : context ⊢ left × right}
    (run : ValRun pair) : ValRun (Val.snd pair) where
  run environment := (run.run environment).2
  evaluates environment := by
    simp only [Phrase.value, run.evaluates]
    rfl
  firstOrder := (Bool.or_eq_false_iff.mp run.firstOrder).2

/-- An injection holds no function where neither side of the sum does. The
side it does not fill has no runner to say so, so it is a premise. -/
def inl {context : Ctx} {left right : Ty} {value : context ⊢ left} (run : ValRun value)
    (rightFirstOrder : Finite.functional right = false) :
    ValRun (Val.inl (right := right) value) where
  run environment := Sum.inl (run.run environment)
  evaluates environment := by
    simp only [Phrase.value, run.evaluates]
    rfl
  firstOrder := by simp only [Finite.functional, run.firstOrder, rightFirstOrder, Bool.or_self]

def inr {context : Ctx} {left right : Ty} {value : context ⊢ right} (run : ValRun value)
    (leftFirstOrder : Finite.functional left = false) :
    ValRun (Val.inr (left := left) value) where
  run environment := Sum.inr (run.run environment)
  evaluates environment := by
    simp only [Phrase.value, run.evaluates]
    rfl
  firstOrder := by simp only [Finite.functional, run.firstOrder, leftFirstOrder, Bool.or_self]

/-- A tabulated tensor runs its body once at each index of the shape. -/
def tabulate {context : Ctx} {shape : Shape} {element : Ty}
    {body : (context, Fin shape) ⊢ element} (bodyRun : ValRun body) :
    ValRun (Val.tabulate body) where
  run environment index := bodyRun.run (index, environment)
  evaluates environment :=
    Shape.product_some shape (fun index => Phrase.value body (index, environment))
      (fun index => bodyRun.run (index, environment))
      fun index => bodyRun.evaluates (index, environment)
  firstOrder := bodyRun.firstOrder

/-- Indexing reads the tabulated family at the evaluated index. -/
def tensorIndex {context : Ctx} {shape : Shape} {element : Ty}
    {tensor : context ⊢ element^shape} {index : context ⊢ Fin shape}
    (tensorRun : ValRun tensor) (indexRun : ValRun index) :
    ValRun (Val.tensorIndex tensor index) where
  run environment := tensorRun.run environment (indexRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, tensorRun.evaluates, indexRun.evaluates, Option.bind_some]
  firstOrder := tensorRun.firstOrder

/-- A constant runs as the base's constant. -/
def nullary (context : Ctx) {result : Ty} (op : NullaryOp result) :
    ValRun (Phrase.nullary (context := context) op) where
  run _ := op.eval Finite.base
  evaluates _ := rfl
  firstOrder := by cases op; rfl

/-- A unary operation runs as the base's operation on its operand, where the
base decides it. -/
def unary {context : Ctx} {operand result : Ty} (op : UnaryOp operand result)
    {child : context ⊢ operand} (childRun : ValRun child) (decides : UnaryDecides op child) :
    ValRun (Phrase.unary op child) where
  run environment := op.eval Finite.base (childRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, childRun.evaluates, Option.bind_some, unaryValue?,
      decides environment _ (childRun.evaluates environment), ite_true]
  firstOrder := by cases op <;> rfl

/-- A binary operation runs as the base's operation on its operands, where
the base decides it. -/
def binary {context : Ctx} {left right result : Ty} (op : BinaryOp left right result)
    {leftValue : context ⊢ left} {rightValue : context ⊢ right}
    (leftRun : ValRun leftValue) (rightRun : ValRun rightValue)
    (decides : Decides op leftValue rightValue) :
    ValRun (Phrase.binary op leftValue rightValue) where
  run environment := op.eval Finite.base (leftRun.run environment) (rightRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, leftRun.evaluates, rightRun.evaluates, Option.bind_some,
      binaryValue?, decides environment _ _ (leftRun.evaluates environment)
        (rightRun.evaluates environment), ite_true]
  firstOrder := by cases op <;> rfl

/-- A reduction runs as the base's reduction of its tensor, where the base
decides every comparison it makes. -/
def reduce {context : Ctx} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) {tensor : context ⊢ element^shape} (tensorRun : ValRun tensor)
    (decides : ReduceDecides op numeric tensor) :
    ValRun (Val.reduce op numeric tensor) where
  run environment := Finite.base.reduce op numeric (tensorRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, tensorRun.evaluates, Option.bind_some, reduceValue?,
      decides environment _ (tensorRun.evaluates environment), ite_true]
  firstOrder := by cases numeric <;> rfl

def ite {context : Ctx} {ty : Ty} {condition : context ⊢ 𝔹} {first second : context ⊢ ty}
    (conditionRun : ValRun condition) (firstRun : ValRun first) (secondRun : ValRun second) :
    ValRun (Val.ite condition first second) where
  run environment :=
    cond (conditionRun.run environment) (firstRun.run environment) (secondRun.run environment)
  evaluates environment := by
    simp only [Phrase.value, conditionRun.evaluates, Option.bind_some]
    cases selected : (conditionRun.run environment : Bool) <;>
      simp [firstRun.evaluates, secondRun.evaluates]
  firstOrder := firstRun.firstOrder

end ValRun

end RePPL.Ag
