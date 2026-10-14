import RePPL.Ch.Finite.Check
import RePPL.Ch.TypeNotation

/-! Values of the parametric Agora layer.

A value is read over the term evaluator's carriers (`Finite.base`): a real is
the term that names it, so a real literal, a sum of reals, an exponential or a
comparison of reals has a value here exactly as a Boolean does.

`Phrase.value` follows `Phrase.eval` at `Finite.base` and answers where a
finite producer has a runner. It refuses a comparison, or a guard, that
`Term.lt?` leaves undecided, since the base's `false` there is not a fact about the reals, and a
maximum or minimum reduction whose comparisons are not all decided. It also
refuses the constructors no runner covers: a closure, an application, a
suspended computation, a list fold, equality tests on atoms and indices, and
index arithmetic.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

/-- A value judgment reads an environment and may leave the fragment.
Code and argument judgments carry no value. -/
def ValueResult (context : Ctx) : Judgment → Type
  | .val ty => Env Finite.base context → Option (ty.denote Finite.base)
  | .code _ _ => PUnit
  | .args _ => PUnit

/-- A reduction's value, where every comparison it makes is decided. -/
def reduceValue? {shape : Shape} {element : Ty} (op : Reduction) (numeric : Numeric element)
    (tensor : Shape.Index shape → element.denote Finite.base) :
    Option (element.denote Finite.base) :=
  if Finite.reduceDecided op numeric tensor then
    some (Finite.base.reduce op numeric tensor)
  else
    none

/-- A unary operation's value, where the base decides it. Only the guard
can refuse. -/
def unaryValue? {operand result : Ty} (op : UnaryOp operand result)
    (value : operand.denote Finite.base) : Option (result.denote Finite.base) :=
  if Finite.UnaryOp.decided op value then
    some (op.eval Finite.base value)
  else
    none

/-- A binary operation's value, where the base decides it. Only the two
comparisons can refuse. -/
def binaryValue? {left right result : Ty} (op : BinaryOp left right result)
    (leftValue : left.denote Finite.base) (rightValue : right.denote Finite.base) :
    Option (result.denote Finite.base) :=
  if Finite.BinaryOp.decided op leftValue rightValue then
    some (op.eval Finite.base leftValue rightValue)
  else
    none

/-- The value of a phrase, where it exists. -/
def Phrase.value : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    ValueResult context judgment
  | _, _, .var boundVar => fun environment => some (boundVar.get Finite.base environment)
  | _, _, .unit => fun _ => some ()
  | _, _, .bool value => fun _ => some value
  | _, _, .atom value => fun _ => some value
  | _, _, .atomEq _ _ => fun _ => none
  | _, _, .indexEq _ _ => fun _ => none
  | _, _, .indexArith _ _ _ => fun _ => none
  | _, _, .nat value => fun _ => some value
  | _, _, .real value => fun _ => some (Finite.base.realLiteral value)
  | _, _, .nnrat value => fun _ => some (Finite.base.nnrealLiteral value)
  | _, _, .positive value => fun _ => some (Finite.base.positiveLiteral value)
  | _, _, .interval value => fun _ => some (Finite.base.intervalLiteral value)
  | _, _, .literal form value => fun _ => some (form.kind.denote Finite.base value)
  | _, _, .pair first second => fun environment =>
      (Phrase.value first environment).bind fun leftValue =>
        (Phrase.value second environment).bind fun rightValue =>
          some (leftValue, rightValue)
  | _, _, .projectFirst pair => fun environment =>
      (Phrase.value pair environment).bind fun value => some value.1
  | _, _, .projectSecond pair => fun environment =>
      (Phrase.value pair environment).bind fun value => some value.2
  | _, _, .inl child => fun environment =>
      (Phrase.value child environment).bind fun value => some (Sum.inl value)
  | _, _, .inr child => fun environment =>
      (Phrase.value child environment).bind fun value => some (Sum.inr value)
  | _, _, .valueSumCases scrutinee first second => fun environment =>
      (Phrase.value scrutinee environment).bind fun selected =>
        Sum.elim (fun value => Phrase.value first (value, environment))
          (fun value => Phrase.value second (value, environment)) selected
  | _, _, .lam _ => fun _ => none
  | _, _, .app _ _ => fun _ => none
  | _, _, .ite condition first second => fun environment =>
      (Phrase.value condition environment).bind fun (selected : Bool) =>
        if selected then Phrase.value first environment else Phrase.value second environment
  | _, _, .binary op left right => fun environment =>
      (Phrase.value left environment).bind fun leftValue =>
        (Phrase.value right environment).bind fun rightValue =>
          binaryValue? op leftValue rightValue
  | _, _, .nullary op => fun _ => some (op.eval Finite.base)
  | _, _, .unary op child => fun environment =>
      (Phrase.value child environment).bind (unaryValue? op)
  | _, _, .reduce op numeric tensor => fun environment =>
      (Phrase.value tensor environment).bind (reduceValue? op numeric)
  | _, _, .tabulate (shape := shape) body => fun environment =>
      Shape.product (effect := Option) (fun value => some value) Option.bind shape
        fun index => Phrase.value body (index, environment)
  | _, _, .tensorIndex tensor index => fun environment =>
      (Phrase.value tensor environment).bind fun table =>
        (Phrase.value index environment).bind fun position => some (table position)
  | _, _, .listNil => fun _ => some []
  | _, _, .listCons head tail => fun environment =>
      (Phrase.value head environment).bind fun first =>
        (Phrase.value tail environment).map (List.cons first)
  | _, _, .listView values => fun environment =>
      (Phrase.value values environment).map fun list => match list with
        | [] => .inl ()
        | head :: tail => .inr (head, tail)
  | _, _, .listFold _ _ _ => fun _ => none
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
  | _, _, .ret _ => ⟨⟩
  | _, _, .realFn _ _ => ⟨⟩
  | _, _, .prim _ _ => ⟨⟩
  | _, _, .lift _ => ⟨⟩
  | _, _, .bind _ _ => ⟨⟩
  | _, _, .score _ => ⟨⟩
  | _, _, .normalize _ => ⟨⟩
  | _, _, .sumCases _ _ _ => ⟨⟩
  | _, _, .superpose _ _ => ⟨⟩
  | _, _, .mem _ _ => ⟨⟩
  | _, _, .vmap _ _ => ⟨⟩
  | _, _, .thunk _ => fun _ => none
  | _, _, .force _ => ⟨⟩
  | _, _, .recur _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations Phrase.value

/-- A runner for a value, checked against `Phrase.value` at every environment.
The value's type holds no function, so a table that reads the value never
applies one. -/
structure ValRun {context : Ctx} {ty : Ty} (value : context ⊢ ty) : Type where
  run : Env Finite.base context → ty.denote Finite.base
  evaluates : ∀ environment, Phrase.value value environment = some (run environment)
  firstOrder : Finite.functional ty = false

end RePPL.Ag
