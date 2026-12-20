module
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Distributions.Categorical.Code
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Fragment

open Probability.Discrete
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type
open Carrier.Base (base)

/-! A discrete fragment is Church code that draws flips and lanes of finite
tables and returns a tuple of Booleans and finite values. Its draws may sit inside
the arms of a random branch, it may score by a weight that tests earlier
Booleans, and its thresholds and weights may be parameters bound outside it. A
lane it draws is a value of a finite index type: later draws read their weights
from a literal table at it, and a Boolean may test it for equality. The
evidence here is syntax. Recognition, `Fragment.recognize` in `Discrete/Read.lean`,
inspects the source and never accepts a semantic premise.

Every form is indexed by a depth: the number of binders the fragment has
entered above it. A finite variable is read only when the fragment bound it,
which is when its position is below the depth. The circuit carries a variable
bound outside the fragment as one Boolean input, and a finite value is more
than one. -/

/-- The de Bruijn position of a variable. -/
def position {context : Ctx} {ty : Ty} : Var context ty → Nat
  | .head => 0
  | .tail bound => position bound + 1

/-- The number of Booleans that carry a value below `count`. -/
def bitWidth (count : Nat) : Nat :=
  if count ≤ 1 then 0 else Nat.log2 (count - 1) + 1

/-- The binary digits of a value, most significant first. -/
def digits : Nat → Nat → List Bool
  | 0, _ => []
  | width + 1, value => decide (2 ^ width ≤ value) :: digits width (value % 2 ^ width)

theorem digits_length : (width value : Nat) → (digits width value).length = width
  | 0, _ => rfl
  | width + 1, value => congrArg (· + 1) (digits_length width (value % 2 ^ width))

/-- A count's values fit in its width. -/
theorem le_bitWidth (count : Nat) : count ≤ 2 ^ bitWidth count := by
  unfold bitWidth
  split
  · rename_i small
    simpa using small
  · have := @Nat.lt_log2_self (count - 1)
    omega

/-- Values that fit in a width and have the same digits are the same. -/
theorem digits_injective : (width first second : Nat) → first < 2 ^ width → second < 2 ^ width →
    digits width first = digits width second → first = second
  | 0, first, second, firstBound, secondBound, _ => by
      rw [Nat.pow_zero] at firstBound secondBound
      omega
  | width + 1, first, second, firstBound, secondBound, same => by
      have head := decide_eq_decide.mp (List.head_eq_of_cons_eq same)
      have rest := digits_injective width (first % 2 ^ width) (second % 2 ^ width)
        (Nat.mod_lt _ (Nat.two_pow_pos width)) (Nat.mod_lt _ (Nat.two_pow_pos width))
        (List.tail_eq_of_cons_eq same)
      rw [Nat.pow_succ] at firstBound secondBound
      have reduce : ∀ value, value < 2 ^ width * 2 →
          value % 2 ^ width = if 2 ^ width ≤ value then value - 2 ^ width else value := by
        intro value bound
        split
        · rename_i above
          rw [Nat.mod_eq_sub_mod above, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [reduce first firstBound, reduce second secondBound] at rest
      split at rest <;> split at rest <;> omega

/-- The finite syntax a fragment reads: a lane it drew, or a literal. -/
@[trust_claim] inductive Finite (depth : Nat) :
    {context : Ctx} → {count : Nat} → (context ⊢ Ty.index [count]) → Type where
  | var {context : Ctx} {count : Nat} (bound : Var context (Ty.index [count]))
      (inside : position bound < depth) : Finite depth (Val.var bound)
  | literal {context : Ctx} {count : Nat} (value : Shape.Index [count]) :
      Finite depth (Val.literal (context := context) (.index [count]) value)

/-- The Boolean syntax a fragment reads: a variable, a literal, a conditional,
or the equality of two finite values. -/
@[trust_claim] inductive Boolean (depth : Nat) : {context : Ctx} → (context ⊢ 𝔹) → Type where
  | var {context : Ctx} (bound : Var context (ty% 𝔹)) : Boolean depth (Val.var bound)
  | literal {context : Ctx} (value : Bool) : Boolean depth (Val.bool (context := context) value)
  | ite {context : Ctx} {condition left right : context ⊢ 𝔹} :
      Boolean depth condition → Boolean depth left → Boolean depth right →
      Boolean depth (Val.ite condition left right)
  | equal {context : Ctx} {count : Nat} {left right : context ⊢ Ty.index [count]} :
      Finite depth left → Finite depth right → Boolean depth (Val.indexEq left right)

/-- What a fragment returns: a Boolean, a finite value, the unit, or a pair of
returns. Its type is then a tuple of Booleans and indices, whose values are
finitely many bit patterns. -/
@[trust_claim] inductive Output (depth : Nat) :
    {context : Ctx} → {ty : Ty} → (context ⊢ ty) → Type where
  | bool {context : Ctx} {value : context ⊢ 𝔹} : Boolean depth value → Output depth value
  | finite {context : Ctx} {count : Nat} {value : context ⊢ Ty.index [count]}
      (lanes : NeZero count) : Finite depth value → Output depth value
  | unit {context : Ctx} : Output depth (Val.unit (context := context))
  | pair {context : Ctx} {left right : Ty} {first : context ⊢ left} {second : context ⊢ right} :
      Output depth first → Output depth second → Output depth (Val.pair first second)

/-- A type whose values are tuples of Booleans and indices, read as bit
patterns. An index is read as its binary digits. -/
@[trust_claim] inductive Shape : Ty → Type where
  | unit : Shape .unit
  | bool : Shape .bool
  | index (count : Nat) (lanes : NeZero count) : Shape (.index [count])
  | product {left right : Ty} : Shape left → Shape right → Shape (.product left right)

/-- A flip threshold, read under the Uniform draw it compares against: a
literal, or a parameter bound outside the draw. -/
@[trust_claim] inductive Threshold : {context : Ctx} → ((context, 𝕀) ⊢ 𝕀) → Type where
  | literal {context : Ctx} (value : RatIn .unitInterval) :
      Threshold (context := context) (Val.rat .unitInterval value)
  | parameter {context : Ctx} (bound : Var context (ty% 𝕀)) :
      Threshold (Val.var (.tail bound))

/-- A score weight: Boolean tests over literal or parameter leaves. -/
@[trust_claim] inductive Weight (depth : Nat) : {context : Ctx} → (context ⊢ ℝ≥0) → Type where
  | literal {context : Ctx} (value : RatIn .nonneg) :
      Weight depth (Val.rat (context := context) .nonneg value)
  | parameter {context : Ctx} (bound : Var context (ty% ℝ≥0)) : Weight depth (Val.var bound)
  | ite {context : Ctx} {condition : context ⊢ 𝔹} {high low : context ⊢ ℝ≥0} :
      Boolean depth condition → Weight depth high → Weight depth low →
      Weight depth (Val.ite condition high low)

/-- The weights a draw reads: a literal table, or a table read at a finite
value. The form is the literal's at the value's type, so a table read at each
of its axes is a row of rational weights. -/
@[trust_claim] inductive Table (depth : Nat) :
    {context : Ctx} → {ty : Ty} → {place : LiteralPlace} → LiteralForm place ty →
      (context ⊢ ty) → Type where
  | literal {context : Ctx} {ty : Ty} (form : LiteralForm .top ty) (value : form.Carrier) :
      Table depth form (Val.literal (context := context) form value)
  | lookup {context : Ctx} {extent : Nat} {element : Ty} {place : LiteralPlace}
      {form : LiteralForm .entry element} {tensor : context ⊢ Ty.tensor [extent] element}
      {index : context ⊢ Ty.index [extent]} :
      Table depth (LiteralForm.tensor (place := place) [extent] form) tensor →
      Finite depth index → Table depth form (Val.tensorIndex tensor index)

/-- The form of a row of nonnegative weights. -/
abbrev rowForm (place : LiteralPlace) (count : Nat) :
    LiteralForm place (Ty.tensor [count] (.real .nonneg)) :=
  .tensor [count] (.real .nonneg)

/-- The fragment grammar within `depth` of the fragment's own binders. A
return is a tuple of Booleans and finite values, a flip draws a Boolean and a
bind names it, a
draw names a lane of a table's row, a score weighs the rest of the fragment,
and a branch selects one of two arms that may draw but not score. The arms are
probability code, so they hold no score. -/
@[trust_claim] inductive Within : Nat → {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Type where
  | ret {depth : Nat} {context : Ctx} {ty : Ty} {value : context ⊢ ty} :
      Output depth value → Within depth (Code.ret value)
  | flip {depth : Nat} {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
      Threshold threshold →
      Within depth
        (Code.bind Uniform (Code.ret (Val.lt .unitInterval (Val.var .head) threshold)))
  | bind {depth : Nat} {context : Ctx} {left right : Grade} {ty : Ty}
      {first : Code context left (ty% 𝔹)} {body : Code (.bool :: context) right ty} :
      Within depth first → Within (depth + 1) body → Within depth (Code.bind first body)
  | score {depth : Nat} {context : Ctx} {right : Grade} {ty : Ty} {weight : context ⊢ ℝ≥0}
      {body : Code (.unit :: context) right ty} :
      Weight depth weight → Within (depth + 1) body →
      Within depth (Code.bind (Code.score weight) body)
  | branch {depth : Nat} {context : Ctx} {ty : Ty} {condition : context ⊢ 𝔹}
      {left right : (context, Unit) ⊢ Prob ty} :
      Boolean depth condition → Within (depth + 1) left → Within (depth + 1) right →
      Within depth
        (Code.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) left right)
  | lift {depth : Nat} {context : Ctx} {ty : Ty} {body : context ⊢ Prob ty} :
      Within depth body → Within depth (Code.lift body)
  | draw {depth : Nat} {context : Ctx} {count : Nat} (lanes : NeZero count)
      {place : LiteralPlace} {weights : context ⊢ Ty.tensor [count] (.real .nonneg)}
      {right : Grade} {ty : Ty} {body : Code (Ty.index [count] :: context) right ty} :
      Table depth (rowForm place count) weights → Within (depth + 1) body →
      Within depth
        (Code.bind (@Distributions.Categorical.Code.code context count lanes weights) body)

/-- A discrete fragment: the grammar at the fragment's start, where it has
entered none of its own binders. -/
abbrev _root_.RePPL.Inference.Circuits.Discrete.Fragment {context : Ctx} {grade : Grade}
    {ty : Ty} (source : Code context grade ty) : Type :=
  Within 0 source

/-- A literal flip is a fragment by `Fragment.flip`, with no rewriting. -/
example {context : Ctx} (threshold : RatIn .unitInterval) :
    Fragment (Code.flip (context := context) threshold) :=
  .flip (.literal threshold)

/-- The Booleans and the finite values in scope. Circuits read only these, so
compilation stays computable while the semantics reads the whole
environment. -/
structure Valuation (context : Ctx) : Type where
  bool : Var context .bool → Bool
  index : {count : Nat} → Var context (Ty.index [count]) → Shape.Index [count]

namespace Valuation

/-- Bind a Boolean. -/
def push {context : Ctx} (valuation : Valuation context) (value : Bool) :
    Valuation (.bool :: context) where
  bool
    | .head => value
    | .tail bound => valuation.bool bound
  index
    | .tail bound => valuation.index bound

/-- Bind a unit. -/
def unit {context : Ctx} (valuation : Valuation context) : Valuation (.unit :: context) where
  bool
    | .tail bound => valuation.bool bound
  index
    | .tail bound => valuation.index bound

/-- Bind a finite value. -/
def lane {context : Ctx} {count : Nat} (valuation : Valuation context)
    (value : Shape.Index [count]) : Valuation (Ty.index [count] :: context) where
  bool
    | .tail bound => valuation.bool bound
  index
    | .head => value
    | .tail bound => valuation.index bound

/-- The Booleans and finite values of an environment. -/
@[trust_claim] noncomputable def of {context : Ctx} (environment : Env base context) :
    Valuation context where
  bool := fun bound => bound.get base environment
  index := fun bound => bound.get base environment

@[trust_claim] theorem of_bool {context : Ctx} (value : Bool) (environment : Env base context) :
    of (context := .bool :: context) (value, environment) = (of environment).push value := by
  refine congr (congrArg Valuation.mk (funext fun bound => ?_)) ?_
  · cases bound <;> rfl
  · funext count bound
    cases bound
    rfl

@[trust_claim] theorem of_unit {context : Ctx} (environment : Env base context) :
    of (context := .unit :: context) ((), environment) = (of environment).unit := by
  refine congr (congrArg Valuation.mk (funext fun bound => ?_)) ?_
  · cases bound
    rfl
  · funext count bound
    cases bound
    rfl

@[trust_claim] theorem of_lane {context : Ctx} {count : Nat} (value : Shape.Index [count])
    (environment : Env base context) :
    of (context := Ty.index [count] :: context) (value, environment) =
      (of environment).lane value := by
  refine congr (congrArg Valuation.mk (funext fun bound => ?_)) ?_
  · cases bound
    rfl
  · funext other bound
    cases bound <;> rfl

end Valuation

namespace Finite

/-- Evaluate finite syntax at the finite values in scope. -/
@[trust_claim] def eval {depth : Nat} {context : Ctx} {count : Nat}
    {value : context ⊢ Ty.index [count]} :
    Finite depth value → Valuation context → Shape.Index [count]
  | .var bound _, valuation => valuation.index bound
  | .literal value, _ => value

@[trust_claim] theorem pure {depth : Nat} {context : Ctx} {count : Nat}
    {value : context ⊢ Ty.index [count]} : Finite depth value → Pure value
  | .var _ _ => rfl
  | .literal _ => rfl

/-- The source evaluation of finite syntax is its evidence's evaluation. -/
@[trust_claim] theorem eval_eq {depth : Nat} {context : Ctx} {count : Nat}
    {value : context ⊢ Ty.index [count]} (expression : Finite depth value) (pure : Pure value)
    (environment : Env base context) :
    value.eval base pure environment = expression.eval (Valuation.of environment) := by
  cases expression with
  | var bound inside => simp only [phrase_eval] <;> rfl
  | literal value => simp only [phrase_eval] <;> rfl

end Finite

namespace Boolean

/-- Evaluate Boolean syntax at the Booleans and finite values in scope. -/
@[trust_claim] def eval {depth : Nat} {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean depth value → Valuation context → Bool
  | .var bound, valuation => valuation.bool bound
  | .literal value, _ => value
  | .ite condition left right, valuation =>
      cond (condition.eval valuation) (left.eval valuation) (right.eval valuation)
  | .equal (count := count) left right, valuation =>
      Shape.indexEqual [count] (left.eval valuation) (right.eval valuation)

/-- Admitted Boolean syntax is thunk-free, so it evaluates. -/
@[trust_claim] theorem pure {depth : Nat} {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean depth value → Pure value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure, Bool.and_eq_true_iff.mpr ⟨left.pure, right.pure⟩⟩
  | .equal left right => Bool.and_eq_true_iff.mpr ⟨left.pure, right.pure⟩

/-- The source evaluation of Boolean syntax is its evidence's evaluation. -/
@[trust_claim] theorem eval_eq {depth : Nat} {context : Ctx} {value : context ⊢ 𝔹}
    (expression : Boolean depth value) (pure : Pure value) (environment : Env base context) :
    value.eval base pure environment = expression.eval (Valuation.of environment) := by
  induction expression with
  | var bound => simp only [phrase_eval] <;> rfl
  | literal value => simp only [phrase_eval] <;> rfl
  | ite condition left right conditionEq leftEq rightEq =>
      simp only [phrase_eval, conditionEq, leftEq, rightEq, Boolean.eval]
      cases condition.eval (Valuation.of environment) <;> rfl
  | equal left right =>
      simp only [phrase_eval, left.eval_eq, right.eval_eq, Boolean.eval]

end Boolean

namespace Shape

/-- The number of Booleans in a value. -/
def width : {ty : Ty} → Shape ty → Nat
  | _, .unit => 0
  | _, .bool => 1
  | _, .index count _ => bitWidth count
  | _, .product left right => left.width + right.width

/-- A value's Booleans, left to right. -/
@[trust_claim] def bits : {ty : Ty} → Shape ty → ty.denote base → List Bool
  | _, .unit, _ => []
  | _, .bool, value => [value]
  | _, .index count _, value => digits (bitWidth count) value.1.val
  | _, .product left right, value => left.bits value.1 ++ right.bits value.2

@[trust_claim] theorem bits_length : {ty : Ty} → (shape : Shape ty) → (value : ty.denote base) →
    (shape.bits value).length = shape.width
  | _, .unit, _ => rfl
  | _, .bool, _ => rfl
  | _, .index count _, value => digits_length (bitWidth count) value.1.val
  | _, .product left right, value => by
      simp only [bits, width, List.length_append, left.bits_length, right.bits_length]

/-- Two values with the same Booleans are the same value. -/
@[trust_claim] theorem bits_injective : {ty : Ty} → (shape : Shape ty) → (first second : ty.denote base) →
    shape.bits first = shape.bits second → first = second
  | _, .unit, (), (), _ => rfl
  | _, .bool, _, _, same => List.head_eq_of_cons_eq same
  | _, .index count _, first, second, same =>
      Prod.ext
        (Fin.ext (digits_injective (bitWidth count) first.1.val second.1.val
          (Nat.lt_of_lt_of_le first.1.isLt (le_bitWidth count))
          (Nat.lt_of_lt_of_le second.1.isLt (le_bitWidth count)) same))
        rfl
  | _, .product left right, first, second, same => by
      have split := List.append_inj same
        ((left.bits_length first.1).trans (left.bits_length second.1).symm)
      exact Prod.ext (left.bits_injective _ _ split.1) (right.bits_injective _ _ split.2)

/-- A type has at most one shape. -/
@[trust_claim] theorem unique : {ty : Ty} → (first second : Shape ty) → first = second
  | _, .unit, .unit => rfl
  | _, .bool, .bool => rfl
  | _, .index _ _, .index _ _ => rfl
  | _, .product left right, .product otherLeft otherRight => by
      rw [left.unique otherLeft, right.unique otherRight]

/-- The shape of a type, where it has one. -/
def of? : (ty : Ty) → Option (Shape ty)
  | .unit => some .unit
  | .bool => some .bool
  | .index [count] => if empty : count = 0 then none else some (.index count ⟨empty⟩)
  | .product left right =>
      match of? left, of? right with
      | some left, some right => some (.product left right)
      | _, _ => none
  | _ => none

/-- `of?` finds the shape a type has. -/
theorem of?_eq : {ty : Ty} → (shape : Shape ty) → of? ty = some shape
  | _, .unit => rfl
  | _, .bool => rfl
  | _, .index count lanes => by
      have full := lanes.out
      simp only [of?, full, ↓reduceDIte]
  | _, .product left right => by
      rw [of?, of?_eq left, of?_eq right]

/-- The shape of a type that has one, found from the type. Reducing it reads `ty` and never the
witness, so its cost is the type's size whatever proved that a shape exists. -/
def ofType (ty : Ty) (shaped : Nonempty (Shape ty)) : Shape ty :=
  (of? ty).get (shaped.elim fun shape => by rw [of?_eq shape]; rfl)

end Shape

namespace Output

/-- The shape of what the syntax returns. -/
def shape {depth : Nat} {context : Ctx} {ty : Ty} {value : context ⊢ ty} :
    Output depth value → Shape ty
  | .bool _ => .bool
  | .finite (count := count) lanes _ => .index count lanes
  | .unit => .unit
  | .pair first second => .product first.shape second.shape

/-- Evaluate a return at the Booleans and finite values in scope. -/
@[trust_claim] def eval {depth : Nat} {context : Ctx} {ty : Ty} {value : context ⊢ ty} :
    Output depth value → Valuation context → ty.denote base
  | .bool expression, valuation => expression.eval valuation
  | .finite _ expression, valuation => expression.eval valuation
  | .unit, _ => ()
  | .pair first second, valuation => (first.eval valuation, second.eval valuation)

/-- Admitted returns are thunk-free, so they evaluate. -/
@[trust_claim] theorem pure {depth : Nat} {context : Ctx} {ty : Ty} {value : context ⊢ ty} :
    Output depth value → Pure value
  | .bool expression => expression.pure
  | .finite _ expression => expression.pure
  | .unit => rfl
  | .pair first second => Bool.and_eq_true_iff.mpr ⟨first.pure, second.pure⟩

/-- The source evaluation of a return is its evidence's evaluation. -/
@[trust_claim] theorem eval_eq {depth : Nat} {context : Ctx} {ty : Ty} {value : context ⊢ ty}
    (output : Output depth value) (pure : Pure value) (environment : Env base context) :
    value.eval base pure environment = output.eval (Valuation.of environment) := by
  induction output with
  | bool expression => exact expression.eval_eq pure environment
  | finite _ expression => exact expression.eval_eq pure environment
  | unit => rfl
  | pair first second firstEq secondEq =>
      have parts := Bool.and_eq_true_iff.mp pure
      simp only [phrase_eval, eval]
      exact Prod.ext (firstEq parts.1) (secondEq parts.2)

end Output

namespace Threshold

/-- The threshold a flip compares its draw against. -/
@[trust_claim] noncomputable def value {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
    Threshold threshold → Env base context → base.Refined .unitInterval
  | .literal given, _ => Carrier.Uniform.intervalLiteral given
  | .parameter bound, environment => bound.get base environment

@[trust_claim] theorem pure {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
    Threshold threshold → Pure threshold
  | .literal _ => rfl
  | .parameter _ => rfl

/-- The threshold ignores the draw it is compared against. -/
@[trust_claim] theorem eval_eq {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀}
    (expression : Threshold threshold) (pure : Pure threshold) (draw : base.Refined .unitInterval)
    (environment : Env base context) :
    threshold.eval base pure (draw, environment) = expression.value environment := by
  cases expression <;> simp only [phrase_eval] <;> rfl

end Threshold

namespace Weight

/-- Evaluate a weight in an environment. -/
@[trust_claim] noncomputable def value {depth : Nat} {context : Ctx} {weight : context ⊢ ℝ≥0} :
    Weight depth weight → Env base context → base.Refined .nonneg
  | .literal given, _ => ⟨base.rat given.val, base.rat_mem given.property⟩
  | .parameter bound, environment => bound.get base environment
  | .ite condition high low, environment =>
      cond (condition.eval (Valuation.of environment)) (high.value environment)
        (low.value environment)

@[trust_claim] theorem pure {depth : Nat} {context : Ctx} {weight : context ⊢ ℝ≥0} :
    Weight depth weight → Pure weight
  | .literal _ => rfl
  | .parameter _ => rfl
  | .ite condition high low =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure, Bool.and_eq_true_iff.mpr ⟨high.pure, low.pure⟩⟩

/-- The source evaluation of a weight is its evidence's value. -/
@[trust_claim] theorem eval_eq {depth : Nat} {context : Ctx} {weight : context ⊢ ℝ≥0}
    (expression : Weight depth weight) (pure : Pure weight) (environment : Env base context) :
    weight.eval base pure environment = expression.value environment := by
  induction expression with
  | literal value => simp only [phrase_eval] <;> rfl
  | parameter bound => simp only [phrase_eval] <;> rfl
  | ite condition high low highEq lowEq =>
      simp only [phrase_eval, condition.eval_eq, highEq, lowEq, Weight.value]
      cases condition.eval (Valuation.of environment) <;> rfl

end Weight

namespace Table

/-- The literal a table reads at the finite values in scope. -/
@[trust_claim] def pick {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace}
    {form : LiteralForm place ty} {value : context ⊢ ty} :
    Table depth form value → Valuation context → form.Carrier
  | .literal _ given, _ => given
  | .lookup table index, valuation => table.pick valuation (index.eval valuation).1

@[trust_claim] theorem pure {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace}
    {form : LiteralForm place ty} {value : context ⊢ ty} : Table depth form value → Pure value
  | .literal _ _ => rfl
  | .lookup table index => Bool.and_eq_true_iff.mpr ⟨table.pure, index.pure⟩

/-- The source evaluation of a table is the literal its evidence reads. -/
@[trust_claim] theorem eval_eq {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace}
    {form : LiteralForm place ty} {value : context ⊢ ty} (table : Table depth form value)
    (pure : Pure value) (environment : Env base context) :
    value.eval base pure environment = form.denote base (table.pick (Valuation.of environment)) := by
  induction table with
  | literal form given => simp only [phrase_eval] <;> rfl
  | lookup table index tableEq =>
      simp only [phrase_eval, tableEq, index.eval_eq, Table.pick]
      rfl

end Table

end RePPL.Inference.Circuits.Discrete.Fragment
