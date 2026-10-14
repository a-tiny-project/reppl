import RePPL.Ch.Semantics.Uniform
import RePPL.Ch.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Probability
open RePPL.Ch
open RePPL.Ch.Semantics (base)

/-! A discrete fragment is Church code that returns a Boolean and draws only
flips. Its draws may sit inside the arms of a random branch, it may score by a
weight that tests earlier Booleans, and its thresholds and weights may be
parameters bound outside it. The evidence here is syntax. Recognition inspects
the source and never accepts a semantic premise. -/

/-- The Boolean syntax a fragment reads: a variable, a literal, or a
conditional. -/
@[trust_claim] inductive Boolean : {context : Ctx} → (context ⊢ 𝔹) → Type where
  | var {context : Ctx} (bound : Var context (ty% 𝔹)) : Boolean (Val.var bound)
  | literal {context : Ctx} (value : Bool) : Boolean (Val.bool (context := context) value)
  | ite {context : Ctx} {condition left right : context ⊢ 𝔹} :
      Boolean condition → Boolean left → Boolean right →
      Boolean (Val.ite condition left right)

/-- A flip threshold, read under the Uniform draw it compares against: a
literal, or a parameter bound outside the draw. -/
@[trust_claim] inductive Threshold : {context : Ctx} → ((context, 𝕀) ⊢ 𝕀) → Type where
  | literal {context : Ctx} (value : IntervalLiteral) :
      Threshold (context := context) (Val.interval value)
  | parameter {context : Ctx} (bound : Var context (ty% 𝕀)) :
      Threshold (Val.var (.tail bound))

/-- A score weight: Boolean tests over literal or parameter leaves. -/
@[trust_claim] inductive Weight : {context : Ctx} → (context ⊢ ℝ≥0) → Type where
  | literal {context : Ctx} (value : NNRat) : Weight (Val.nnrat (context := context) value)
  | parameter {context : Ctx} (bound : Var context (ty% ℝ≥0)) : Weight (Val.var bound)
  | ite {context : Ctx} {condition : context ⊢ 𝔹} {high low : context ⊢ ℝ≥0} :
      Boolean condition → Weight high → Weight low → Weight (Val.ite condition high low)

/-- The fragment grammar. A draw is a flip, a bind names a Boolean, a score
weighs the rest of the fragment, and a branch selects one of two arms that
may draw but not score. The arms are probability code, so they hold no
score. -/
@[trust_claim] inductive Fragment : {context : Ctx} → {grade : Grade} → Code context grade (ty% 𝔹) → Type where
  | ret {context : Ctx} {value : context ⊢ 𝔹} : Boolean value → Fragment (Code.ret value)
  | flip {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
      Threshold threshold →
      Fragment (Code.bind Uniform (Code.ret (Val.intervalLt (Val.var .head) threshold)))
  | bind {context : Ctx} {left right : Grade} {first : Code context left (ty% 𝔹)}
      {body : Code (.bool :: context) right (ty% 𝔹)} :
      Fragment first → Fragment body → Fragment (Code.bind first body)
  | score {context : Ctx} {right : Grade} {weight : context ⊢ ℝ≥0}
      {body : Code (.unit :: context) right (ty% 𝔹)} :
      Weight weight → Fragment body → Fragment (Code.bind (Code.score weight) body)
  | branch {context : Ctx} {condition : context ⊢ 𝔹}
      {left right : (context, Unit) ⊢ Prob 𝔹} :
      Boolean condition → Fragment left → Fragment right →
      Fragment (Code.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit))
        left right)
  | lift {context : Ctx} {body : context ⊢ Prob 𝔹} :
      Fragment body → Fragment (Code.lift body)

/-- A literal flip is a fragment by `Fragment.flip`, with no rewriting. -/
example {context : Ctx} (threshold : IntervalLiteral) :
    Fragment (Code.flip (context := context) threshold) :=
  .flip (.literal threshold)

/-- The Booleans in scope. Circuits read only these, so compilation stays
computable while the semantics reads the whole environment. -/
abbrev Valuation (context : Ctx) : Type := Var context .bool → Bool

namespace Valuation

/-- Bind a Boolean. -/
def bool {context : Ctx} (valuation : Valuation context) (value : Bool) :
    Valuation (.bool :: context)
  | .head => value
  | .tail bound => valuation bound

/-- Bind a unit. -/
def unit {context : Ctx} (valuation : Valuation context) : Valuation (.unit :: context)
  | .tail bound => valuation bound

/-- The Booleans of an environment. -/
@[trust_claim] noncomputable def of {context : Ctx} (environment : Env base context) : Valuation context :=
  fun bound => bound.get base environment

@[trust_claim] theorem of_bool {context : Ctx} (value : Bool) (environment : Env base context) :
    of (context := .bool :: context) (value, environment) = (of environment).bool value := by
  funext bound
  cases bound <;> rfl

@[trust_claim] theorem of_unit {context : Ctx} (environment : Env base context) :
    of (context := .unit :: context) ((), environment) = (of environment).unit := by
  funext bound
  cases bound
  rfl

end Valuation

namespace Boolean

/-- Evaluate Boolean syntax at the Booleans in scope. -/
@[trust_claim] def eval {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean value → Valuation context → Bool
  | .var bound, valuation => valuation bound
  | .literal value, _ => value
  | .ite condition left right, valuation =>
      cond (condition.eval valuation) (left.eval valuation) (right.eval valuation)

/-- Admitted Boolean syntax is thunk-free, so it evaluates. -/
@[trust_claim] theorem pure {context : Ctx} {value : context ⊢ 𝔹} : Boolean value → Pure value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure,
        Bool.and_eq_true_iff.mpr ⟨left.pure, right.pure⟩⟩

/-- The source evaluation of Boolean syntax is its evidence's evaluation. -/
@[trust_claim] theorem eval_eq {context : Ctx} {value : context ⊢ 𝔹} (expression : Boolean value)
    (pure : Pure value) (environment : Env base context) :
    value.eval base pure environment = expression.eval (Valuation.of environment) := by
  induction expression with
  | var bound => rfl
  | literal value => rfl
  | ite condition left right conditionEq leftEq rightEq =>
      simp only [Phrase.eval, conditionEq, leftEq, rightEq, Boolean.eval]
      cases condition.eval (Valuation.of environment) <;> rfl

/-- What recognition can return at a judgment: Boolean evidence for a Boolean
value, and nothing anywhere else. -/
def Candidate (context : Ctx) : (judgment : Judgment) → Phrase context judgment → Type
  | .val .bool, value => Boolean value
  | _, _ => Empty

private def recognizeAt : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Option (Candidate context judgment phrase)
  | _, _, .var (ty := .bool) bound => some (Boolean.var bound)
  | _, _, .bool value => some (Boolean.literal value)
  | _, _, .ite (result := .bool) condition left right => do
      let condition : Boolean condition ← recognizeAt condition
      let left : Boolean left ← recognizeAt left
      let right : Boolean right ← recognizeAt right
      return Boolean.ite condition left right
  | _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- Recognize Boolean syntax. -/
@[trust_claim] def recognize {context : Ctx} (value : context ⊢ 𝔹) : Option (Boolean value) :=
  recognizeAt value

end Boolean

namespace Threshold

/-- The threshold a flip compares its draw against. -/
@[trust_claim] noncomputable def value {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
    Threshold threshold → Env base context → base.unitInterval
  | .literal given, _ => base.intervalLiteral given
  | .parameter bound, environment => bound.get base environment

@[trust_claim] theorem pure {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
    Threshold threshold → Pure threshold
  | .literal _ => rfl
  | .parameter _ => rfl

/-- The threshold ignores the draw it is compared against. -/
@[trust_claim] theorem eval_eq {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀}
    (expression : Threshold threshold) (pure : Pure threshold)
    (draw : base.unitInterval) (environment : Env base context) :
    threshold.eval base pure (draw, environment) = expression.value environment := by
  cases expression <;> rfl

end Threshold

namespace Weight

/-- Evaluate a weight in an environment. -/
@[trust_claim] noncomputable def value {context : Ctx} {weight : context ⊢ ℝ≥0} :
    Weight weight → Env base context → base.nnreal
  | .literal given, _ => base.nnrealLiteral given
  | .parameter bound, environment => bound.get base environment
  | .ite condition high low, environment =>
      cond (condition.eval (Valuation.of environment)) (high.value environment)
        (low.value environment)

@[trust_claim] theorem pure {context : Ctx} {weight : context ⊢ ℝ≥0} : Weight weight → Pure weight
  | .literal _ => rfl
  | .parameter _ => rfl
  | .ite condition high low =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure,
        Bool.and_eq_true_iff.mpr ⟨high.pure, low.pure⟩⟩

/-- The source evaluation of a weight is its evidence's value. -/
@[trust_claim] theorem eval_eq {context : Ctx} {weight : context ⊢ ℝ≥0} (expression : Weight weight)
    (pure : Pure weight) (environment : Env base context) :
    weight.eval base pure environment = expression.value environment := by
  induction expression with
  | literal value => rfl
  | parameter bound => rfl
  | ite condition high low highEq lowEq =>
      simp only [Phrase.eval, condition.eval_eq, highEq, lowEq, Weight.value]
      cases condition.eval (Valuation.of environment) <;> rfl

/-- What recognition can return at a judgment: weight evidence for a
nonnegative value, and nothing anywhere else. -/
def Candidate (context : Ctx) : (judgment : Judgment) → Phrase context judgment → Type
  | .val .nnreal, value => Weight value
  | _, _ => Empty

private def recognizeAt : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Option (Candidate context judgment phrase)
  | _, _, .nnrat value => some (Weight.literal value)
  | _, _, .var (ty := .nnreal) bound => some (Weight.parameter bound)
  | _, _, .ite (result := .nnreal) condition high low => do
      let high : Weight high ← recognizeAt high
      let low : Weight low ← recognizeAt low
      return Weight.ite (← Boolean.recognize condition) high low
  | _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- Recognize a score weight. -/
@[trust_claim] def recognize {context : Ctx} (weight : context ⊢ ℝ≥0) : Option (Weight weight) :=
  recognizeAt weight

end Weight

/-- What each source phrase summarizes to during recognition. The Uniform
draw, a threshold return and a score are parts of a fragment that are not
fragments themselves. -/
private inductive Summary : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Type where
  | fragment {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)} :
      Fragment source → Summary source
  | uniform {context : Ctx} : Summary (Uniform (context := context))
  | threshold {context : Ctx} {threshold : (context, 𝕀) ⊢ 𝕀} :
      Threshold threshold →
      Summary (Code.ret (Val.intervalLt
        (Val.var (.head : Var (.unitInterval :: context) (ty% 𝕀))) threshold))
  | score {context : Ctx} {weight : context ⊢ ℝ≥0} :
      Weight weight → Summary (Code.score weight)

private def summarizeReturn {context : Ctx} : {result : Ty} →
    (value : context ⊢ result) → Option (Summary (Code.ret value))
  | _, .intervalLt (.var .head) (.interval literal) =>
      some (.threshold (.literal literal))
  | _, .intervalLt (.var .head) (.var (.tail bound)) =>
      some (.threshold (.parameter bound))
  | .bool, value => return .fragment (.ret (← Boolean.recognize value))
  | _, _ => none

private def summarize : {context : Ctx} → {judgment : Judgment} →
    (source : Phrase context judgment) → Option (Summary source)
  | _, _, .ret value => summarizeReturn value
  | _, _, .prim .uniform .argsNil => some .uniform
  | _, _, .score weight => return .score (← Weight.recognize weight)
  | _, _, .lift source => do
      match (dependent := true) ← summarize source with
      | .fragment body => return .fragment (.lift body)
      | _ => none
  | _, _, .bind first body => do
      match (dependent := true) ← summarize first, ← summarize body with
      | .uniform, .threshold threshold => return .fragment (.flip threshold)
      | .fragment first, .fragment body => return .fragment (.bind first body)
      | .score weight, .fragment body => return .fragment (.score weight body)
      | _, _ => none
  | _, _, .sumCases (grade := .prob) (.ite condition (.inl .unit) (.inr .unit)) left right => do
      match (dependent := true) ← summarize left, ← summarize right with
      | .fragment left, .fragment right =>
          return .fragment (.branch (← Boolean.recognize condition) left right)
      | _, _ => none
  | _, _, _ => none
termination_by structural _ _ source => source

private def Summary.asFragment {context : Ctx} {grade : Grade}
    {source : Code context grade (ty% 𝔹)} : Summary source → Option (Fragment source)
  | .fragment found => some found
  | _ => none

/-- Recognize a discrete fragment. Recognition is structural over the source,
so a closed program's recognition reduces by `rfl`. -/
@[trust_claim] def Fragment.recognize {context : Ctx} {grade : Grade} (source : Code context grade (ty% 𝔹)) :
    Option (Fragment source) := do
  (← summarize source).asFragment

end RePPL.Ag.Reflection.Discrete
