import RePPL.Ch.HigherOrder.Values
import Problib.Relation.List
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- QBS functions agree with raw evaluation on related arguments. The raw arrow
carrier also contains functions with no QBS measurability evidence. -/
def Related : (ty : Ty) → (space ty).Carrier → ty.denote Semantics.base → Prop
  | .unit, semantic, raw => semantic = raw
  | .bool, semantic, raw => semantic = raw
  | .atom, semantic, raw => semantic = raw
  | .nat, semantic, raw => semantic = raw
  | .real, semantic, raw => semantic = raw
  | .nnreal, semantic, raw => semantic = raw
  | .positive, semantic, raw => semantic = raw
  | .unitInterval, semantic, raw => semantic = raw
  | .index _, semantic, raw => semantic = raw
  | .product left right, semantic, raw =>
      Related left semantic.1 raw.1 ∧ Related right semantic.2 raw.2
  | .sum left right, semantic, raw => match semantic, raw with
      | .inl semantic, .inl raw => Related left semantic raw
      | .inr semantic, .inr raw => Related right semantic raw
      | _, _ => False
  | .arrow argument result, semantic, raw =>
      ∀ left right, Related argument left right → Related result (semantic left) (raw right)
  | .tensor _ element, semantic, raw =>
      ∀ index, Related element (semantic index) (raw index)
  | .list element, semantic, raw => Problib.Relation.ListLift (Related element) semantic raw
  | .thunk _ _, _, _ => False

/-- Context agreement follows the same typed de Bruijn product as both evaluators. -/
def EnvironmentsRelated : (context : Ctx) → (environment context).Carrier →
    Env Semantics.base context → Prop
  | [], _, _ => True
  | ty :: context, semantic, raw =>
      Related ty semantic.1 raw.1 ∧ EnvironmentsRelated context semantic.2 raw.2

@[trust_claim] theorem lookup_related {context : Ctx} {ty : Ty} (boundVar : Var context ty)
    (semantic : (environment context).Carrier) (raw : Env Semantics.base context)
    (related : EnvironmentsRelated context semantic raw) :
    Related ty (lookup boundVar semantic) (boundVar.get Semantics.base raw) := by
  induction boundVar with
  | head => exact related.1
  | tail boundVar induction => exact induction semantic.2 raw.2 related.2

/-- Argument tuples relate componentwise, like environments. -/
def ArgumentsRelated : (types : List Ty) → (environment types).Carrier →
    Args.Denote Semantics.base types → Prop
  | [], _, _ => True
  | ty :: types, semantic, raw =>
      Related ty semantic.1 raw.1 ∧ ArgumentsRelated types semantic.2 raw.2

/-- Judgment agreement at a pair of environments. Raw evaluation gives code no
meaning, so code relates trivially. -/
def JudgmentRelated {context : Ctx} : (judgment : Judgment) → (judgmentSpace judgment).Carrier →
    Env Semantics.base context → JDen Semantics.base context judgment → Prop
  | .val ty, semantic, raw, evaluation => Related ty semantic (evaluation raw)
  | .args types, semantic, raw, evaluation => ArgumentsRelated types semantic (evaluation raw)
  | .code _ _, _, _, _ => True

/-- A literal's QBS point is its value. -/
@[trust_claim] theorem literal_related : {ty : Ty} → (kind : LiteralType ty) → (value : kind.Carrier) →
    Related ty (literalPoint kind value) (kind.denote Semantics.base value)
  | _, .bool, _ | _, .nat, _ | _, .real, _ | _, .nnreal, _ | _, .positive, _
  | _, .unitInterval, _ | _, .index _, _ => rfl
  | _, .product left right, value => ⟨literal_related left value.1, literal_related right value.2⟩
  | _, .tensor _ element, value => fun index => literal_related element (value.apply index)

/-- A constant's point is its value. -/
@[trust_claim] theorem nullaryValue_related : {result : Ty} → (op : NullaryOp result) →
    Related result (nullaryValue op) (op.eval Semantics.base)
  | _, .positivePi => rfl

/-- A unary operation's morphism sends related inputs to related outputs. -/
@[trust_claim] theorem unaryValue_related {operand result : Ty} (op : UnaryOp operand result)
    (semantic : (space operand).Carrier) (raw : operand.denote Semantics.base)
    (related : Related operand semantic raw) :
    Related result ((unaryValue op).toFun semantic) (op.eval Semantics.base raw) := by
  cases op <;> cases related
  case toPositive.refl =>
    show Related (ty% Unit ⊕ ℝ>0) (Semantics.base.toPositive semantic)
      (Semantics.base.toPositive semantic)
    cases Semantics.base.toPositive semantic <;> rfl
  all_goals rfl

/-- A binary operation's morphism sends related input pairs to related outputs. -/
@[trust_claim] theorem binaryValue_related {left right result : Ty}
    (op : BinaryOp left right result)
    (leftSemantic : (space left).Carrier) (leftRaw : left.denote Semantics.base)
    (rightSemantic : (space right).Carrier) (rightRaw : right.denote Semantics.base)
    (leftRelated : Related left leftSemantic leftRaw)
    (rightRelated : Related right rightSemantic rightRaw) :
    Related result ((binaryValue op).toFun (leftSemantic, rightSemantic))
      (op.eval Semantics.base leftRaw rightRaw) := by
  cases op <;> cases leftRelated <;> cases rightRelated <;> rfl

/-- Fundamental compatibility with the existing Church evaluator. Its premises
restrict the source fragment and relate inputs, not the desired output equality. -/
@[trust_claim] theorem meaning_related {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (supported : Supported phrase) [notCode : NotCode judgment]
    (semantic : (environment context).Carrier)
    (raw : Env Semantics.base context)
    (related : EnvironmentsRelated context semantic raw) :
    JudgmentRelated judgment (meaning phrase supported semantic) raw
      (phrase.eval Semantics.base supported) := by
  induction phrase generalizing notCode with
  | var boundVar => exact lookup_related boundVar semantic raw related
  | unit | bool | atom | nat | real | nnrat | positive | interval | argsNil => trivial
  | literal form value => exact literal_related form.kind value
  | nullary op => exact nullaryValue_related op
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur => trivial
  | thunk => nomatch supported
  | atomEq left right leftIH rightIH =>
      exact congr (congrArg atomEqual
        (leftIH (Pure.left supported) semantic raw related))
        (rightIH (Pure.right supported) semantic raw related)
  | indexEq left right leftIH rightIH =>
      exact congr (congrArg (Shape.indexEqual _)
        (leftIH (Pure.left supported) semantic raw related))
        (rightIH (Pure.right supported) semantic raw related)
  | indexArith op left right leftIH rightIH =>
      have leftEqual := leftIH (Pure.left supported) semantic raw related
      have rightEqual := rightIH (Pure.right supported) semantic raw related
      change Related (Checked _)
        (op.eval ((meaning left (Pure.left supported)) semantic)
          ((meaning right (Pure.right supported)) semantic))
        (op.eval (left.eval Semantics.base (Pure.left supported) raw)
          (right.eval Semantics.base (Pure.right supported) raw))
      simp only [JudgmentRelated, Related] at leftEqual rightEqual
      rw [leftEqual, rightEqual]
      cases op <;> simp only [IndexArith.eval] <;> split <;> rfl
  | pair left right leftIH rightIH =>
      exact ⟨leftIH (Pure.left supported) semantic raw related,
        rightIH (Pure.right supported) semantic raw related⟩
  | listNil => exact .nil
  | listCons head tail headIH tailIH =>
      exact .cons (headIH (Pure.left supported) semantic raw related)
        (tailIH (Pure.right supported) semantic raw related)
  | listView child induction =>
      have agreement := induction supported semantic raw related
      change Related (.sum .unit (.product _ (.list _))) _ _
      simp only [meaning_listView, Phrase.eval]
      change Problib.Relation.ListLift _ _ _ at agreement
      generalize hs : meaning child supported semantic = semanticList at agreement ⊢
      generalize hr : child.eval Semantics.base supported raw = rawList at agreement ⊢
      cases agreement with
      | nil => rfl
      | cons head tail => exact ⟨head, tail⟩
  | listFold step initial values stepIH initialIH valuesIH =>
      have steps := stepIH (Pure.left supported) semantic raw related
      have start := initialIH (Pure.left (Pure.right supported)) semantic raw related
      have lists := valuesIH (Pure.right (Pure.right supported)) semantic raw related
      simp only [JudgmentRelated, meaning_listFold, Phrase.eval]
      change Problib.Relation.ListLift _ _ _ at lists
      generalize hs : meaning values (Pure.right (Pure.right supported)) semantic = semanticList at lists ⊢
      generalize hr : values.eval Semantics.base (Pure.right (Pure.right supported)) raw = rawList at lists ⊢
      clear hs hr
      induction lists with
      | nil => exact start
      | cons head tail induction => exact steps _ _ head _ _ induction
  | argsCons first rest firstIH restIH =>
      exact ⟨firstIH (Pure.left supported) semantic raw related,
        restIH (Pure.right supported) semantic raw related⟩
  | projectFirst child induction =>
      exact (induction (Pure.right (Pure.right supported)) semantic raw related).1
  | projectSecond child induction =>
      exact (induction (Pure.right (Pure.right supported)) semantic raw related).2
  | inl child induction => exact induction (Pure.right (Pure.right supported)) semantic raw related
  | inr child induction => exact induction (Pure.right (Pure.right supported)) semantic raw related
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      have agreement := scrutineeIH (Pure.left supported) semantic raw related
      simp only [JudgmentRelated] at agreement leftIH rightIH ⊢
      simp only [meaning_valueSumCases, Phrase.eval, sumCases_apply]
      cases semanticCase : meaning scrutinee (Pure.left supported) semantic <;>
        cases rawCase : scrutinee.eval Semantics.base (Pure.left supported) raw <;>
        simp only [semanticCase, rawCase, Related] at agreement
      · exact leftIH (Pure.left (Pure.right supported)) _ _ ⟨agreement, related⟩
      · exact rightIH (Pure.right (Pure.right supported)) _ _ ⟨agreement, related⟩
  | lam body induction =>
      intro left right argumentRelated
      exact induction (Pure.right (Pure.right supported)) (left, semantic) (right, raw)
        ⟨argumentRelated, related⟩
  | app function argument functionIH argumentIH =>
      exact functionIH (Pure.left supported) semantic raw related _ _
        (argumentIH (Pure.right supported) semantic raw related)
  | ite condition left right conditionIH leftIH rightIH =>
      have equal : meaning condition (Pure.left supported) semantic =
          condition.eval Semantics.base (Pure.left supported) raw :=
        conditionIH (Pure.left supported) semantic raw related
      simp only [JudgmentRelated, meaning_ite, choose, Phrase.eval]
      rw [equal]
      cases condition.eval Semantics.base (Pure.left supported) raw
      · exact rightIH (Pure.right (Pure.right supported)) semantic raw related
      · exact leftIH (Pure.left (Pure.right supported)) semantic raw related
  | binary op left right leftIH rightIH =>
      exact binaryValue_related op _ _ _ _
        (leftIH (Pure.left supported) semantic raw related)
        (rightIH (Pure.right supported) semantic raw related)
  | unary op child childIH =>
      exact unaryValue_related op _ _ (childIH supported semantic raw related)
  | reduce op numeric child childIH =>
      cases numeric with
      | real =>
          exact congrArg (Semantics.base.realReduce op)
            (funext (childIH supported semantic raw related))
      | nnreal =>
          exact congrArg (Semantics.base.nnrealReduce op)
            (funext (childIH supported semantic raw related))
  | tabulate body induction =>
      intro index
      exact induction supported (index, semantic) (index, raw) ⟨rfl, related⟩
  | tensorIndex tensor index tensorIH indexIH =>
      have equal : meaning index (Pure.right supported) semantic =
          index.eval Semantics.base (Pure.right supported) raw :=
        indexIH (Pure.right supported) semantic raw related
      have result := tensorIH (Pure.left supported) semantic raw related
        (index.eval Semantics.base (Pure.right supported) raw)
      change Related _ (meaning tensor (Pure.left supported) semantic
        (meaning index (Pure.right supported) semantic)) _
      rw [equal]
      exact result

/-- Closed Boolean observations agree exactly, even after higher-order computation. -/
@[trust_claim] theorem meaning_bool_eval (value : ⊢ 𝔹) (supported : Supported value) :
    meaning value supported () = value.eval Semantics.base supported () :=
  meaning_related value supported () () trivial

end RePPL.Ch.HigherOrder
