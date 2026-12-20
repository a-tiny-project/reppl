module

public import RePPL.Ch.Meaning.Space.Values
public import Probability.Tree.Map
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Relation

open Probability

mutual
/-- QBS functions agree with raw evaluation on related arguments. The raw arrow
carrier also contains functions with no QBS measurability evidence. Trees agree
when they have one shape and related fields. -/
def Related : (ty : Syntax.Type.Ty) → (Types.space ty).Carrier → ty.denote Carrier.Base.base → Prop
  | .unit, semantic, raw => semantic = raw
  | .bool, semantic, raw => semantic = raw
  | .atom, semantic, raw => semantic = raw
  | .nat, semantic, raw => semantic = raw
  | .real _, semantic, raw => semantic = raw
  | .index _, semantic, raw => semantic = raw
  | .product left right, semantic, raw =>
      Related left semantic.1 raw.1 ∧ Related right semantic.2 raw.2
  | .sum left right, semantic, raw =>
      match semantic, raw with
      | .inl semantic, .inl raw => Related left semantic raw
      | .inr semantic, .inr raw => Related right semantic raw
      | _, _ => False
  | .arrow argument result, semantic, raw =>
      ∀ left right, Related argument left right → Related result (semantic left) (raw right)
  | .tensor _ element, semantic, raw => ∀ index, Related element (semantic index) (raw index)
  | .thunk _ _, _, _ => False
  | .data children fields _, semantic, raw =>
      Probability.Tree.Lift
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
          Fields.fieldRelated fields sort ctor.val)
        semantic raw
/-- Agreement of a declaration's field, by sort and constructor position. -/
def Fields.fieldRelated :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort ctor : Nat) →
      (Types.Fields.fieldSpace fields sort ctor).Carrier →
      fields.fieldDenote Carrier.Base.base sort ctor →
      Prop
  | _, .nil, _, _, semantic, raw => semantic = raw
  | _, .cons head _, 0, ctor, semantic, raw => FieldList.fieldRelated head ctor semantic raw
  | _, .cons _ tail, sort + 1, ctor, semantic, raw =>
      Fields.fieldRelated tail sort ctor semantic raw
/-- Agreement of a constructor's field, by position. -/
def FieldList.fieldRelated :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (ctor : Nat) →
      (Types.FieldList.fieldSpace fields ctor).Carrier →
      fields.fieldDenote Carrier.Base.base ctor →
      Prop
  | _, .nil, _, semantic, raw => semantic = raw
  | _, .cons field _, 0, semantic, raw => Related field semantic raw
  | _, .cons _ tail, ctor + 1, semantic, raw => FieldList.fieldRelated tail ctor semantic raw
end

/-- Context agreement follows the same typed de Bruijn product as both evaluators. -/
def EnvironmentsRelated :
    (context : Syntax.Core.Ctx) →
      (Types.environment context).Carrier →
      Syntax.Core.Env Carrier.Base.base context →
      Prop
  | [], _, _ => True
  | ty :: context, semantic, raw =>
      Related ty semantic.1 raw.1 ∧ EnvironmentsRelated context semantic.2 raw.2

@[trust_claim] theorem lookup_related {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var context ty) (semantic : (Types.environment context).Carrier)
    (raw : Syntax.Core.Env Carrier.Base.base context)
    (related : EnvironmentsRelated context semantic raw) :
    Related ty (Types.lookup boundVar semantic) (boundVar.get Carrier.Base.base raw) := by
  induction boundVar with
  | head => exact related.1
  | tail boundVar induction => exact induction semantic.2 raw.2 related.2

/-- Argument tuples relate componentwise, like environments. -/
def ArgumentsRelated :
    (types : List Syntax.Type.Ty) →
      (Types.environment types).Carrier →
      Syntax.Core.Args.Denote Carrier.Base.base types →
      Prop
  | [], _, _ => True
  | ty :: types, semantic, raw =>
      Related ty semantic.1 raw.1 ∧ ArgumentsRelated types semantic.2 raw.2

/-- Judgment agreement at a pair of environments. Raw evaluation gives code no
meaning, so code relates trivially. -/
def JudgmentRelated {context : Syntax.Core.Ctx} :
    (judgment : Syntax.Core.Judgment) →
      (Values.judgmentSpace judgment).Carrier →
      Syntax.Core.Env Carrier.Base.base context →
      Syntax.Core.JDen Carrier.Base.base context judgment →
      Prop
  | .val ty, semantic, raw, evaluation => Related ty semantic (evaluation raw)
  | .args types, semantic, raw, evaluation => ArgumentsRelated types semantic (evaluation raw)
  | .code _ _, _, _, _ => True

/-- A literal's QBS point is its value. -/
@[trust_claim] theorem literal_related :
    {place : Syntax.Core.LiteralPlace} →
      {ty : Syntax.Type.Ty} →
      (form : Syntax.Core.LiteralForm place ty) →
      (value : form.Carrier) →
      Related ty (Values.literalPoint form value) (form.denote Carrier.Base.base value)
  | _, _, .bool, _ | _, _, .nat, _ | _, _, .real _, _
  | _, _, .atom, _ | _, _, .index _, _ => rfl
  | _, _, .product left right, value =>
      ⟨literal_related left value.1, literal_related right value.2⟩
  | _, _, .tensor _ element, value => fun index => literal_related element (value.apply index)

@[trust_claim] theorem encodeList_related (shape : Syntax.Type.Shape) :
    (items : List (Syntax.Type.Shape.Index shape)) →
      Related (.list (.index shape)) (FirstOrder.List.encode (element := .index shape) items)
        (Syntax.Core.encodeList Carrier.Base.base (.index shape) items)
  | [] => by
      rw [FirstOrder.List.encode_nil]
      exact .node _ rfl fun index => index.elim0
  | _ :: rest => by
      rw [FirstOrder.List.encode_cons]
      refine .node _ rfl fun index => ?_
      cases index with
      | mk index bound =>
          cases index with
          | zero => exact encodeList_related shape rest
          | succ index =>
              change index + 1 < 1 at bound
              omega

@[trust_claim] theorem nullaryValue_related :
    {result : Syntax.Type.Ty} →
      (op : Syntax.Core.NullaryOp result) →
      Related result (Operations.nullaryValue op) (op.eval Carrier.Base.base)
  | _, .pi => rfl
  | _, .positions shape => encodeList_related shape _

@[trust_claim] theorem unaryValue_related {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result) (semantic : (Types.space operand).Carrier)
    (raw : operand.denote Carrier.Base.base) (related : Related operand semantic raw) :
    Related result ((Operations.unaryValue op).toFun semantic) (op.eval Carrier.Base.base raw) := by
  cases op <;> cases related
  case classify.refl d =>
    show Related (.sum .unit (.real d)) (Carrier.Base.base.classify d semantic.val)
      (Carrier.Base.base.classify d semantic.val)
    cases Carrier.Base.base.classify d semantic.val <;> rfl
  all_goals rfl

/-- A binary operation's morphism sends related input pairs to related outputs. -/
@[trust_claim] theorem binaryValue_related {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) (leftSemantic : (Types.space left).Carrier)
    (leftRaw : left.denote Carrier.Base.base) (rightSemantic : (Types.space right).Carrier)
    (rightRaw : right.denote Carrier.Base.base) (leftRelated : Related left leftSemantic leftRaw)
    (rightRelated : Related right rightSemantic rightRaw) :
    Related result ((Operations.binaryValue op).toFun (leftSemantic, rightSemantic))
      (op.eval Carrier.Base.base leftRaw rightRaw) := by
  cases op <;> cases leftRelated <;> cases rightRelated <;> rfl

end RePPL.Ch.Meaning.Space.Relation
