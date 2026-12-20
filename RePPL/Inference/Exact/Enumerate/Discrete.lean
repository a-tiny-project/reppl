module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Exact.Enumerate.Universe
public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Carrier.Space
meta import Trust.Claim

@[expose] public section

/-! # Discrete outcome types

A first-order type built from unit, bool, the naturals, atoms, indices, products
and sums is discrete: a Church program decides equality of two of its values,
and its values have an injective code in the naturals. A table of weighted rows
over such a type reads its weight at a point by comparing rows with the point.

`Discrete τ` is that evidence, and every finite universe is discrete
(`Universe.discrete`), so equality has this one form for both. It says nothing of
whether the type has a value: an empty index is discrete, and its only finite
measure is zero. A draw needs a value to fall back on, and `Point τ` is that
evidence, which `Discrete.point?` reads off a type that has one. A sum has a point
when either arm does. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Countable RePPL.Ch.Syntax.Type Probability.Algebra

/-- Evidence that a type's values are discrete: countable, with a Church
equality. An index may be empty. -/
inductive Discrete : Ty → Type where
  | unit : Discrete .unit
  | bool : Discrete .bool
  | nat : Discrete .nat
  | atom : Discrete .atom
  | index (shape : Shape) : Discrete (.index shape)
  | product {left right : Ty} : Discrete left → Discrete right → Discrete (.product left right)
  | sum {left right : Ty} : Discrete left → Discrete right → Discrete (.sum left right)

/-- A value of a type that a program can name at any context, and so a draw's
fallback when its table has no weight. -/
structure Discrete.Point (ty : Ty) where
  value : {context : Ctx} → Val context ty
  pure : ∀ {context : Ctx}, Syntax.Core.Pure (value (context := context))

namespace Discrete

open Universe (letIn letIn_pure eval_letIn eval_weaken)

/-- The first point of a shape whose extents are all positive. -/
def firstIndex? : (shape : Shape) → Option (Shape.Index shape)
  | [] => some ()
  | extent :: rest =>
      if empty : extent = 0 then none
      else (firstIndex? rest).map fun tail => (⟨0, Nat.pos_of_ne_zero empty⟩, tail)

/-- Read the evidence off a type, refusing every type outside the grammar. -/
def infer : (ty : Ty) → Option (Discrete ty)
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .atom => some .atom
  | .index shape => some (.index shape)
  | .product left right => do return .product (← infer left) (← infer right)
  | .sum left right => do return .sum (← infer left) (← infer right)
  | _ => none

/-- A discrete type is first-order. -/
theorem firstOrder : {ty : Ty} → Discrete ty → Syntax.FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .atom => .atom
  | _, .index shape => .index shape
  | _, .product left right => .product left.firstOrder right.firstOrder
  | _, .sum left right => .sum left.firstOrder right.firstOrder

/-- A discrete type's values are total. -/
theorem ty_total : {ty : Ty} → Discrete ty → ty.total = true
  | _, .unit | _, .bool | _, .nat | _, .atom | _, .index _ => rfl
  | _, .product left right | _, .sum left right => by
      simp only [total_reads, left.ty_total, right.ty_total, Bool.and_self]

/-- The first point of a discrete type that has one: a sum's left arm before its
right, and `none` at a type with no value. -/
def point? : {ty : Ty} → Discrete ty → Option (Point ty)
  | _, .unit => some ⟨fun {context} => (ch% () : Val context .unit), rfl⟩
  | _, .bool => some ⟨fun {context} => (ch% false : Val context .bool), rfl⟩
  | _, .nat => some ⟨fun {context} => (ch% 0 : Val context .nat), rfl⟩
  | _, .atom => some ⟨fun {context} => (ch% "" : Val context .atom), rfl⟩
  | _, .index shape =>
      (firstIndex? shape).map fun witness =>
        ⟨fun {context} => (ch% (witness : Fin shape) : Val context (.index shape)), rfl⟩
  | _, .product left right =>
      do
        let first ← left.point?
        let second ← right.point?
        return ⟨fun {context} => ch% (first.value, second.value), fun {context} => by
          have firstPure := first.pure (context := context)
          have secondPure := second.pure (context := context)
          simp only [Syntax.Core.Pure] at firstPure secondPure
          simp [Syntax.Core.Pure, Phrase.admitted, firstPure, secondPure]⟩
  | _, .sum left right =>
      match left.point?, right.point? with
      | some first, _ =>
          some ⟨fun {context} => ch% inl first.value, fun {context} => by
            have firstPure := first.pure (context := context)
            simp only [Syntax.Core.Pure] at firstPure
            simp [Syntax.Core.Pure, Phrase.admitted, left.ty_total, right.ty_total, firstPure]⟩
      | none, some second =>
          some ⟨fun {context} => ch% inr second.value, fun {context} => by
            have secondPure := second.pure (context := context)
            simp only [Syntax.Core.Pure] at secondPure
            simp [Syntax.Core.Pure, Phrase.admitted, left.ty_total, right.ty_total, secondPure]⟩
      | none, none => none

/-- Whether two values are equal. -/
def eqCode {context : Ctx} :
    {ty : Ty} → Discrete ty → Val context ty → Val context ty → Val context .bool
  | _, .unit, _, _ => ch% true
  | _, .bool, left, right =>
      ch% let current := right; if left then current else if current then false else true
  | _, .nat, left, right => ch% left == right
  | _, .atom, left, right => ch% left == right
  | _, .index _, left, right => ch% left == right
  | _, .product leftType rightType, left, right =>
      ch% let original := left
          let current := Phrase.weaken _ right
          if leftType.eqCode original.1 current.1 then
            rightType.eqCode original.2 current.2
          else false
  | _, .sum leftType rightType, left, right =>
      ch% let current := right
          match Phrase.weaken _ left with
          | inl originalLeft =>
              match current with
              | inl currentLeft => leftType.eqCode originalLeft currentLeft
              | inr currentRight => false
          | inr originalRight =>
              match current with
              | inl currentLeft => false
              | inr currentRight => rightType.eqCode originalRight currentRight

variable (base : Base)

/-- The values' injective code. -/
@[trust_claim] noncomputable def enumeration :
    {ty : Ty} → Discrete ty → Enumeration (ty.denote base)
  | _, .unit => Enumeration.unit
  | _, .bool => Enumeration.bool
  | _, .nat => Enumeration.nat
  | _, .atom => Enumeration.string
  | _, .index shape => Enumeration.shapeIndex shape
  | _, .product left right => (left.enumeration).product (right.enumeration)
  | _, .sum left right => (left.enumeration).sum (right.enumeration)

/-- Equality of two values, as `eqCode` decides it. -/
def equal : {ty : Ty} → Discrete ty → ty.denote base → ty.denote base → Bool
  | _, .unit, _, _ => true
  | _, .bool, left, right =>
      match left with
      | true => right
      | false => !right
  | _, .nat, left, right => Nat.beq left right
  | _, .atom, left, right => decide (left = right)
  | _, .index shape, left, right => Shape.indexEqual shape left right
  | _, .product leftType rightType, left, right =>
      leftType.equal left.1 right.1 && rightType.equal left.2 right.2
  | _, .sum leftType _, .inl left, .inl right => leftType.equal left right
  | _, .sum _ rightType, .inr left, .inr right => rightType.equal left right
  | _, .sum _ _, _, _ => false

theorem equal_iff :
    {ty : Ty} →
      (space : Discrete ty) →
      (left right : ty.denote base) →
      (space.equal base left right = true ↔ left = right)
  | _, .unit, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .bool, left, right => by cases left <;> cases right <;> simp [equal]
  | _, .nat, _, _ => ⟨Nat.eq_of_beq_eq_true, fun same => same ▸ Nat.beq_refl _⟩
  | _, .atom, _, _ => decide_eq_true_iff
  | _, .index _, _, _ => Shape.indexEqual_iff
  | _, .product leftType rightType, left, right => by
      simp only [equal, Bool.and_eq_true, leftType.equal_iff, rightType.equal_iff]
      exact ⟨fun ⟨first, second⟩ => Prod.ext first second, fun same => same ▸ ⟨rfl, rfl⟩⟩
  | _, .sum leftType _, .inl left, .inl right =>
      (leftType.equal_iff left right).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
  | _, .sum _ rightType, .inr left, .inr right =>
      (rightType.equal_iff left right).trans ⟨congrArg Sum.inr, Sum.inr.inj⟩
  | _, .sum _ _, .inl _, .inr _ | _, .sum _ _, .inr _, .inl _ => ⟨nofun, nofun⟩

theorem eqCode_pure {context : Ctx} :
    {ty : Ty} →
      (space : Discrete ty) →
      {left right : Val context ty} →
      Syntax.Core.Pure left →
      Syntax.Core.Pure right →
      Syntax.Core.Pure (space.eqCode left right)
  | _, .unit, _, _, _, _ => rfl
  | _, .nat, _, _, leftPure, rightPure | _, .atom, _, _, leftPure, rightPure
  | _, .index _, _, _, leftPure, rightPure => by
      simp [eqCode, Syntax.Core.Pure, Phrase.admitted, leftPure, rightPure]
  | _, .bool, left, _, leftPure, rightPure => by
      have weakened : Syntax.Core.Pure (Phrase.weaken Ty.bool left) :=
        (Phrase.admitted_rename _ _).trans leftPure
      refine letIn_pure rfl rfl rightPure ?_
      simp only [Syntax.Core.Pure] at weakened
      simp [Syntax.Core.Pure, Phrase.admitted, total_reads, weakened]
  | .product leftTy rightTy, .product leftType rightType, _, right, leftPure, rightPure => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.product leftTy rightTy) right) :=
        (Phrase.admitted_rename _ _).trans rightPure
      have onFirst :=
        leftType.eqCode_pure
          (left := Phrase.projectFirst (.var (.tail .head) : Val
            (.product leftTy rightTy :: .product leftTy rightTy :: context)
            (.product leftTy rightTy)))
          (right := Phrase.projectFirst (.var .head))
          (by
            simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total,
              rightType.ty_total])
          (by
            simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total,
              rightType.ty_total])
      have onSecond :=
        rightType.eqCode_pure
          (left := Phrase.projectSecond (.var (.tail .head) : Val
            (.product leftTy rightTy :: .product leftTy rightTy :: context)
            (.product leftTy rightTy)))
          (right := Phrase.projectSecond (.var .head))
          (by
            simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total,
              rightType.ty_total])
          (by
            simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total,
              rightType.ty_total])
      refine letIn_pure (Discrete.product leftType rightType).ty_total rfl leftPure
        (letIn_pure (Discrete.product leftType rightType).ty_total rfl weakened ?_)
      simp only [Syntax.Core.Pure] at onFirst onSecond
      simp [Syntax.Core.Pure, Phrase.admitted, onFirst, onSecond]
  | .sum leftTy rightTy, .sum leftType rightType, left, _, leftPure, rightPure => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.sum leftTy rightTy) left) :=
        (Phrase.admitted_rename _ _).trans leftPure
      have onLeft := leftType.eqCode_pure
        (left := (.var (.tail .head) : Val (leftTy :: leftTy :: .sum leftTy rightTy :: context)
          leftTy))
        (right := .var .head) leftType.ty_total leftType.ty_total
      have onRight := rightType.eqCode_pure
        (left := (.var (.tail .head) : Val (rightTy :: rightTy :: .sum leftTy rightTy :: context)
          rightTy))
        (right := .var .head) rightType.ty_total rightType.ty_total
      refine letIn_pure (Discrete.sum leftType rightType).ty_total rfl rightPure ?_
      simp only [Syntax.Core.Pure] at weakened onLeft onRight
      simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total,
        weakened, onLeft, onRight]

/-- `eqCode` computes `equal`. -/
theorem eval_eqCode {context : Ctx} :
    {ty : Ty} →
      (space : Discrete ty) →
      {left right : Val context ty} →
      (leftPure : Syntax.Core.Pure left) →
      (rightPure : Syntax.Core.Pure right) →
      (input : Env base context) →
      (space.eqCode left right).eval base (space.eqCode_pure leftPure rightPure) input =
        space.equal base (left.eval base leftPure input) (right.eval base rightPure input)
  | _, .unit, _, _, _, _, _ => by simp only [eqCode, phrase_eval, equal, LiteralForm.denote]
  | _, .bool, left, right, leftPure, rightPure, input => by
      have weakened : Syntax.Core.Pure (Phrase.weaken Ty.bool left) :=
        (Phrase.admitted_rename _ _).trans leftPure
      have body : Syntax.Core.Pure (Phrase.ite (Phrase.weaken Ty.bool left) (.var .head)
        (.ite (.var .head) (.bool false) (.bool true)) : Val (.bool :: context) .bool) := by
        have reads := weakened
        simp only [Syntax.Core.Pure] at reads
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, reads]
      refine (eval_letIn base _ rightPure body input).trans ?_
      simp only [phrase_eval, Var.get, eval_weaken, equal]
      cases left.eval base leftPure input <;> cases right.eval base rightPure input <;> rfl
  | _, .nat, _, _, _, _, _ | _, .atom, _, _, _, _, _ => by
      simp only [eqCode, phrase_eval, BinaryOp.eval, equal]
  | _, .index _, _, _, _, _, _ => by simp only [eqCode, phrase_eval, equal]
  | .product leftTy rightTy, .product leftType rightType, left, right, leftPure, rightPure,
      input => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.product leftTy rightTy) right) :=
        (Phrase.admitted_rename _ _).trans rightPure
      have firstLeft : Syntax.Core.Pure (Phrase.projectFirst (.var (.tail .head) : Val
        (.product leftTy rightTy :: .product leftTy rightTy :: context)
        (.product leftTy rightTy))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total]
      have firstRight : Syntax.Core.Pure (Phrase.projectFirst (.var .head : Val
        (.product leftTy rightTy :: .product leftTy rightTy :: context)
        (.product leftTy rightTy))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total]
      have secondLeft : Syntax.Core.Pure (Phrase.projectSecond (.var (.tail .head) : Val
        (.product leftTy rightTy :: .product leftTy rightTy :: context)
        (.product leftTy rightTy))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total]
      have secondRight : Syntax.Core.Pure (Phrase.projectSecond (.var .head : Val
        (.product leftTy rightTy :: .product leftTy rightTy :: context)
        (.product leftTy rightTy))) := by
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total]
      have onFirst := leftType.eqCode_pure firstLeft firstRight
      have onSecond := rightType.eqCode_pure secondLeft secondRight
      have inner : Syntax.Core.Pure (Phrase.ite
        (leftType.eqCode (.projectFirst (.var (.tail .head))) (.projectFirst (.var .head)))
        (rightType.eqCode (.projectSecond (.var (.tail .head))) (.projectSecond (.var .head)))
        (.bool false) :
        Val (.product leftTy rightTy :: .product leftTy rightTy :: context) .bool) := by
        have both := And.intro onFirst onSecond
        simp only [Syntax.Core.Pure] at both
        simp [Syntax.Core.Pure, Phrase.admitted, both]
      have body := letIn_pure (Discrete.product leftType rightType).ty_total rfl weakened inner
      refine (eval_letIn base _ leftPure body input).trans ?_
      refine (eval_letIn base _ weakened inner _).trans ?_
      simp only [phrase_eval]
      rw [leftType.eval_eqCode firstLeft firstRight, rightType.eval_eqCode secondLeft secondRight]
      simp only [phrase_eval, Var.get, eval_weaken, equal]
      cases leftType.equal base _ _ <;> rfl
  | .sum leftTy rightTy, .sum leftType rightType, left, right, leftPure, rightPure, input => by
      have weakened : Syntax.Core.Pure (Phrase.weaken (.sum leftTy rightTy) left) :=
        (Phrase.admitted_rename _ _).trans leftPure
      have onLeft := leftType.eqCode_pure
        (left := (.var (.tail .head) : Val (leftTy :: leftTy :: .sum leftTy rightTy :: context)
          leftTy))
        (right := .var .head) leftType.ty_total leftType.ty_total
      have onRight := rightType.eqCode_pure
        (left := (.var (.tail .head) : Val (rightTy :: rightTy :: .sum leftTy rightTy :: context)
          rightTy))
        (right := .var .head) rightType.ty_total rightType.ty_total
      have body : Syntax.Core.Pure (Phrase.valueSumCases (Phrase.weaken (.sum leftTy rightTy) left)
        (.valueSumCases (.var (.tail .head)) (leftType.eqCode (.var (.tail .head)) (.var .head))
          (.bool false))
        (.valueSumCases (.var (.tail .head)) (.bool false)
          (rightType.eqCode (.var (.tail .head)) (.var .head)))) := by
        have all := And.intro weakened (And.intro onLeft onRight)
        simp only [Syntax.Core.Pure] at all
        simp [Syntax.Core.Pure, Phrase.admitted, total_reads, leftType.ty_total, rightType.ty_total,
          all]
      refine (eval_letIn base _ rightPure body input).trans ?_
      simp only [phrase_eval, eval_weaken, Var.get]
      cases left.eval base leftPure input with
      | inl first =>
          cases right.eval base rightPure input with
          | inl second =>
              simp only
              rw [leftType.eval_eqCode
                  (left := (.var (.tail .head) : Val
                    (leftTy :: leftTy :: .sum leftTy rightTy :: context) leftTy))
                  (right := .var .head) leftType.ty_total leftType.ty_total]
              simp only [phrase_eval, Var.get, equal]
          | inr second => simp only [phrase_eval, equal, LiteralForm.denote]
      | inr first =>
          cases right.eval base rightPure input with
          | inl second => simp only [phrase_eval, equal, LiteralForm.denote]
          | inr second =>
              simp only
              rw [rightType.eval_eqCode
                  (left := (.var (.tail .head) : Val
                    (rightTy :: rightTy :: .sum leftTy rightTy :: context) rightTy))
                  (right := .var .head) rightType.ty_total rightType.ty_total]
              simp only [phrase_eval, Var.get, equal]

end Discrete

namespace Universe

/-- Every finite universe is discrete. -/
def discrete : {ty : Ty} → Universe ty → Discrete ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, @Universe.index extent _ => .index [extent]
  | _, .product left right => .product left.discrete right.discrete
  | _, .sum left right => .sum left.discrete right.discrete

end Universe

end RePPL.Inference.Exact.Enumerate
