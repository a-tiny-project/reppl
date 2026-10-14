import RePPL.Ag.Memo.Sites
import RePPL.Ch.Semantics.Keys
import Trust.Claim

/-! # Comparing keys, and the first site of each key

A read rewrite compares keys at run time. `keyEq?` builds the comparison from
the equalities Church has: `natEq` at naturals, `indexEq` at indices, a
Boolean case at Booleans, and componentwise at pairs. Sum and tensor keys have
no comparison here, so a table keyed by them refuses.

`firstMatch` selects the value of the first arm whose condition holds. The
rewrite uses it twice: to lay the keys of the read sites into a tensor, and to
send each site to the lane of the first site with an equal key.
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open RePPL.Ch RePPL.Ch.Semantics

/-! ### Key equality -/

/-- Whether Church can compare two keys of a type: naturals, indices,
Booleans, the unit, and pairs of comparable keys. -/
def Comparable : {key : Ty} → Key key → Bool
  | _, .unit | _, .bool | _, .nat | _, .index _ => true
  | _, .product left right => Comparable left && Comparable right
  | _, .sum _ _ | _, .tensor _ _ => false

/-- Equality of two comparable keys, from the equalities Church has. -/
def keyEq : {key : Ty} → (keyType : Key key) → Comparable keyType = true → {context : Ctx} →
    Val context key → Val context key → Val context .bool
  | _, .unit, _, _, _, _ => .bool true
  | _, .bool, _, _, left, right => .ite left right (.ite right (.bool false) (.bool true))
  | _, .nat, _, _, left, right => .natEq left right
  | _, .index _, _, _, left, right => .indexEq left right
  | _, .product leftKey rightKey, comparable, _, left, right =>
      .ite (keyEq leftKey (Bool.and_eq_true_iff.mp comparable).1 (.projectFirst left)
          (.projectFirst right))
        (keyEq rightKey (Bool.and_eq_true_iff.mp comparable).2 (.projectSecond left)
          (.projectSecond right))
        (.bool false)
  | _, .sum _ _, comparable, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _ => absurd comparable Bool.false_ne_true

theorem first_pure {context : Ctx} {left right : Ty}
    {value : Val context (.product left right)}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure value) :
    Pure (Phrase.projectFirst value) := by
  simp only [Ch.Pure, Phrase.admitted, leftTotal, rightTotal, pure, Bool.and_self]

theorem second_pure {context : Ctx} {left right : Ty}
    {value : Val context (.product left right)}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure value) :
    Pure (Phrase.projectSecond value) := by
  simp only [Ch.Pure, Phrase.admitted, leftTotal, rightTotal, pure, Bool.and_self]

theorem keyEq_pure : {key : Ty} → (keyType : Key key) → (comparable : Comparable keyType = true) →
    {context : Ctx} → {left right : Val context key} → Pure left → Pure right →
    Pure (keyEq keyType comparable left right)
  | _, .unit, _, _, _, _, _, _ => rfl
  | _, .bool, _, _, _, _, leftPure, rightPure => by
      simp only [Ch.Pure, keyEq, Phrase.admitted, leftPure, rightPure, Bool.and_self]
  | _, .nat, _, _, _, _, leftPure, rightPure => by
      simp only [Ch.Pure, keyEq, Phrase.admitted, leftPure, rightPure, Bool.and_self]
  | _, .index _, _, _, _, _, leftPure, rightPure => by
      simp only [Ch.Pure, keyEq, Phrase.admitted, leftPure, rightPure, Bool.and_self]
  | _, .product leftKey rightKey, comparable, _, _, _, leftPure, rightPure => by
      have leftTotal := leftKey.countable.total
      have rightTotal := rightKey.countable.total
      simp only [Ch.Pure, keyEq, Phrase.admitted,
        keyEq_pure leftKey _ (first_pure leftTotal rightTotal leftPure)
          (first_pure leftTotal rightTotal rightPure),
        keyEq_pure rightKey _ (second_pure leftTotal rightTotal leftPure)
          (second_pure leftTotal rightTotal rightPure), Bool.and_self]
  | _, .sum _ _, comparable, _, _, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _, _, _ => absurd comparable Bool.false_ne_true

/-- A key comparison holds exactly when its keys are equal. -/
@[trust_claim] theorem keyEq_eval : {key : Ty} → (keyType : Key key) → (comparable : Comparable keyType = true) →
    {context : Ctx} → (left right : Val context key) → (leftPure : Pure left) →
    (rightPure : Pure right) → (samePure : Pure (keyEq keyType comparable left right)) →
    (environment : Env base context) →
    ((keyEq keyType comparable left right).eval base samePure environment = true ↔
      left.eval base leftPure environment = right.eval base rightPure environment)
  | _, .unit, _, _, _, _, _, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .bool, _, _, left, right, leftPure, rightPure, _, environment => by
      simp only [keyEq, Phrase.eval]
      cases leftValue : left.eval base leftPure environment <;>
        cases rightValue : right.eval base rightPure environment <;> simp
  | _, .nat, _, _, _, _, _, _, _, _ => Iff.of_eq Nat.beq_eq
  | _, .index _, _, _, _, _, _, _, _, _ => Shape.indexEqual_iff
  | _, .product leftKey rightKey, comparable, _, left, right, leftPure, rightPure, samePure,
      environment => by
      have leftTotal := leftKey.countable.total
      have rightTotal := rightKey.countable.total
      have firstSame := keyEq_eval leftKey (Bool.and_eq_true_iff.mp comparable).1 _ _
        (first_pure leftTotal rightTotal leftPure) (first_pure leftTotal rightTotal rightPure)
        (Pure.left samePure) environment
      have secondSame := keyEq_eval rightKey (Bool.and_eq_true_iff.mp comparable).2 _ _
        (second_pure leftTotal rightTotal leftPure) (second_pure leftTotal rightTotal rightPure)
        (Pure.left (Pure.right samePure)) environment
      simp only [keyEq, Phrase.eval] at firstSame secondSame ⊢
      rw [Prod.ext_iff, ← firstSame, ← secondSame]
      cases (keyEq leftKey _ (Phrase.projectFirst left) (Phrase.projectFirst right)).eval base
        (Pure.left samePure) environment <;> simp
  | _, .sum _ _, comparable, _, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true

/-- A key comparison is a measurable Boolean of measurable keys. -/
@[trust_claim] theorem keyEq_measurable : {key : Ty} → (keyType : Key key) →
    (comparable : Comparable keyType = true) → {context : Ctx} →
    {environment : FirstOrderContext context} → {left right : Val context key} →
    {leftPure : Pure left} → {rightPure : Pure right} →
    ValueMeasurable environment keyType.countable.firstOrder left leftPure →
    ValueMeasurable environment keyType.countable.firstOrder right rightPure →
    ValueMeasurable environment .bool (keyEq keyType comparable left right)
      (keyEq_pure keyType comparable leftPure rightPure)
  | _, .unit, _, _, environment, _, _, _, _, _, _ => ValueMeasurable.bool environment true
  | _, .bool, _, _, environment, _, _, _, _, leftMeasurable, rightMeasurable =>
      ValueMeasurable.ite leftMeasurable rightMeasurable
        (ValueMeasurable.ite rightMeasurable (ValueMeasurable.bool environment false)
          (ValueMeasurable.bool environment true))
  | _, .nat, _, _, _, _, _, _, _, leftMeasurable, rightMeasurable =>
      ValueMeasurable.natEq leftMeasurable rightMeasurable
  | _, .index _, _, _, _, _, _, _, _, leftMeasurable, rightMeasurable =>
      ValueMeasurable.indexEq leftMeasurable rightMeasurable
  | _, .product leftKey rightKey, comparable, _, environment, _, _, _, _, leftMeasurable,
      rightMeasurable =>
      ValueMeasurable.ite
        (keyEq_measurable leftKey (Bool.and_eq_true_iff.mp comparable).1
          (ValueMeasurable.fst (leftType := leftKey.countable.firstOrder) (rightType := rightKey.countable.firstOrder)
            leftMeasurable) (ValueMeasurable.fst (leftType := leftKey.countable.firstOrder) (rightType := rightKey.countable.firstOrder)
            rightMeasurable))
        (keyEq_measurable rightKey (Bool.and_eq_true_iff.mp comparable).2
          (ValueMeasurable.snd (leftType := leftKey.countable.firstOrder) (rightType := rightKey.countable.firstOrder)
            leftMeasurable) (ValueMeasurable.snd (leftType := leftKey.countable.firstOrder) (rightType := rightKey.countable.firstOrder)
            rightMeasurable))
        (ValueMeasurable.bool environment false)
  | _, .sum _ _, comparable, _, _, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true

/-! ### The first arm that holds -/

/-- A condition with the value it selects, both pure. -/
structure Arm (context : Ctx) (ty : Ty) where
  condition : Val context .bool
  value : Val context ty
  conditionPure : Pure condition
  valuePure : Pure value

/-- The value of the first arm whose condition holds, and `default` when none
does. -/
def firstMatch {context : Ctx} {ty : Ty} : List (Arm context ty) → Val context ty → Val context ty
  | [], default => default
  | arm :: rest, default => .ite arm.condition arm.value (firstMatch rest default)

theorem firstMatch_pure {context : Ctx} {ty : Ty} {default : Val context ty}
    (defaultPure : Pure default) : (arms : List (Arm context ty)) → Pure (firstMatch arms default)
  | [] => defaultPure
  | arm :: rest => by
      simp only [Ch.Pure, firstMatch, Phrase.admitted, arm.conditionPure, arm.valuePure,
        firstMatch_pure defaultPure rest, Bool.and_self]

/-- The selected value is the value of the first arm that holds. -/
@[trust_claim] theorem firstMatch_eval {context : Ctx} {ty : Ty} {default : Val context ty}
    (defaultPure : Pure default) (environment : Env base context) :
    (arms : List (Arm context ty)) → (pure : Pure (firstMatch arms default)) →
    (firstMatch arms default).eval base pure environment =
      ((arms.find? fun arm => arm.condition.eval base arm.conditionPure environment).map
        fun arm => arm.value.eval base arm.valuePure environment).getD
        (default.eval base defaultPure environment)
  | [], _ => rfl
  | arm :: rest, pure => by
      simp only [firstMatch, Phrase.eval, List.find?_cons]
      cases arm.condition.eval base arm.conditionPure environment with
      | true => rfl
      | false => exact firstMatch_eval defaultPure environment rest _

/-- The first arm that holds is measurable when every arm and the default are. -/
theorem firstMatch_measurable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {resultType : FirstOrder ty} {default : Val context ty} {defaultPure : Pure default}
    (defaultMeasurable : ValueMeasurable environment resultType default defaultPure) :
    (arms : List (Arm context ty)) →
    (∀ arm ∈ arms, ValueMeasurable environment .bool arm.condition arm.conditionPure ∧
      ValueMeasurable environment resultType arm.value arm.valuePure) →
    ValueMeasurable environment resultType (firstMatch arms default)
      (firstMatch_pure defaultPure arms)
  | [], _ => defaultMeasurable
  | arm :: rest, measurable =>
      ValueMeasurable.ite (measurable arm (List.Mem.head _)).1 (measurable arm (List.Mem.head _)).2
        (firstMatch_measurable defaultMeasurable rest fun other member =>
          measurable other (List.Mem.tail _ member))

end RePPL.Ag.Memo
