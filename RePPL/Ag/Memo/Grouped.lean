import RePPL.Ag.Memo.Keys
import RePPL.Ag.Memo.ReadView
import RePPL.Ch.HigherOrder.MemoCollapse.GroupedFold
import Trust.Claim

/-! # Key equality for a grouped read view

A grouped fold sends each atom to the statistic of its key by comparing keys at
run time. `keyEquality` is that comparison for a comparable key: `keyEq` has a
meaning when its keys do, and it reads true exactly when they are equal. Sum
and tensor keys have no comparison, so a grouped view keyed by them refuses.
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open Ch Ch.HigherOrder

theorem bool_same (left right : Bool) :
    (bif left then right else bif right then false else true) = true ↔ left = right := by
  cases left <;> cases right <;> decide

/-- A key comparison has a meaning when its keys do. -/
theorem keyEq_interpretable : {key : Ty} → (keyType : Key key) →
    (comparable : Comparable keyType = true) → {current : Ctx} →
    {left right : Val current key} → Interpretable left → Interpretable right →
    Interpretable (keyEq keyType comparable left right)
  | _, .unit, _, _, _, _, _, _ => trivial
  | _, .bool, _, _, _, _, leftI, rightI => And.intro leftI (And.intro rightI
      (And.intro rightI (And.intro trivial trivial)))
  | _, .nat, _, _, _, _, leftI, rightI => And.intro leftI rightI
  | _, .index _, _, _, _, _, leftI, rightI => And.intro leftI rightI
  | _, .product leftKey rightKey, comparable, _, _, _, leftI, rightI =>
      And.intro (keyEq_interpretable leftKey (Bool.and_eq_true_iff.mp comparable).1
          (left := .projectFirst _) (right := .projectFirst _) leftI rightI)
        (And.intro (keyEq_interpretable rightKey (Bool.and_eq_true_iff.mp comparable).2
          (left := .projectSecond _) (right := .projectSecond _) leftI rightI) trivial)
  | _, .sum _ _, comparable, _, _, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _, _, _ => absurd comparable Bool.false_ne_true

/-- A key comparison reads true exactly when its keys are equal. -/
@[trust_claim] theorem interpret_keyEq : {key : Ty} → (keyType : Key key) →
    (comparable : Comparable keyType = true) → {current : Ctx} →
    {left right : Val current key} → (leftI : Interpretable left) →
    (rightI : Interpretable right) → (input : (environment current).Carrier) →
    (interpret (keyEq keyType comparable left right)
        (keyEq_interpretable keyType comparable leftI rightI) input = true ↔
      interpret left leftI input = interpret right rightI input)
  | _, .unit, _, _, _, _, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .bool, comparable, current, left, right, leftI, rightI, input => by
      have inner := MemoBlock.interpret_ite_apply (condition := right) (left := (.bool false : Val current .bool))
        (right := .bool true) (And.intro rightI (And.intro trivial trivial)) rightI trivial trivial input
      have outer := MemoBlock.interpret_ite_apply (condition := left) (left := right)
        (right := .ite right (.bool false) (.bool true)) (keyEq_interpretable .bool comparable leftI rightI)
        leftI rightI (And.intro rightI (And.intro trivial trivial)) input
      change interpret (Phrase.ite left right (.ite right (.bool false) (.bool true)))
        (keyEq_interpretable .bool comparable leftI rightI) input = true ↔ _
      rw [outer, inner]
      change (bif interpret left leftI input then interpret right rightI input
        else bif interpret right rightI input then false else true) = true ↔ _
      exact bool_same _ _
  | _, .nat, _, _, _, _, _, _, _ => Iff.of_eq Nat.beq_eq
  | _, .index _, _, _, _, _, _, _, _ => Shape.indexEqual_iff
  | _, .product leftKey rightKey, comparable, current, left, right, leftI, rightI, input => by
      have leftComparable := (Bool.and_eq_true_iff.mp comparable).1
      have rightComparable := (Bool.and_eq_true_iff.mp comparable).2
      have firstI := keyEq_interpretable leftKey leftComparable (left := .projectFirst left)
        (right := .projectFirst right) leftI rightI
      have secondI := keyEq_interpretable rightKey rightComparable (left := .projectSecond left)
        (right := .projectSecond right) leftI rightI
      have firstSame := interpret_keyEq leftKey leftComparable
        (left := .projectFirst left) (right := .projectFirst right) leftI rightI input
      have secondSame := interpret_keyEq rightKey rightComparable
        (left := .projectSecond left) (right := .projectSecond right) leftI rightI input
      have outer := MemoBlock.interpret_ite_apply
        (keyEq_interpretable (.product leftKey rightKey) comparable leftI rightI) firstI secondI
        (trivial : Interpretable (Phrase.bool false : Val current .bool)) input
      change interpret (Phrase.ite (keyEq leftKey leftComparable (.projectFirst left) (.projectFirst right))
          (keyEq rightKey rightComparable (.projectSecond left) (.projectSecond right)) (.bool false))
        (keyEq_interpretable (.product leftKey rightKey) comparable leftI rightI) input = true ↔ _
      rw [outer]
      change (bif interpret (keyEq leftKey leftComparable (.projectFirst left) (.projectFirst right)) firstI input
        then interpret (keyEq rightKey rightComparable (.projectSecond left) (.projectSecond right)) secondI input
        else false) = true ↔ _
      have pairSame : interpret left leftI input = interpret right rightI input ↔
          (interpret (.projectFirst left) leftI input = interpret (.projectFirst right) rightI input ∧
            interpret (.projectSecond left) leftI input =
              interpret (.projectSecond right) rightI input) := Prod.ext_iff
      rw [pairSame, ← firstSame, ← secondSame]
      cases interpret (keyEq leftKey leftComparable (.projectFirst left) (.projectFirst right)) firstI input <;>
        simp
  | _, .sum _ _, comparable, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true
  | _, .tensor _ _, comparable, _, _, _, _, _, _ => absurd comparable Bool.false_ne_true

/-- The run-time comparison of a comparable key. -/
def keyEquality {key : Ty} (keyType : Key key) (comparable : Comparable keyType = true) :
    KeyEquality key where
  same := keyEq keyType comparable
  interpretable := keyEq_interpretable keyType comparable
  sound := interpret_keyEq keyType comparable

end RePPL.Ag.Memo
