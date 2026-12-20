module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Ch.Syntax.KeyCompare.Decide
public import RePPL.Ch.Meaning.Space.Keys
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.Pure
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Keys

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open Probability Probability.QuasiBorel Safe.Rules Safe.Meaning Space.Types Safe.Values
open Syntax.KeyCompare

theorem first_pure {context : Ctx} {left right : Ty} {value : Val context (.product left right)}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure value) :
    Pure (Phrase.projectFirst value) := by
  simp only [Core.Pure, Phrase.admitted, leftTotal, rightTotal, pure, Bool.and_self]

theorem second_pure {context : Ctx} {left right : Ty} {value : Val context (.product left right)}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure value) :
    Pure (Phrase.projectSecond value) := by
  simp only [Core.Pure, Phrase.admitted, leftTotal, rightTotal, pure, Bool.and_self]

theorem keyBound_pure {key : Ty} (keyType : Key key) {context : Ctx} {left right : Val context key}
    (leftPure : Pure left) (rightPure : Pure right) : Pure (keyBound keyType left right) :=
  bind2_pure left right _ keyType.total keyType.total leftPure rightPure (body_pure keyType)

@[trust_claim] theorem keyBound_eval {key : Ty} (keyType : Key key) {context : Ctx}
    (left right : Val context key) (leftPure : Pure left) (rightPure : Pure right)
    (samePure : Pure (keyBound keyType left right)) (environment : Env base context) :
    (keyBound keyType left right).eval base samePure environment = true ↔
      left.eval base leftPure environment = right.eval base rightPure environment := by
  refine (iff_of_eq (congrArg (· = true)
    (bind2_eval base left right _ samePure leftPure rightPure (body_pure keyType) environment))).trans ?_
  rw [Phrase.eval_rename]
  simp only [Core.JDen.comap]
  refine (same_decides base keyType bound1 bound0 (by exact keyType.total) (by exact keyType.total)
    _ _).trans ?_
  simp only [phrase_eval, Var.get]
  unfold operands
  rw [Binding.Renaming.eval_lift, Binding.Renaming.eval_lift]

theorem bool_same (left right : Bool) :
    (bif left then right else bif right then false else true) = true ↔ left = right := by
  cases left <;> cases right <;> decide


theorem keyBound_safe {key : Ty} (keyType : Key key) {current : Ctx} {left right : Val current key}
    (leftSafe : Safe left Probability.Measure.Set.univ)
    (rightSafe : Safe right Probability.Measure.Set.univ) :
    Safe (keyBound keyType left right) Probability.Measure.Set.univ :=
  Safe.app (Safe.app (Safe.of_pure (by
      simp only [Core.Pure, Phrase.admitted, keyType.total, tot.2.2.1, tot.2.2.2.2.2.2.2.2.2.1,
        Bool.and_self, Bool.true_and]
      exact body_pure keyType) _) leftSafe) rightSafe

@[trust_claim] theorem meaning_keyBound {key : Ty} (keyType : Key key) {current : Ctx}
    {left right : Val current key} (leftSafe : Safe left Probability.Measure.Set.univ)
    (rightSafe : Safe right Probability.Measure.Set.univ) (input : (environment current).Carrier) :
    meaning (keyBound keyType left right) (keyBound_safe keyType leftSafe rightSafe) input = true ↔
      meaning left leftSafe input = meaning right rightSafe input := by
  have innerPure : Core.Pure (same keyType (Δ := [key, key]) bound1 bound0) :=
    same_admits keyType bound1 bound0 keyType.total keyType.total
  have innerSafe : Safe (same keyType (Δ := [key, key]) bound1 bound0) Probability.Measure.Set.univ :=
    Safe.of_pure innerPure _
  have bodySafe : Safe ((same keyType (Δ := [key, key]) bound1 bound0).rename (operands (context := current)))
      Probability.Measure.Set.univ := Safe.of_pure (body_pure keyType) _
  have innerLam : Safe (Phrase.lam ((same keyType (Δ := [key, key]) bound1 bound0).rename
      (operands (context := current)))) Probability.Measure.Set.univ := Safe.of_pure (by
        simp only [Core.Pure, Phrase.admitted, keyType.total, tot.2.2.2.2.2.2.2.2.2.1,
          Bool.true_and]
        exact body_pure keyType) _
  have outerLam : Safe (Phrase.lam (Phrase.lam ((same keyType (Δ := [key, key]) bound1 bound0).rename
      (operands (context := current))))) Probability.Measure.Set.univ := Safe.of_pure (by
        simp only [Core.Pure, Phrase.admitted, keyType.total, tot.2.2.1, tot.2.2.2.2.2.2.2.2.2.1,
          Bool.and_self, Bool.true_and]
        exact body_pure keyType) _
  have step : meaning (keyBound keyType left right) (keyBound_safe keyType leftSafe rightSafe) input =
      meaning (same keyType (Δ := [key, key]) bound1 bound0) innerSafe
        (meaning right rightSafe input, (meaning left leftSafe input, ())) := by
    refine (app_apply (Phrase.app (Phrase.lam (Phrase.lam ((same keyType (Δ := [key, key]) bound1 bound0).rename
      (operands (context := current))))) left) right (keyBound_safe keyType leftSafe rightSafe)
      (Safe.app outerLam leftSafe) rightSafe input).trans ?_
    rw [app_apply _ _ _ outerLam leftSafe, lam_apply _ outerLam innerLam, lam_apply _ innerLam bodySafe]
    exact Safe.Meaning.rename_at _ innerSafe operands bodySafe _ _ (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar with
        | head => rfl
        | tail boundVar => nomatch boundVar)
  rw [step]
  have reading := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons keyType.firstOrder
      (Carrier.Space.FirstOrderContext.cons keyType.firstOrder Carrier.Space.FirstOrderContext.nil))
    .bool _ innerPure innerSafe (meaning right rightSafe input, (meaning left leftSafe input, ()))
  have reading' : meaning (same keyType (Δ := [key, key]) bound1 bound0) innerSafe
      (meaning right rightSafe input, (meaning left leftSafe input, ())) = _ := reading
  rw [reading']
  refine (same_decides Carrier.Base.base keyType bound1 bound0 (by exact keyType.total)
    (by exact keyType.total) innerPure _).trans ?_
  simp only [phrase_eval, Var.get]
  show Space.Comparison.toAtomic keyType.firstOrder (meaning left leftSafe input) =
      Space.Comparison.toAtomic keyType.firstOrder (meaning right rightSafe input) ↔ _
  refine ⟨fun equal => ?_, fun equal => equal ▸ rfl⟩
  rw [← Space.Comparison.ofAtomic_toAtomic keyType.firstOrder (meaning left leftSafe input), equal,
    Space.Comparison.ofAtomic_toAtomic]

theorem keyEq_pure : {key : Ty} → (keyType : Key key) → {context : Ctx} →
    {left right : Val context key} → Pure left → Pure right → Pure (keyEq keyType left right)
  | _, .unit, _, left, right, leftPure, rightPure => same_admits .unit left right leftPure rightPure
  | _, .bool, _, left, right, leftPure, rightPure => same_admits .bool left right leftPure rightPure
  | _, .nat, _, left, right, leftPure, rightPure => same_admits .nat left right leftPure rightPure
  | _, .index shape, _, left, right, leftPure, rightPure =>
      same_admits (.index shape) left right leftPure rightPure
  | _, .product leftKey rightKey, _, _, _, leftPure, rightPure =>
      keyBound_pure (.product leftKey rightKey) leftPure rightPure
  | _, .sum leftKey rightKey, _, _, _, leftPure, rightPure =>
      keyBound_pure (.sum leftKey rightKey) leftPure rightPure
  | _, .tensor shape element, _, _, _, leftPure, rightPure =>
      keyBound_pure (.tensor shape element) leftPure rightPure
  | _, .data sort keys, _, _, _, leftPure, rightPure => keyBound_pure (.data sort keys) leftPure rightPure

@[trust_claim] theorem keyEq_eval : {key : Ty} → (keyType : Key key) → {context : Ctx} →
    (left right : Val context key) → (leftPure : Pure left) → (rightPure : Pure right) →
    (samePure : Pure (keyEq keyType left right)) → (environment : Env base context) →
    ((keyEq keyType left right).eval base samePure environment = true ↔
      left.eval base leftPure environment = right.eval base rightPure environment)
  | _, .unit, _, left, right, leftPure, rightPure, samePure, environment =>
      same_decides base .unit left right leftPure rightPure samePure environment
  | _, .bool, _, left, right, leftPure, rightPure, samePure, environment =>
      same_decides base .bool left right leftPure rightPure samePure environment
  | _, .nat, _, left, right, leftPure, rightPure, samePure, environment =>
      same_decides base .nat left right leftPure rightPure samePure environment
  | _, .index shape, _, left, right, leftPure, rightPure, samePure, environment =>
      same_decides base (.index shape) left right leftPure rightPure samePure environment
  | _, .product leftKey rightKey, _, left, right, leftPure, rightPure, samePure, environment =>
      keyBound_eval (.product leftKey rightKey) left right leftPure rightPure samePure environment
  | _, .sum leftKey rightKey, _, left, right, leftPure, rightPure, samePure, environment =>
      keyBound_eval (.sum leftKey rightKey) left right leftPure rightPure samePure environment
  | _, .tensor shape element, _, left, right, leftPure, rightPure, samePure, environment =>
      keyBound_eval (.tensor shape element) left right leftPure rightPure samePure environment
  | _, .data sort keys, _, left, right, leftPure, rightPure, samePure, environment =>
      keyBound_eval (.data sort keys) left right leftPure rightPure samePure environment

@[trust_claim] theorem keyEq_measurable {key : Ty} (keyType : Key key) {context : Ctx}
    {environment : FirstOrderContext context} {left right : Val context key}
    {pure : Pure (keyEq keyType left right)} :
    ValueMeasurable environment .bool (keyEq keyType left right) pure :=
  ValueMeasurable.of_pure environment .bool _ _

@[safe_rule] theorem keyEq_safe : {key : Ty} → (keyType : Key key) → {current : Ctx} →
    {left right : Val current key} → Safe left Probability.Measure.Set.univ →
    Safe right Probability.Measure.Set.univ →
    Safe (keyEq keyType left right) Probability.Measure.Set.univ
  | _, .unit, _, _, _, _, _ => Safe.bool true
  | _, .bool, _, _, _, leftSafe, rightSafe =>
      Safe.ite leftSafe rightSafe (Safe.ite rightSafe (Safe.bool false) (Safe.bool true))
  | _, .nat, _, _, _, leftSafe, rightSafe => Safe.binary _ leftSafe rightSafe
  | _, .index _, _, _, _, leftSafe, rightSafe => Safe.indexEq leftSafe rightSafe
  | _, .product leftKey rightKey, _, _, _, leftSafe, rightSafe =>
      keyBound_safe (.product leftKey rightKey) leftSafe rightSafe
  | _, .sum leftKey rightKey, _, _, _, leftSafe, rightSafe =>
      keyBound_safe (.sum leftKey rightKey) leftSafe rightSafe
  | _, .tensor shape element, _, _, _, leftSafe, rightSafe =>
      keyBound_safe (.tensor shape element) leftSafe rightSafe
  | _, .data sort keys, _, _, _, leftSafe, rightSafe => keyBound_safe (.data sort keys) leftSafe rightSafe

@[trust_claim] theorem meaning_keyEq : {key : Ty} → (keyType : Key key) → {current : Ctx} →
    {left right : Val current key} → (leftSafe : Safe left Probability.Measure.Set.univ) →
    (rightSafe : Safe right Probability.Measure.Set.univ) →
    (input : (environment current).Carrier) →
    (meaning (keyEq keyType left right) (keyEq_safe keyType leftSafe rightSafe) input = true ↔
      meaning left leftSafe input = meaning right rightSafe input)
  | _, .unit, _, _, _, _, _, _ => ⟨fun _ => rfl, fun _ => bool_apply _ _ _⟩
  | _, .bool, _, left, right, leftSafe, rightSafe, input => by
      change meaning (Phrase.ite left right (.ite right (.bool false) (.bool true)))
        (Safe.ite leftSafe rightSafe (Safe.ite rightSafe (Safe.bool false) (Safe.bool true)))
        input = true ↔ _
      rw [ite_apply _ _ _ _ leftSafe rightSafe
          (Safe.ite rightSafe (Safe.bool false) (Safe.bool true)),
        ite_apply _ (Phrase.bool false) (Phrase.bool true) _ rightSafe (Safe.bool false)
          (Safe.bool true),
        bool_apply, bool_apply]
      exact bool_same _ _
  | _, .nat, _, left, right, leftSafe, rightSafe, input => by
      change meaning (Phrase.natEq left right) (Safe.binary _ leftSafe rightSafe) input = true ↔ _
      rw [binary_apply _ _ _ _ leftSafe rightSafe]
      exact Iff.of_eq Nat.beq_eq
  | _, .index _, _, left, right, leftSafe, rightSafe, input => by
      change meaning (Phrase.indexEq left right) (Safe.indexEq leftSafe rightSafe) input = true ↔ _
      rw [indexEq_apply _ _ _ leftSafe rightSafe]
      exact Shape.indexEqual_iff
  | _, .product leftKey rightKey, _, _, _, leftSafe, rightSafe, input =>
      meaning_keyBound (.product leftKey rightKey) leftSafe rightSafe input
  | _, .sum leftKey rightKey, _, _, _, leftSafe, rightSafe, input =>
      meaning_keyBound (.sum leftKey rightKey) leftSafe rightSafe input
  | _, .tensor shape element, _, _, _, leftSafe, rightSafe, input =>
      meaning_keyBound (.tensor shape element) leftSafe rightSafe input
  | _, .data sort keys, _, _, _, leftSafe, rightSafe, input =>
      meaning_keyBound (.data sort keys) leftSafe rightSafe input

structure Ready {key : Syntax.Type.Ty} (equality : Syntax.KeyCompare.Equality key) : Prop where
  safe : ∀ {current : Syntax.Core.Ctx} {left right : Syntax.Core.Val current key}, Safe left Measure.Set.univ →
    Safe right Measure.Set.univ → Safe (equality.same left right) Measure.Set.univ
  sound : ∀ {current : Syntax.Core.Ctx} {left right : Syntax.Core.Val current key} (leftSafe : Safe left Measure.Set.univ)
    (rightSafe : Safe right Measure.Set.univ) (input : (Space.Types.environment current).Carrier),
    Safe.Meaning.meaning (equality.same left right) (safe leftSafe rightSafe) input = true ↔
      Safe.Meaning.meaning left leftSafe input = Safe.Meaning.meaning right rightSafe input

def keyEquality {key : Ty} (keyType : Key key) : Syntax.KeyCompare.Equality key where
  same := keyEq keyType

@[trust_claim] theorem keyEquality_ready {key : Ty} (keyType : Key key) :
    Ready (keyEquality keyType) :=
  ⟨keyEq_safe keyType, meaning_keyEq keyType⟩

end RePPL.Ch.Meaning.Memo.Keys
