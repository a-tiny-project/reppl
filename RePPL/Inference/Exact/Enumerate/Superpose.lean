module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.Memo
public import RePPL.Ch.Exact.Check.Enumeration
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Superpose

open Ch Ch.Syntax.Core Ch.Surface.Derived.Memo Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Real

structure Finite (index : Ty) where
  values : List (index.denote base)
  lists : Probability.FiniteEnumeration values
  quote : {context : Ctx} → index.denote base → Val context index
  quote_pure : ∀ {context : Ctx} (value : index.denote base), Core.Pure (quote (context := context) value)
  eval_quote : ∀ {context : Ctx} (value : index.denote base) (input : Env base context),
    (quote value).eval base (quote_pure value) input = value

namespace FiniteKey

variable {context : Ctx}

def quote : {index : Ty} → FiniteKey index → index.denote base → Val context index
  | _, .unit, _ => .unit
  | _, .bool, value => .bool value
  | _, .index shape, value => .literal (.index shape) value
  | _, .product left right, value => .pair (quote left value.1) (quote right value.2)
  | _, .sum left _, .inl value => .inl (quote left value)
  | _, .sum _ right, .inr value => .inr (quote right value)

theorem quote_pure :
    {index : Ty} →
      (finite : FiniteKey index) →
      (value : index.denote base) →
      Core.Pure (quote (context := context) finite value)
  | _, .unit, _ | _, .bool, _ | _, .index _, _ => rfl
  | _, .product left right, value => by
      have first := quote_pure left value.1
      have second := quote_pure right value.2
      simp only [Core.Pure] at first second
      simp [quote, Core.Pure, Phrase.admitted, first, second]
  | _, .sum left right, .inl value => by
      have quoted := quote_pure left value
      simp only [Core.Pure] at quoted
      simp [quote, Core.Pure, Phrase.admitted, left.key.firstOrder.total,
        right.key.firstOrder.total, quoted]
  | _, .sum left right, .inr value => by
      have quoted := quote_pure right value
      simp only [Core.Pure] at quoted
      simp [quote, Core.Pure, Phrase.admitted, left.key.firstOrder.total,
        right.key.firstOrder.total, quoted]

theorem eval_quote :
    {index : Ty} →
      (finite : FiniteKey index) →
      (value : index.denote base) →
      (input : Env base context) →
      (quote finite value).eval base (quote_pure finite value) input = value
  | _, .unit, _, _ | _, .bool, _, _ => by simp only [quote, phrase_eval]; rfl
  | _, .index _, _, _ => by simp only [quote, phrase_eval]; rfl
  | _, .product left right, value, input => by
      cases value with
      | mk first second =>
          simp only [quote, phrase_eval, eval_quote left first input, eval_quote right second input]
  | _, .sum left _, .inl value, input => by
      simp only [quote, phrase_eval, eval_quote left value input]
  | _, .sum _ right, .inr value, input => by
      simp only [quote, phrase_eval, eval_quote right value input]

def values : {index : Ty} → FiniteKey index → List (index.denote base)
  | _, .unit => [()]
  | _, .bool => [false, true]
  | _, .index shape => Shape.enumerate shape
  | _, .product left right =>
      (values left).flatMap fun first => (values right).map fun second => (first, second)
  | _, .sum left right => (values left).map Sum.inl ++ (values right).map Sum.inr

theorem values_keys : {index : Ty} → (key : FiniteKey index) → values key = key.keys base
  | _, .unit | _, .bool | _, .index _ => rfl
  | _, .product left right => by
      simp only [values, FiniteKey.keys, values_keys left, values_keys right]
  | _, .sum left right => by simp only [values, FiniteKey.keys, values_keys left, values_keys right]

def finite {index : Ty} (key : FiniteKey index) : Finite index where
  values := values key
  lists := by
    rw [values_keys]
    exact ⟨key.keys_nodup base, key.mem_keys base⟩
  quote := quote key
  quote_pure := quote_pure key
  eval_quote := eval_quote key

end FiniteKey

def infer : {index : Ty} → Key index → Option (FiniteKey index)
  | _, .unit => some .unit
  | _, .bool => some .bool
  | _, .index shape => some (.index shape)
  | _, .product left right => do return .product (← infer left) (← infer right)
  | _, .sum left right => do return .sum (← infer left) (← infer right)
  | _, .nat | _, .tensor _ _ | _, .data _ _ => none

theorem infer_key_eq : {index : Ty} → {countable : Key index} →
    {fk : FiniteKey index} →
    infer countable = some fk → fk.key = countable
  | _, .unit, .unit, _ => rfl
  | _, .bool, .bool, _ => rfl
  | _, .index _, .index _, _ => rfl
  | _, .product left right, fk, h => by
      simp only [infer, Bind.bind, Option.bind] at h
      cases hl : infer left with
      | none => rw [hl] at h; cases h
      | some fl =>
          rw [hl] at h
          cases hr : infer right with
          | none => rw [hr] at h; cases h
          | some fr =>
              rw [hr] at h
              injection h with eq
              subst eq
              simp [FiniteKey.key, infer_key_eq hl, infer_key_eq hr]
  | _, .sum left right, fk, h => by
      simp only [infer, Bind.bind, Option.bind] at h
      cases hl : infer left with
      | none => rw [hl] at h; cases h
      | some fl =>
          rw [hl] at h
          cases hr : infer right with
          | none => rw [hr] at h; cases h
          | some fr =>
              rw [hr] at h
              injection h with eq
              subst eq
              simp [FiniteKey.key, infer_key_eq hl, infer_key_eq hr]
  | _, .nat, _, h => by cases h
  | _, .tensor _ _, _, h => by cases h
  | _, .data _ _, _, h => by cases h

theorem listSum_eq (values : List ENNReal) :
    Exact.Check.Enumeration.listSum values = ENNReal.additiveLaws.listSum values := by
  induction values with
  | nil => rfl
  | cons value others previous => exact congrArg (ENNReal.add value) previous

@[trust_claim] theorem kernel_finite {context : Ctx} {index ty : Ty} (countable : Key index)
    (finite : Finite index) {body : Code (index :: context) .sfin ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (meaning : FirstOrderInterpretation environment result (.superpose countable body))
    (bodyMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons countable.firstOrder environment) result body)
    (input : Env base context) :
    meaning.kernel input =
      Measure.listSum (finite.values.map fun value => bodyMeaning.kernel (value, input)) := by
  rw [FirstOrderInterpretation.kernel_superpose_apply countable meaning bodyMeaning]
  apply Measure.ext
  intro set measurable
  rw [Measure.sum_apply _ measurable, Measure.listSum_apply _ measurable, List.map_map]
  have decoded := Exact.Check.Enumeration.tsum_decode (countable.enumeration base) finite.lists
    (fun value => bodyMeaning.kernel (value, input) set)
  refine (ENNReal.tsum_congr fun position => ?_).trans (decoded.trans (listSum_eq _))
  cases (countable.enumeration base).decode position with
  | none => exact Measure.zero_apply set
  | some _ => rfl

end RePPL.Inference.Exact.Enumerate.Superpose
