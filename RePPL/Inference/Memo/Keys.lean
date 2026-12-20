module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Memo.Sites
public import RePPL.Ch.Meaning.Memo.Keys
meta import Trust.Claim

@[expose] public section

/-! # Comparing keys, and the first site of each key

A read rewrite compares keys at run time with `keyEq`, a λCh term at every key
type: `natEq` at naturals, `indexEq` at indices, a Boolean case at Booleans,
componentwise at pairs, by case at sums, a fold over the positions at tensors,
and a fold to a comparison function at declared data.

`firstMatch` selects the value of the first arm whose condition holds. The
rewrite uses it twice: to lay the keys of the read sites into a tensor, and to
send each site to the lane of the first site with an equal key.
-/

set_option autoImplicit false

namespace RePPL.Inference.Memo.Keys

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space

export Ch.Syntax.KeyCompare (keyEq)
export Ch.Meaning.Memo.Keys (first_pure second_pure keyEq_pure keyEq_eval keyEq_measurable)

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
  | arm :: rest, default =>
      let remaining := firstMatch rest default
      ch% if arm.condition then arm.value else remaining

theorem firstMatch_pure {context : Ctx} {ty : Ty} {default : Val context ty}
    (defaultPure : Pure default) : (arms : List (Arm context ty)) → Pure (firstMatch arms default)
  | [] => defaultPure
  | arm :: rest => by
      simp only [Core.Pure, firstMatch, Phrase.admitted, arm.conditionPure, arm.valuePure,
        firstMatch_pure defaultPure rest, Bool.and_self]

/-- The selected value is the value of the first arm that holds. -/
@[trust_claim] theorem firstMatch_eval {context : Ctx} {ty : Ty} {default : Val context ty}
    (defaultPure : Pure default) (environment : Env base context) :
    (arms : List (Arm context ty)) →
      (pure : Pure (firstMatch arms default)) →
      (firstMatch arms default).eval base pure environment =
        ((arms.find? fun arm => arm.condition.eval base arm.conditionPure environment).map
            fun arm => arm.value.eval base arm.valuePure environment).getD
          (default.eval base defaultPure environment)
  | [], _ => rfl
  | arm :: rest, pure => by
      simp only [firstMatch, phrase_eval, List.find?_cons]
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

end RePPL.Inference.Memo.Keys
