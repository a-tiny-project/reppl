import RePPL.Ch.HigherOrder.Comparison
import RePPL.Ch.Semantics.Presentation
import Problib.QuasiBorel.SFinite.Counting
import Problib.QuasiBorel.Probability.Countable
import Trust.Claim

set_option autoImplicit false

/-!
# Superposition and memoization over countable types

`superpose` adds its body's laws over every value of a countable index type.
The values are the ones the index type's enumeration names, carried into the
index's quasi-Borel space, so the sum is Problib's countable sum of s-finite
laws and a natural the enumeration refuses adds the zero law.

`mem` draws one table of the body's results over a countable key type. At each
environment the table's law is the product of the body's laws at the keys, so
distinct keys draw independently and a key read twice gives one value. The
product needs a standard-Borel result, so `mem` has a meaning when its result
type is first order: the body's laws cross to the result's measurable carrier,
Problib takes their countable product there, and the table comes back through
the first-order comparison of the arrow type.
-/

namespace RePPL.Ch.HigherOrder

open Problib

/-- One summand of a superposition: the body at the index value a natural
names, or the zero law at a natural the enumeration refuses. -/
noncomputable def superposeTerm {context : Ctx} {index result : Ty} (countable : Countable index)
    (body : QuasiBorel.Hom (environment (index :: context)) (laws .sfin (space result)))
    (position : Nat) : QuasiBorel.Hom (environment context) (laws .sfin (space result)) :=
  match (countable.enumeration Semantics.base).decode position with
  | some value =>
      QuasiBorel.Hom.comp body (QuasiBorel.Space.pair
        (QuasiBorel.Hom.constant _ _ (ofAtomic countable.firstOrder value))
        (QuasiBorel.Hom.identity _))
  | none => QuasiBorel.Hom.constant _ _ (QuasiBorel.SFinite.zero _)

/-- The superposition of a body over a countable index: the countable sum of
the body's laws at every index value. -/
@[trust_claim] noncomputable def superposeValue {context : Ctx} {index result : Ty}
    (countable : Countable index)
    (body : QuasiBorel.Hom (environment (index :: context)) (laws .sfin (space result))) :
    QuasiBorel.Hom (environment context) (laws .sfin (space result)) :=
  QuasiBorel.SFinite.sum (superposeTerm countable body)

/-- At one environment the superposition sums the body's laws at the named
index values. -/
@[trust_claim] theorem superposeValue_apply {context : Ctx} {index result : Ty}
    (countable : Countable index)
    (body : QuasiBorel.Hom (environment (index :: context)) (laws .sfin (space result)))
    (input : (environment context).Carrier) :
    superposeValue countable body input =
      QuasiBorel.SFinite.Law.sum fun position =>
        match (countable.enumeration Semantics.base).decode position with
        | some value => body (ofAtomic countable.firstOrder value, input)
        | none => QuasiBorel.SFinite.zero _ := by
  apply congrArg QuasiBorel.SFinite.Law.sum
  funext position
  unfold superposeTerm
  cases (countable.enumeration Semantics.base).decode position with
  | none => rfl
  | some value => rfl

/-- Two superpositions agree at two environments when their bodies agree at
every index value paired with those environments. -/
@[trust_claim] theorem superposeValue_congr_at {context other : Ctx} {index result : Ty}
    (countable : Countable index)
    (left : QuasiBorel.Hom (environment (index :: context)) (laws .sfin (space result)))
    (right : QuasiBorel.Hom (environment (index :: other)) (laws .sfin (space result)))
    {leftInput : (environment context).Carrier} {rightInput : (environment other).Carrier}
    (equal : ∀ point : (space index).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    superposeValue countable left leftInput = superposeValue countable right rightInput := by
  rw [superposeValue_apply, superposeValue_apply]
  apply congrArg QuasiBorel.SFinite.Law.sum
  funext position
  cases (countable.enumeration Semantics.base).decode position with
  | none => rfl
  | some value => exact equal _

/-- A memoizer's body read with its key on the key's measurable carrier and its
laws carried to the result's measurable carrier. -/
noncomputable def memBody {context : Ctx} {key result : Ty} (keyEvidence : Key key)
    (resultEvidence : Semantics.FirstOrder result)
    (body : QuasiBorel.Hom (environment (key :: context)) (laws .prob (space result))) :
    QuasiBorel.Hom
      (QuasiBorel.Space.product (atomic keyEvidence.countable.firstOrder) (environment context))
      (QuasiBorel.Probability.object (atomic resultEvidence)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Probability.map (toAtomic resultEvidence))
    (QuasiBorel.Hom.comp body
      (QuasiBorel.Space.productMap (ofAtomic keyEvidence.countable.firstOrder)
        (QuasiBorel.Hom.identity _)))

/-- A key's code is injective, so distinct keys name distinct factors. -/
private theorem encode_injective {key : Ty} (keyEvidence : Key key) :
    Function.Injective (keyEvidence.countable.enumeration Semantics.base).encode :=
  fun _ _ equal => (keyEvidence.countable.enumeration Semantics.base).encode_injective _ _ equal

/-- The table a memoizer draws: at each environment, the product over the keys
of the body's laws, as a law on the arrow type's space. -/
@[trust_claim] noncomputable def memValue {context : Ctx} {key result : Ty}
    (keyEvidence : Key key) (resultEvidence : Semantics.FirstOrder result)
    (body : QuasiBorel.Hom (environment (key :: context)) (laws .prob (space result))) :
    QuasiBorel.Hom (environment context) (laws .prob (space (.arrow key result))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map (ofAtomic (.memo keyEvidence resultEvidence)))
    (QuasiBorel.Probability.countableProduct
      (keyEvidence.countable.enumeration Semantics.base).encode (encode_injective keyEvidence)
      keyEvidence.countable.firstOrder.singleton_measurable resultEvidence.standardBorel
      (memBody keyEvidence resultEvidence body))

/-- Read on the table's measurable carrier, the memoizer's law at one
environment is the product of the body's laws at the keys. -/
@[trust_claim] theorem memValue_isProduct {context : Ctx} {key result : Ty}
    (keyEvidence : Key key) (resultEvidence : Semantics.FirstOrder result)
    (body : QuasiBorel.Hom (environment (key :: context)) (laws .prob (space result)))
    (input : (environment context).Carrier) :
    Measure.Pi.IsProduct
      (QuasiBorel.Probability.StandardBorel.toGiry
        (Semantics.FirstOrder.memo keyEvidence resultEvidence).standardBorel
        (QuasiBorel.Probability.map (toAtomic (.memo keyEvidence resultEvidence))
          (memValue keyEvidence resultEvidence body input))).val
      fun value => (QuasiBorel.Probability.StandardBorel.toGiry resultEvidence.standardBorel
        (QuasiBorel.Probability.map (toAtomic resultEvidence)
          (body (ofAtomic keyEvidence.countable.firstOrder value, input)))).val := by
  have inverse : QuasiBorel.Hom.comp (toAtomic (.memo keyEvidence resultEvidence))
      (ofAtomic (.memo keyEvidence resultEvidence)) = QuasiBorel.Hom.identity _ :=
    QuasiBorel.Hom.ext (toAtomic_ofAtomic (.memo keyEvidence resultEvidence))
  have roundTrip : ∀ law,
      QuasiBorel.Probability.map (toAtomic (.memo keyEvidence resultEvidence))
          (QuasiBorel.Probability.map (ofAtomic (.memo keyEvidence resultEvidence)) law) = law :=
    fun law => by
      change (QuasiBorel.Hom.comp (QuasiBorel.Probability.map _)
        (QuasiBorel.Probability.map _)) law = law
      rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
      rfl
  change Measure.Pi.IsProduct (QuasiBorel.Probability.StandardBorel.toGiry _
    (QuasiBorel.Probability.map _ (QuasiBorel.Probability.map _
      (QuasiBorel.Probability.countableProduct _ _ _ _ _ input)))).val _
  rw [roundTrip]
  exact QuasiBorel.Probability.countableProduct_isProduct _ (encode_injective keyEvidence) _ _ _ _
    input

/-- Two memoizers agree at two environments when their bodies agree at every
key paired with those environments. -/
@[trust_claim] theorem memValue_congr_at {context other : Ctx} {key result : Ty}
    (keyEvidence : Key key) (resultEvidence : Semantics.FirstOrder result)
    (left : QuasiBorel.Hom (environment (key :: context)) (laws .prob (space result)))
    (right : QuasiBorel.Hom (environment (key :: other)) (laws .prob (space result)))
    {leftInput : (environment context).Carrier} {rightInput : (environment other).Carrier}
    (equal : ∀ point : (space key).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    memValue keyEvidence resultEvidence left leftInput =
      memValue keyEvidence resultEvidence right rightInput :=
  congrArg (QuasiBorel.Probability.map (ofAtomic (.memo keyEvidence resultEvidence))).toFun
    (QuasiBorel.Probability.countableProduct_congr_at _ (encode_injective keyEvidence) _ _ _ _
      fun value => congrArg (QuasiBorel.Probability.map (toAtomic resultEvidence)).toFun
        (equal (ofAtomic keyEvidence.countable.firstOrder value)))

end RePPL.Ch.HigherOrder
