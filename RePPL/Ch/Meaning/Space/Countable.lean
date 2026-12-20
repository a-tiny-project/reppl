module

public import RePPL.Ch.Meaning.Space.Comparison
public import RePPL.Ch.Carrier.Presentation
public import Probability.QuasiBorel.SFinite.Counting
public import Probability.QuasiBorel.Probability.Countable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Superposition and memoization over countable types

`superpose` adds its body's laws over every value of a countable index type.
The values are the ones the index type's enumeration names, carried into the
index's quasi-Borel space, so the sum is Probability's countable sum of s-finite
laws and a natural the enumeration refuses adds the zero law.

`mem` draws one table of the body's results over a countable key type. At each
environment the table's law is the product of the body's laws at the keys, so
distinct keys draw independently and a key read twice gives one value. The
product needs a standard-Borel result, so `mem` has a meaning when its result
type is first order: the body's laws cross to the result's measurable carrier,
Probability takes their countable product there, and the table comes back through
the first-order comparison of the arrow type.
-/

namespace RePPL.Ch.Meaning.Space.Countable

open Probability

/-- One summand of a superposition: the body at the index value a natural
names, or the zero law at a natural the enumeration refuses. -/
noncomputable def superposeTerm {parameter : QuasiBorel.Space Types.randomSource}
    {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space index) parameter)
      (Monad.laws .sfin (Types.space result)))
    (position : Nat) : QuasiBorel.Hom parameter (Monad.laws .sfin (Types.space result)) :=
  match (countable.enumeration Carrier.Base.base).decode position with
  | some value =>
      QuasiBorel.Hom.comp body
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.constant _ _ (Comparison.ofAtomic countable.firstOrder value))
          (QuasiBorel.Hom.identity _))
  | none => QuasiBorel.Hom.constant _ _ (QuasiBorel.SFinite.zero _)

/-- The superposition of a body over a countable index: the countable sum of
the body's laws at every index value. -/
@[trust_claim] noncomputable def superposeValue {parameter : QuasiBorel.Space Types.randomSource}
    {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space index) parameter)
      (Monad.laws .sfin (Types.space result))) :
    QuasiBorel.Hom parameter (Monad.laws .sfin (Types.space result)) :=
  QuasiBorel.SFinite.sum (superposeTerm countable body)

/-- At one environment the superposition sums the body's laws at the named
index values. -/
@[trust_claim] theorem superposeValue_apply {parameter : QuasiBorel.Space Types.randomSource}
    {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space index) parameter)
      (Monad.laws .sfin (Types.space result)))
    (input : parameter.Carrier) :
    superposeValue countable body input = QuasiBorel.SFinite.Law.sum fun position =>
      match (countable.enumeration Carrier.Base.base).decode position with
      | some value => body (Comparison.ofAtomic countable.firstOrder value, input)
      | none => QuasiBorel.SFinite.zero _ := by
  apply congrArg QuasiBorel.SFinite.Law.sum
  funext position
  unfold superposeTerm
  cases (countable.enumeration Carrier.Base.base).decode position with
  | none => rfl
  | some value => rfl

/-- Two superpositions agree at two environments when their bodies agree at
every index value paired with those environments. -/
@[trust_claim] theorem superposeValue_congr_at
    {parameter other : QuasiBorel.Space Types.randomSource} {index result : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index)
    (left : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space index) parameter)
      (Monad.laws .sfin (Types.space result)))
    (right : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space index) other)
      (Monad.laws .sfin (Types.space result)))
    {leftInput : parameter.Carrier} {rightInput : other.Carrier}
    (equal : ∀ point : (Types.space index).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    superposeValue countable left leftInput = superposeValue countable right rightInput := by
  rw [superposeValue_apply, superposeValue_apply]
  apply congrArg QuasiBorel.SFinite.Law.sum
  funext position
  cases (countable.enumeration Carrier.Base.base).decode position with
  | none => rfl
  | some value => exact equal _

/-- A memoizer's body read with its key on the key's measurable carrier and its
laws carried to the result's measurable carrier. -/
noncomputable def memBody {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space key) parameter)
      (Monad.laws .prob (Types.space result))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.atomic keyEvidence.firstOrder) parameter)
      (QuasiBorel.Probability.object (Types.atomic resultEvidence)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence))
    (QuasiBorel.Hom.comp body
      (QuasiBorel.Space.productMap (Comparison.ofAtomic keyEvidence.firstOrder)
        (QuasiBorel.Hom.identity _)))

/-- A key's code is injective, so distinct keys name distinct factors. -/
theorem encode_injective {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) :
    Function.Injective (keyEvidence.enumeration Carrier.Base.base).encode :=
  fun _ _ equal => (keyEvidence.enumeration Carrier.Base.base).encode_injective _ _ equal

/-- A key's code, read from its quasi-Borel carrier. -/
noncomputable def keyCode {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) (value : (Types.space key).Carrier) : Nat :=
  (keyEvidence.enumeration Carrier.Base.base).encode
    (show key.denote Carrier.Base.base from Comparison.toAtomic keyEvidence.firstOrder value)

@[trust_claim] theorem keyCode_injective {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) :
    Function.Injective (keyCode keyEvidence) := fun first second same => by
  have read := congrArg (Comparison.ofAtomic keyEvidence.firstOrder) (encode_injective keyEvidence same)
  rwa [Comparison.ofAtomic_toAtomic, Comparison.ofAtomic_toAtomic] at read

@[trust_claim] theorem map_avoids {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result) (law : QuasiBorel.SFinite.Law (Types.space key))
    (draw : QuasiBorel.Hom (Types.space key) (Types.space result))
    {region : Measure.Set (Types.space result).Carrier} (avoids : ∀ x, ¬region (draw x)) :
    (QuasiBorel.SFinite.map draw law).val.NullSet region := by
  rw [QuasiBorel.SFinite.map_val]
  have image : (Types.space result).toMeasurable.Measurable
      (fun y => ∃ x, Measure.Set.singleton (draw x) y) := by
    intro random accepted
    exact (Types.space result).toMeasurable.i_union_of_nat_injection _
      (keyCode_injective keyEvidence) (fun x => Measure.Set.singleton (draw x))
      (fun x => @Comparison.singleton_measurable _ resultEvidence (draw x)) accepted
  have supported := (Measure.Measure.ae_map_iff draw draw.toMeasurable (measure := law.val) @image).mpr
    (Measure.Measure.ae_of_forall fun x => ⟨x, rfl⟩)
  refine Measure.Measure.NullSet.mono supported ?_
  rintro y escaped ⟨x, rfl⟩
  exact avoids x escaped

/-- The table a memoizer draws: at each environment, the product over the keys
of the body's laws, as a law on the arrow type's space. -/
@[trust_claim] noncomputable def memValue {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result)
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space key) parameter)
      (Monad.laws .prob (Types.space result))) :
    QuasiBorel.Hom parameter (Monad.laws .prob (Types.space (.arrow key result))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence)))
    (QuasiBorel.Probability.countableProduct (keyEvidence.enumeration Carrier.Base.base).encode
      (encode_injective keyEvidence) keyEvidence.firstOrder.singleton_measurable
      resultEvidence.standardBorel (memBody keyEvidence resultEvidence body))

/-- Read on the table's measurable carrier, the memoizer's law at one
environment is the product of the body's laws at the keys. -/
@[trust_claim] theorem memValue_isProduct {context : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (body : QuasiBorel.Hom (Types.environment (key :: context))
      (Monad.laws .prob (Types.space result)))
    (input : (Types.environment context).Carrier) :
    Measure.Pi.IsProduct
      (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.memo keyEvidence resultEvidence).standardBorel
        (QuasiBorel.Probability.map (Comparison.toAtomic (.memo keyEvidence resultEvidence))
          (memValue keyEvidence resultEvidence body input))).val
      fun value =>
        (QuasiBorel.Probability.StandardBorel.toGiry resultEvidence.standardBorel
          (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)
            (body (Comparison.ofAtomic keyEvidence.firstOrder value, input)))).val := by
  have inverse : QuasiBorel.Hom.comp (Comparison.toAtomic (.memo keyEvidence resultEvidence))
        (Comparison.ofAtomic (.memo keyEvidence resultEvidence)) = QuasiBorel.Hom.identity _ :=
    QuasiBorel.Hom.ext (Comparison.toAtomic_ofAtomic (.memo keyEvidence resultEvidence))
  have roundTrip : ∀ law,
      QuasiBorel.Probability.map (Comparison.toAtomic (.memo keyEvidence resultEvidence))
          (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence))
            law) = law := fun law => by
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
@[trust_claim] theorem memValue_congr_at {parameter other : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result)
    (left : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space key) parameter)
      (Monad.laws .prob (Types.space result)))
    (right : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space key) other)
      (Monad.laws .prob (Types.space result)))
    {leftInput : parameter.Carrier} {rightInput : other.Carrier}
    (equal : ∀ point : (Types.space key).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    memValue keyEvidence resultEvidence left leftInput =
      memValue keyEvidence resultEvidence right rightInput :=
  congrArg
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence))).toFun
    (QuasiBorel.Probability.countableProduct_congr_at _ (encode_injective keyEvidence) _ _ _ _
      fun value =>
        congrArg (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)).toFun
          (equal (Comparison.ofAtomic keyEvidence.firstOrder value)))

/-- The memoizer itself has the iid renaming law when its captured body law
ignores the key. This statement reads the existing QBS memo law on its
first-order measurable carrier. -/
@[trust_claim] theorem memValue_iid_relabel {context : RePPL.Ch.Syntax.Core.Ctx}
    {result : RePPL.Ch.Syntax.Type.Ty} (resultEvidence : RePPL.Ch.Syntax.FirstOrder result)
    (body : Probability.QuasiBorel.Hom (RePPL.Ch.Meaning.Space.Types.environment (.nat :: context))
      (RePPL.Ch.Meaning.Space.Monad.laws .prob (RePPL.Ch.Meaning.Space.Types.space result)))
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier)
    (ν : Probability.Measure.Measure resultEvidence.space)
    (iid : ∀ k,
      (Probability.QuasiBorel.Probability.StandardBorel.toGiry resultEvidence.standardBorel
          (Probability.QuasiBorel.Probability.map
            (RePPL.Ch.Meaning.Space.Comparison.toAtomic resultEvidence) (body (k, input)))).val = ν)
    (σ : Nat → Nat) (injective : Function.Injective σ) :
    let μ :=
      (Probability.QuasiBorel.Probability.StandardBorel.toGiry
        (RePPL.Ch.Syntax.FirstOrder.memo .nat resultEvidence).standardBorel
        (Probability.QuasiBorel.Probability.map
          (RePPL.Ch.Meaning.Space.Comparison.toAtomic (.memo .nat resultEvidence))
          (RePPL.Ch.Meaning.Space.Countable.memValue .nat resultEvidence body input))).val
    μ.map (fun point k => point (σ k))
        (Probability.Measure.Space.pi_reindex (fun _ : Nat => resultEvidence.space) σ) = μ := by
  dsimp only
  apply Probability.Measure.Pi.iid_product_relabel (σ := σ) (injective := injective)
  have product := RePPL.Ch.Meaning.Space.Countable.memValue_isProduct .nat resultEvidence body input
  simp only [RePPL.Ch.Meaning.Space.Comparison.ofAtomic, iid] at product
  exact product

end RePPL.Ch.Meaning.Space.Countable
