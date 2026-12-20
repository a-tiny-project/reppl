module

public import RePPL.Ch.Meaning.Space.Countable
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.FirstOrder.ProductRead
public import Probability.Measure.Kernel.Pi.Law
public import Probability.QuasiBorel.Equality
public import Probability.QuasiBorel.Measurable.Equality
public import Probability.QuasiBorel.SFinite.Probability.Monad

/-!
# One read of a memo table

A memo table's law is a product. Drawing one coordinate from its own law and
writing it over the old one leaves the law where it was (`table_update`), so a
computation that reads a coordinate of a drawn table is the same law as one that
draws the coordinate fresh and overwrites the table with it (`read_law`). Every
lazy-cache rule rests on this law and on no other property of the table.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Table

open Probability Probability.QuasiBorel

variable {K V Z P : Space Meaning.Space.Types.randomSource}

open Classical in
/-- A Boolean branch of two morphisms. -/
noncomputable def branch {X Y : Space Meaning.Space.Types.randomSource}
    (test : Hom X (Meaning.Space.Types.space .bool)) (yes no : Hom X Y) : Hom X Y where
  toFun := fun point => if test point = true then yes point else no point
  map_random := by
    intro random accepted
    have region : Measure.Real.borel.Measurable (fun seed => test (random seed) = true) :=
      (test.map_random accepted)
        (Measure.Space.discrete_measurable (fun value : Bool => value = true))
    exact Space.ite_random region (yes.map_random accepted) (no.map_random accepted)

theorem branch_true {X Y : Space Meaning.Space.Types.randomSource}
    {test : Hom X (Meaning.Space.Types.space .bool)} {yes no : Hom X Y} {point : X.Carrier}
    (holds : test point = true) : branch test yes no point = yes point :=
  ite_eq_left holds

theorem branch_false {X Y : Space Meaning.Space.Types.randomSource}
    {test : Hom X (Meaning.Space.Types.space .bool)} {yes no : Hom X Y} {point : X.Carrier}
    (fails : test point ≠ true) : branch test yes no point = no point :=
  ite_eq_right fails

/-- Key equality as a morphism into the Booleans. -/
noncomputable def keyTest (equality : KeyEquality K) :
    Hom (Space.product K K) (Meaning.Space.Types.space .bool) :=
  Hom.comp
    (Space.copair (Hom.constant _ (Meaning.Space.Types.space .bool) false)
      (Hom.constant _ (Meaning.Space.Types.space .bool) true))
    equality.decide

theorem keyTest_iff (equality : KeyEquality K) (x y : K.Carrier) :
    keyTest equality (x, y) = true ↔ x = y := by
  rw [← equality.decide_iff x y]
  change Sum.elim (fun _ => false) (fun _ => true) (equality.decide (x, y)) = true ↔ _
  cases equality.decide (x, y) with
  | inl _ => simp
  | inr _ => exact iff_of_true rfl rfl

/-- Write one value into a function at one key. -/
noncomputable def overwrite (equality : KeyEquality K) :
    Hom (Space.product (Space.product (Space.exponential K V) K) V) (Space.exponential K V) :=
  Space.curry (branch
    (Hom.comp (keyTest equality)
      (Space.pair (Space.second _ _)
        (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))))
    (Hom.comp (Space.second _ _) (Space.first _ _))
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
        (Space.second _ _))))

theorem overwrite_same (equality : KeyEquality K) (table : (Space.exponential K V).Carrier)
    (key : K.Carrier) (value : V.Carrier) : overwrite equality ((table, key), value) key = value :=
  branch_true ((keyTest_iff equality key key).mpr rfl)

theorem overwrite_other (equality : KeyEquality K) (table : (Space.exponential K V).Carrier)
    {key other : K.Carrier} (value : V.Carrier) (different : other ≠ key) :
    overwrite equality ((table, key), value) other = table other :=
  branch_false fun holds => different ((keyTest_iff equality other key).mp holds)

/-- Write at one fixed key. -/
noncomputable def overwriteAt (equality : KeyEquality K) (key : K.Carrier) :
    Hom (Space.product (Space.exponential K V) V) (Space.exponential K V) :=
  Hom.comp (overwrite equality)
    (Space.pair (Space.pair (Space.first _ _) (Hom.constant _ K key)) (Space.second _ _))

private theorem map_congr_fun {α β : Type} {source : Measure.Space α} {target : Measure.Space β}
    (measure : Measure.Measure source) {first second : α → β}
    (firstMeasurable : Measure.MeasurableMap source target first)
    (secondMeasurable : Measure.MeasurableMap source target second) (same : first = second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst same
  rfl

/-- **The table law.** Drawing one coordinate of a product table from its own
law and writing it over the old one leaves the table's law where it was. -/
theorem table_update {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result)
    (law : (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (.arrow key result))).Carrier)
    (body : (Meaning.Space.Types.space key).Carrier →
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)).Carrier)
    (product : Measure.Pi.IsProduct
      (Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultEvidence) law)
      fun value =>
        Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence
          (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value)))
    (equality : KeyEquality (Meaning.Space.Types.space key))
    (at_ : (Meaning.Space.Types.space key).Carrier) :
    SFinite.map (overwriteAt equality at_)
        (SFinite.product (Meaning.Space.Types.space (.arrow key result))
          (Meaning.Space.Types.space result)
          (SFinite.ofProbability law, SFinite.ofProbability (body at_))) =
      SFinite.ofProbability law := by
  let memo : Syntax.FirstOrder (.arrow key result) := .memo keyEvidence resultEvidence
  let keyAt := Meaning.Space.Comparison.toAtomic keyEvidence.firstOrder at_
  let coordinate := fun value =>
    Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence
      (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value))
  have coordinateAt : coordinate keyAt =
      Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence (body at_) := by
    show Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence
        (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder
          (Meaning.Space.Comparison.toAtomic keyEvidence.firstOrder at_))) = _
    rw [Meaning.Space.Comparison.ofAtomic_toAtomic]
  have finite : Measure.Measure.SFinite (coordinate keyAt) :=
    Measure.Measure.SFinite.ofFinite (product.law_probability keyAt).to_finite
  have read := Meaning.FirstOrder.ProductRead.product_read
    (Meaning.FirstOrder.Values.toAtomic_measurable memo)
    (Meaning.FirstOrder.Values.toAtomic_measurable resultEvidence) (SFinite.ofProbability law)
    (SFinite.ofProbability (body at_)) finite
    (Meaning.FirstOrder.Values.lawMeasure_eq .prob memo law).symm
    (coordinateAt.trans
      (Meaning.FirstOrder.Values.lawMeasure_eq .prob resultEvidence (body at_))).symm
  have updated := product.update keyAt finite
  apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin memo
  rw [Meaning.FirstOrder.Values.lawMeasure_eq .sfin, Meaning.FirstOrder.Values.lawMeasure_eq .sfin]
  show ((SFinite.map (overwriteAt equality at_) _).val).map _ _ = _
  rw [SFinite.map_val, Measure.Measure.map_comp]
  refine Eq.trans ?_ (updated.trans (Meaning.FirstOrder.Values.lawMeasure_eq .prob memo law))
  rw [← read]
  refine Eq.trans ?_ (Measure.Measure.map_comp _ _ _ _ _).symm
  apply map_congr_fun
  funext pair
  funext value
  show Meaning.Space.Comparison.toAtomic resultEvidence
      (overwriteAt equality at_ pair
        (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value)) = _
  by_cases same : value = keyAt
  · rw [same, Measure.Pi.replace_same]
    have back : Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder keyAt = at_ :=
      Meaning.Space.Comparison.ofAtomic_toAtomic _ at_
    show Meaning.Space.Comparison.toAtomic resultEvidence
        (overwrite equality ((pair.1, at_), pair.2)
          (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder keyAt)) = _
    rw [back, overwrite_same]
  · rw [Measure.Pi.replace_other _ _ same]
    have different : Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value ≠
        at_ := fun equal => same (by
          have carried := congrArg (Meaning.Space.Comparison.toAtomic keyEvidence.firstOrder) equal
          rwa [Meaning.Space.Comparison.toAtomic_ofAtomic] at carried)
    show Meaning.Space.Comparison.toAtomic resultEvidence
        (overwrite equality ((pair.1, at_), pair.2)
          (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value)) = _
    rw [overwrite_other _ _ _ different]
    rfl

/-- **The one-read law.** A computation that reads one coordinate of a drawn
product table is the law of one that draws the coordinate from its own law and
overwrites the table with it. -/
theorem read_law {key result : Syntax.Type.Ty} {target : Space Meaning.Space.Types.randomSource}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (law : (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (.arrow key result))).Carrier)
    (body : (Meaning.Space.Types.space key).Carrier →
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)).Carrier)
    (product : Measure.Pi.IsProduct
      (Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultEvidence) law)
      fun value =>
        Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence
          (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value)))
    (equality : KeyEquality (Meaning.Space.Types.space key))
    (at_ : (Meaning.Space.Types.space key).Carrier)
    (kernel : Hom
      (Space.product (Meaning.Space.Types.space result)
        (Meaning.Space.Types.space (.arrow key result)))
      (SFinite.object target)) :
    SFinite.bind (SFinite.ofProbability law)
        (Hom.comp kernel
          (Space.pair
            (Hom.comp (Space.evaluate _ _)
              (Space.pair (Hom.identity _) (Hom.constant _ (Meaning.Space.Types.space key) at_)))
            (Hom.identity _))) =
      SFinite.bind (SFinite.ofProbability law)
        (SFinite.bindContext (Hom.constant _ _ (SFinite.ofProbability (body at_)))
          (Hom.comp kernel (Space.pair (Space.second _ _) (overwriteAt equality at_)))) := by
  rw [← SFinite.product_bind]
  have updated := table_update keyEvidence resultEvidence law body product equality at_
  conv => lhs; rw [← updated]
  rw [SFinite.bind_map]
  apply congrArg
  apply Hom.ext
  intro pair
  show kernel (overwriteAt equality at_ pair at_, overwriteAt equality at_ pair) =
    kernel (pair.2, overwriteAt equality at_ pair)
  have atKey : overwriteAt equality at_ pair at_ = pair.2 := overwrite_same _ _ _ _
  rw [atKey]

/-- A memoizer's table satisfies the product premise of the two laws above. -/
theorem memValue_product {context : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (body : Hom (Meaning.Space.Types.environment (key :: context))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)))
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Measure.Pi.IsProduct
      (Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultEvidence)
        (Meaning.Space.Countable.memValue keyEvidence resultEvidence body input))
      fun value =>
        Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence
          (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value, input)) :=
  Meaning.Space.Countable.memValue_isProduct keyEvidence resultEvidence body input

end RePPL.Ch.MemScope.Table
