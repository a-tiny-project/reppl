module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Meaning.Space.Atoms
public import RePPL.Ch.Carrier.Points
public import Probability.QuasiBorel.Measurable.Product
public import Probability.QuasiBorel.Measurable.Pi
public import Probability.QuasiBorel.Measurable.Sum
public import Probability.QuasiBorel.Measurable.Countable
public import Probability.QuasiBorel.Measurable.Tree
public import Probability.QuasiBorel.Tree.Map
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Comparing first-order spaces with measurable carriers

A first-order type's quasi-Borel space is isomorphic to the quasi-Borel space
its measurable carrier generates. `toAtomic` and `ofAtomic` are the two
directions, built together by recursion on the type, and they are mutually
inverse. A tree maps its fields one way or the other, so a declaration's fields
are compared by recursion on its sorts and constructors alongside. The interpretation reads them wherever a law enters through the
kernel semantics' measurable carriers.
-/

namespace RePPL.Ch.Meaning.Space.Comparison

open Probability

/-- A table's key is first order. -/
theorem memo_key {key result : Syntax.Type.Ty} (evidence : Syntax.FirstOrder (ty% key → result)) :
    Syntax.FirstOrder key := by
  cases evidence with
  | memo keyEvidence _ => exact keyEvidence.firstOrder

/-- A table's key has an injective code. -/
theorem memo_countable {key result : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (ty% key → result)) :
    ∃ code : key.denote Carrier.Base.base → Nat, Function.Injective code := by
  cases evidence with
  | memo keyEvidence _ =>
      exact ⟨(keyEvidence.enumeration Carrier.Base.base).encode,
        fun left right equal =>
          (keyEvidence.enumeration Carrier.Base.base).encode_injective left right equal⟩

/-- The two morphisms between a quasi-Borel space and the space a measurable
carrier generates. They are built together because a table's values go one way
while its key goes the other. -/
structure Comparison (first : QuasiBorel.Space Types.randomSource) {Value : Type}
    (carrier : Measure.Space Value) where
  toAtomic : QuasiBorel.Hom first (QuasiBorel.Space.ofMeasurable Measure.Real.borel carrier)
  ofAtomic : QuasiBorel.Hom (QuasiBorel.Space.ofMeasurable Measure.Real.borel carrier) first

mutual
/-- The comparison morphisms, by recursion on the first-order type. -/
@[trust_claim] noncomputable def comparison :
    {ty : Syntax.Type.Ty} →
      (evidence : Syntax.FirstOrder ty) →
      Comparison (Types.space ty) evidence.space
  | .unit, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .bool, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .atom, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .nat, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .real _, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .index _, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .product _ _, evidence =>
      let left := comparison evidence.product_left
      let right := comparison evidence.product_right
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.productToMeasurable Measure.Real.borel evidence.product_left.space
            evidence.product_right.space)
          (QuasiBorel.Space.productMap left.toAtomic right.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.productMap left.ofAtomic right.ofAtomic)
          (QuasiBorel.Space.productOfMeasurable Measure.Real.borel evidence.product_left.space
            evidence.product_right.space)⟩
  | .sum _ _, evidence =>
      let left := comparison evidence.sum_left
      let right := comparison evidence.sum_right
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.sumToMeasurable Measure.Real.borel evidence.sum_left.space
            evidence.sum_right.space)
          (QuasiBorel.Space.sumMap left.toAtomic right.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.sumMap left.ofAtomic right.ofAtomic)
          (QuasiBorel.Space.sumOfMeasurable Measure.Real.borel evidence.sum_left.space
            evidence.sum_right.space)⟩
  | .tensor shape _, evidence =>
      let element := comparison evidence.tensor_element
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.exponentialToMeasurable Measure.Real.borel
            (Measure.Space.discrete (Syntax.Type.Shape.Index shape)) evidence.tensor_element.space)
          (QuasiBorel.Space.exponentialMap (QuasiBorel.Hom.identity _) element.toAtomic),
        QuasiBorel.Hom.comp
          (QuasiBorel.Space.exponentialMap (QuasiBorel.Hom.identity _) element.ofAtomic)
          (QuasiBorel.Space.exponentialOfMeasurable Measure.Real.borel
            (Measure.Space.discrete (Syntax.Type.Shape.Index shape))
            ⟨Atoms.indexCode shape, Atoms.indexCode_injective shape⟩
            (fun _ => Measure.Space.discrete_measurable _) evidence.tensor_element.space)⟩
  | .arrow _ _, evidence =>
      let key := comparison (memo_key evidence)
      let result := comparison evidence.memo_result
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.exponentialToMeasurable Measure.Real.borel (memo_key evidence).space
            evidence.memo_result.space)
          (QuasiBorel.Space.exponentialMap key.ofAtomic result.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.exponentialMap key.toAtomic result.ofAtomic)
          (QuasiBorel.Space.exponentialOfMeasurable Measure.Real.borel (memo_key evidence).space
            (memo_countable evidence) (memo_key evidence).singleton_measurable
            evidence.memo_result.space)⟩
  | .thunk _ _, evidence => False.elim (by cases evidence)
  | .data children _ sort, evidence =>
      let fields := fieldsComparison evidence.data_fields
      let carriers := fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
        Syntax.FirstOrder.fieldsSpace evidence.data_fields sort ctor.val
      ⟨QuasiBorel.Hom.comp (QuasiBorel.Space.treeToMeasurable Measure.Real.borel carriers sort)
          (QuasiBorel.Space.treeMap
            (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
              (fields sort ctor.val).toAtomic)
            sort),
        QuasiBorel.Hom.comp
          (QuasiBorel.Space.treeMap
            (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
              (fields sort ctor.val).ofAtomic)
            sort)
          (QuasiBorel.Space.treeOfMeasurable (Syntax.Type.Children.fibreCode children)
            Measure.Real.borel carriers ⟨Real.Construction.Dedekind.zero⟩ sort)⟩
/-- The comparison morphisms of a first-order declaration's field, by sort and
constructor position. -/
@[trust_claim] noncomputable def fieldsComparison :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      (evidence : Syntax.FirstOrder.FirstOrderFields fields) →
      (sort ctor : Nat) →
      Comparison (Types.Fields.fieldSpace fields sort ctor)
        (Syntax.FirstOrder.fieldsSpace evidence sort ctor)
  | _, .nil, _, _, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | _, .cons _ _, evidence, 0, ctor => fieldListComparison evidence.head ctor
  | _, .cons _ _, evidence, sort + 1, ctor => fieldsComparison evidence.tail sort ctor
/-- The comparison morphisms of a first-order constructor's field, by position. -/
@[trust_claim] noncomputable def fieldListComparison :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      (evidence : Syntax.FirstOrder.FirstOrderFieldList fields) →
      (ctor : Nat) →
      Comparison (Types.FieldList.fieldSpace fields ctor)
        (Syntax.FirstOrder.fieldListSpace evidence ctor)
  | _, .nil, _, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | _, .cons _ _, evidence, 0 => comparison evidence.head
  | _, .cons _ _, evidence, ctor + 1 => fieldListComparison evidence.tail ctor
end

/-- Carry a first-order value from its quasi-Borel space to its measurable carrier. -/
@[trust_claim] noncomputable def toAtomic {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty) :
    QuasiBorel.Hom (Types.space ty) (Types.atomic evidence) :=
  (comparison evidence).toAtomic

/-- Carry a first-order value from its measurable carrier to its quasi-Borel space. -/
@[trust_claim] noncomputable def ofAtomic {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty) :
    QuasiBorel.Hom (Types.atomic evidence) (Types.space ty) :=
  (comparison evidence).ofAtomic

mutual
@[trust_claim] theorem toAtomic_ofAtomic :
    {ty : Syntax.Type.Ty} →
      (evidence : Syntax.FirstOrder ty) →
      (value : ty.denote Carrier.Base.base) →
      toAtomic evidence (ofAtomic evidence value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real _, _, _ => rfl
  | .index _, _, _ => rfl
  | .product _ _, evidence, value => by
      show (toAtomic evidence.product_left (ofAtomic evidence.product_left value.1),
          toAtomic evidence.product_right (ofAtomic evidence.product_right value.2)) = value
      rw [toAtomic_ofAtomic evidence.product_left value.1,
        toAtomic_ofAtomic evidence.product_right value.2]
      rfl
  | .sum _ _, evidence, value => by
      cases value with
      | inl value =>
          show Sum.inl (toAtomic evidence.sum_left (ofAtomic evidence.sum_left value)) =
            Sum.inl value
          rw [toAtomic_ofAtomic evidence.sum_left value]
      | inr value =>
          show Sum.inr (toAtomic evidence.sum_right (ofAtomic evidence.sum_right value)) =
            Sum.inr value
          rw [toAtomic_ofAtomic evidence.sum_right value]
  | .tensor _ _, evidence, value => by
      funext index
      show toAtomic evidence.tensor_element (ofAtomic evidence.tensor_element (value index)) =
        value index
      exact toAtomic_ofAtomic evidence.tensor_element (value index)
  | .arrow _ _, evidence, value => by
      funext point
      show toAtomic evidence.memo_result
          (ofAtomic evidence.memo_result
            (value (toAtomic (memo_key evidence) (ofAtomic (memo_key evidence) point)))) =
        value point
      rw [toAtomic_ofAtomic (memo_key evidence) point,
        toAtomic_ofAtomic evidence.memo_result (value point)]
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)
  | .data children _ _, evidence, value => by
      show Probability.Tree.mapFields _ (Probability.Tree.mapFields _ value) = value
      exact Probability.Tree.mapFields_inverse
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) field =>
          fieldsToAtomic_ofAtomic evidence.data_fields sort ctor.val field)
        value
theorem fieldsToAtomic_ofAtomic :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      (evidence : Syntax.FirstOrder.FirstOrderFields fields) →
      (sort ctor : Nat) →
      (value : fields.fieldDenote Carrier.Base.base sort ctor) →
      (fieldsComparison evidence sort ctor).toAtomic
          ((fieldsComparison evidence sort ctor).ofAtomic value) = value
  | _, .nil, _, _, _, _ => rfl
  | _, .cons _ _, evidence, 0, ctor, value => fieldListToAtomic_ofAtomic evidence.head ctor value
  | _, .cons _ _, evidence, sort + 1, ctor, value =>
      fieldsToAtomic_ofAtomic evidence.tail sort ctor value
theorem fieldListToAtomic_ofAtomic :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      (evidence : Syntax.FirstOrder.FirstOrderFieldList fields) →
      (ctor : Nat) →
      (value : fields.fieldDenote Carrier.Base.base ctor) →
      (fieldListComparison evidence ctor).toAtomic
          ((fieldListComparison evidence ctor).ofAtomic value) = value
  | _, .nil, _, _, _ => rfl
  | _, .cons _ _, evidence, 0, value => toAtomic_ofAtomic evidence.head value
  | _, .cons _ _, evidence, ctor + 1, value => fieldListToAtomic_ofAtomic evidence.tail ctor value
end

mutual
@[trust_claim] theorem ofAtomic_toAtomic :
    {ty : Syntax.Type.Ty} →
      (evidence : Syntax.FirstOrder ty) →
      (value : (Types.space ty).Carrier) →
      ofAtomic evidence (toAtomic evidence value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real _, _, _ => rfl
  | .index _, _, _ => rfl
  | .product _ _, evidence, value => by
      show (ofAtomic evidence.product_left (toAtomic evidence.product_left value.1),
          ofAtomic evidence.product_right (toAtomic evidence.product_right value.2)) = value
      rw [ofAtomic_toAtomic evidence.product_left value.1,
        ofAtomic_toAtomic evidence.product_right value.2]
      rfl
  | .sum _ _, evidence, value => by
      cases value with
      | inl value =>
          show Sum.inl (ofAtomic evidence.sum_left (toAtomic evidence.sum_left value)) =
            Sum.inl value
          rw [ofAtomic_toAtomic evidence.sum_left value]
      | inr value =>
          show Sum.inr (ofAtomic evidence.sum_right (toAtomic evidence.sum_right value)) =
            Sum.inr value
          rw [ofAtomic_toAtomic evidence.sum_right value]
  | .tensor _ _, evidence, value => by
      apply QuasiBorel.Hom.ext
      intro index
      show ofAtomic evidence.tensor_element (toAtomic evidence.tensor_element (value index)) =
        value index
      exact ofAtomic_toAtomic evidence.tensor_element (value index)
  | .arrow _ _, evidence, value => by
      apply QuasiBorel.Hom.ext
      intro point
      show ofAtomic evidence.memo_result
          (toAtomic evidence.memo_result
            (value (ofAtomic (memo_key evidence) (toAtomic (memo_key evidence) point)))) =
        value point
      rw [ofAtomic_toAtomic (memo_key evidence) point,
        ofAtomic_toAtomic evidence.memo_result (value point)]
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)
  | .data children _ _, evidence, value => by
      show Probability.Tree.mapFields _ (Probability.Tree.mapFields _ value) = value
      exact Probability.Tree.mapFields_inverse
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) field =>
          fieldsOfAtomic_toAtomic evidence.data_fields sort ctor.val field)
        value
theorem fieldsOfAtomic_toAtomic :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      (evidence : Syntax.FirstOrder.FirstOrderFields fields) →
      (sort ctor : Nat) →
      (value : (Types.Fields.fieldSpace fields sort ctor).Carrier) →
      (fieldsComparison evidence sort ctor).ofAtomic
          ((fieldsComparison evidence sort ctor).toAtomic value) = value
  | _, .nil, _, _, _, _ => rfl
  | _, .cons _ _, evidence, 0, ctor, value => fieldListOfAtomic_toAtomic evidence.head ctor value
  | _, .cons _ _, evidence, sort + 1, ctor, value =>
      fieldsOfAtomic_toAtomic evidence.tail sort ctor value
theorem fieldListOfAtomic_toAtomic :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      (evidence : Syntax.FirstOrder.FirstOrderFieldList fields) →
      (ctor : Nat) →
      (value : (Types.FieldList.fieldSpace fields ctor).Carrier) →
      (fieldListComparison evidence ctor).ofAtomic
          ((fieldListComparison evidence ctor).toAtomic value) = value
  | _, .nil, _, _, _ => rfl
  | _, .cons _ _, evidence, 0, value => ofAtomic_toAtomic evidence.head value
  | _, .cons _ _, evidence, ctor + 1, value => fieldListOfAtomic_toAtomic evidence.tail ctor value
end

@[trust_claim] theorem singleton_measurable {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty)
    (point : (Types.space ty).Carrier) :
    (Types.space ty).toMeasurable.Measurable (Measure.Set.singleton point) := by
  have injective : Function.Injective (toAtomic evidence) :=
    Function.LeftInverse.injective (g := ofAtomic evidence) (ofAtomic_toAtomic evidence)
  have equal : Measure.Set.singleton point = Measure.Set.preimage (toAtomic evidence)
      (Measure.Set.singleton (toAtomic evidence point)) :=
    Measure.Set.ext fun _ => injective.eq_iff.symm
  rw [equal]
  intro random accepted
  exact (toAtomic evidence).map_random accepted (evidence.singleton_measurable _)

end RePPL.Ch.Meaning.Space.Comparison
