import RePPL.Ch.HigherOrder.Atoms
import RePPL.Ch.Semantics.Points
import Problib.QuasiBorel.Measurable.Product
import Problib.QuasiBorel.Measurable.Pi
import Problib.QuasiBorel.Measurable.Sum
import Problib.QuasiBorel.Measurable.List
import Problib.QuasiBorel.Measurable.Countable
import Trust.Claim

set_option autoImplicit false

/-!
# Comparing first-order spaces with measurable carriers

A first-order type's quasi-Borel space is isomorphic to the quasi-Borel space
its measurable carrier generates. `toAtomic` and `ofAtomic` are the two
directions, built together by recursion on the type, and they are mutually
inverse. The interpretation reads them wherever a law enters through the
kernel semantics' measurable carriers.
-/

namespace RePPL.Ch.HigherOrder

open Problib

/-- A table's key is first order. -/
theorem memo_key {key result : Ty} (evidence : Semantics.FirstOrder (ty% key → result)) :
    Semantics.FirstOrder key := by
  cases evidence with
  | memo keyEvidence _ => exact keyEvidence.countable.firstOrder

/-- A table's key has an injective code. -/
private theorem memo_countable {key result : Ty}
    (evidence : Semantics.FirstOrder (ty% key → result)) :
    ∃ code : key.denote Semantics.base → Nat, Function.Injective code := by
  cases evidence with
  | memo keyEvidence _ =>
      exact ⟨(keyEvidence.countable.enumeration Semantics.base).encode,
        fun left right equal =>
          (keyEvidence.countable.enumeration Semantics.base).encode_injective left right equal⟩

/-- The two morphisms between a first-order type's quasi-Borel space and the
space its measurable carrier generates. They are built together because a
table's values go one way while its key goes the other. -/
structure Comparison {ty : Ty} (evidence : Semantics.FirstOrder ty) where
  toAtomic : QuasiBorel.Hom (space ty) (atomic evidence)
  ofAtomic : QuasiBorel.Hom (atomic evidence) (space ty)

/-- The comparison morphisms, by recursion on the first-order type. -/
@[trust_claim] noncomputable def comparison : {ty : Ty} → (evidence : Semantics.FirstOrder ty) →
    Comparison evidence
  | .unit, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .bool, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .atom, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .nat, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .real, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .nnreal, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .positive, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .unitInterval, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .index _, _ => ⟨QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _⟩
  | .product _ _, evidence =>
      let left := comparison evidence.product_left
      let right := comparison evidence.product_right
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.productToMeasurable Measure.Real.borel
            evidence.product_left.space evidence.product_right.space)
          (QuasiBorel.Space.productMap left.toAtomic right.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.productMap left.ofAtomic right.ofAtomic)
          (QuasiBorel.Space.productOfMeasurable Measure.Real.borel
            evidence.product_left.space evidence.product_right.space)⟩
  | .sum _ _, evidence =>
      let left := comparison evidence.sum_left
      let right := comparison evidence.sum_right
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.sumToMeasurable Measure.Real.borel
            evidence.sum_left.space evidence.sum_right.space)
          (QuasiBorel.Space.sumMap left.toAtomic right.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.sumMap left.ofAtomic right.ofAtomic)
          (QuasiBorel.Space.sumOfMeasurable Measure.Real.borel
            evidence.sum_left.space evidence.sum_right.space)⟩
  | .list _, evidence =>
      let element := comparison evidence.list_element
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.listToMeasurable Measure.Real.borel evidence.list_element.space)
          (QuasiBorel.Space.listMap element.toAtomic),
        QuasiBorel.Hom.comp (QuasiBorel.Space.listMap element.ofAtomic)
          (QuasiBorel.Space.listOfMeasurable Measure.Real.borel evidence.list_element.space)⟩
  | .tensor shape _, evidence =>
      let element := comparison evidence.tensor_element
      ⟨QuasiBorel.Hom.comp
          (QuasiBorel.Space.exponentialToMeasurable Measure.Real.borel
            (Measure.Space.discrete (Shape.Index shape)) evidence.tensor_element.space)
          (QuasiBorel.Space.exponentialMap (QuasiBorel.Hom.identity _) element.toAtomic),
        QuasiBorel.Hom.comp
          (QuasiBorel.Space.exponentialMap (QuasiBorel.Hom.identity _) element.ofAtomic)
          (QuasiBorel.Space.exponentialOfMeasurable Measure.Real.borel
            (Measure.Space.discrete (Shape.Index shape))
            ⟨indexCode shape, indexCode_injective shape⟩
            (fun _ => Measure.Space.discrete_measurable _)
            evidence.tensor_element.space)⟩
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

/-- Carry a first-order value from its quasi-Borel space to its measurable carrier. -/
@[trust_claim] noncomputable def toAtomic {ty : Ty} (evidence : Semantics.FirstOrder ty) :
    QuasiBorel.Hom (space ty) (atomic evidence) :=
  (comparison evidence).toAtomic

/-- Carry a first-order value from its measurable carrier to its quasi-Borel space. -/
@[trust_claim] noncomputable def ofAtomic {ty : Ty} (evidence : Semantics.FirstOrder ty) :
    QuasiBorel.Hom (atomic evidence) (space ty) :=
  (comparison evidence).ofAtomic

/-- Mapping twice by mutually inverse functions fixes a list. -/
private theorem map_map_inverse {α β : Type} {function : α → β} {inverse : β → α}
    (cancel : ∀ value, inverse (function value) = value) :
    ∀ values : List α, List.map inverse (List.map function values) = values
  | [] => rfl
  | head :: tail => by
      show inverse (function head) :: List.map inverse (List.map function tail) = head :: tail
      rw [cancel, map_map_inverse cancel tail]

@[trust_claim] theorem toAtomic_ofAtomic : {ty : Ty} → (evidence : Semantics.FirstOrder ty) →
    (value : ty.denote Semantics.base) → toAtomic evidence (ofAtomic evidence value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real, _, _ => rfl
  | .nnreal, _, _ => rfl
  | .positive, _, _ => rfl
  | .unitInterval, _, _ => rfl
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
  | .list _, evidence, value => by
      show List.map (toAtomic evidence.list_element)
        (List.map (ofAtomic evidence.list_element) value) = value
      exact map_map_inverse (toAtomic_ofAtomic evidence.list_element) value
  | .tensor _ _, evidence, value => by
      funext index
      show toAtomic evidence.tensor_element (ofAtomic evidence.tensor_element (value index)) =
        value index
      exact toAtomic_ofAtomic evidence.tensor_element (value index)
  | .arrow _ _, evidence, value => by
      funext point
      show toAtomic evidence.memo_result (ofAtomic evidence.memo_result
          (value (toAtomic (memo_key evidence) (ofAtomic (memo_key evidence) point)))) =
        value point
      rw [toAtomic_ofAtomic (memo_key evidence) point,
        toAtomic_ofAtomic evidence.memo_result (value point)]
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)

@[trust_claim] theorem ofAtomic_toAtomic : {ty : Ty} → (evidence : Semantics.FirstOrder ty) →
    (value : (space ty).Carrier) → ofAtomic evidence (toAtomic evidence value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real, _, _ => rfl
  | .nnreal, _, _ => rfl
  | .positive, _, _ => rfl
  | .unitInterval, _, _ => rfl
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
  | .list _, evidence, value => by
      show List.map (ofAtomic evidence.list_element)
        (List.map (toAtomic evidence.list_element) value) = value
      exact map_map_inverse (ofAtomic_toAtomic evidence.list_element) value
  | .tensor _ _, evidence, value => by
      apply QuasiBorel.Hom.ext
      intro index
      show ofAtomic evidence.tensor_element (toAtomic evidence.tensor_element (value index)) =
        value index
      exact ofAtomic_toAtomic evidence.tensor_element (value index)
  | .arrow _ _, evidence, value => by
      apply QuasiBorel.Hom.ext
      intro point
      show ofAtomic evidence.memo_result (toAtomic evidence.memo_result
          (value (ofAtomic (memo_key evidence) (toAtomic (memo_key evidence) point)))) =
        value point
      rw [ofAtomic_toAtomic (memo_key evidence) point,
        ofAtomic_toAtomic evidence.memo_result (value point)]
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)

end RePPL.Ch.HigherOrder
