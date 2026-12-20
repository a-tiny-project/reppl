module

public import RePPL.Choir.Semantics.Ground
public import RePPL.Choir.Semantics.Decode
public import RePPL.Choir.Law.Table.Agreement
public import RePPL.Ch.Exact.Representation.Relation
public import RePPL.Ch.Exact.Representation.Data

@[expose] public section

/-! # Partial values against the module law

A stored function answers only some arguments. Agreement asks that each answer
is right, allowing a closure that captures an absent draw to refuse. Ground
results contain no function or thunk, so their agreement determines an
ordinary decoded value. Intermediate functions do not carry that restriction.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Relation

open RePPL.Ch RePPL.Ch.Syntax.Type

noncomputable abbrev Agrees := Agreement Exact.Representation.Relation.ValueRelated

noncomputable abbrev AgreesFields {children : Children} (fields : Fields children) :=
  Agreement.AgreementFields Exact.Representation.Relation.ValueRelated fields

noncomputable abbrev AgreesFieldList {ctors : List (List Nat)} (fields : FieldList ctors) :=
  Agreement.AgreementFieldList Exact.Representation.Relation.ValueRelated fields

mutual
/-- Ground is stricter than first order: memo arrows remain excluded. -/
theorem ground_firstOrder : (ty : Ty) → Semantics.Ground ty = true → Syntax.FirstOrder ty
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .atom, _ => .atom
  | .nat, _ => .nat
  | .real d, _ => .real d
  | .index shape, _ => .index shape
  | .product left right, ground =>
      .product (ground_firstOrder left (Bool.and_eq_true_iff.mp ground).1)
        (ground_firstOrder right (Bool.and_eq_true_iff.mp ground).2)
  | .sum left right, ground =>
      .sum (ground_firstOrder left (Bool.and_eq_true_iff.mp ground).1)
        (ground_firstOrder right (Bool.and_eq_true_iff.mp ground).2)
  | .tensor shape element, ground => .tensor shape (ground_firstOrder element ground)
  | .arrow _ _, ground | .thunk _ _, ground => by cases ground
  | .data _ fields sort, ground => .data sort (ground_firstOrderFields fields ground)
/-- Ground declarations have first-order fields. -/
theorem ground_firstOrderFields :
    {children : Children} →
      (fields : Fields children) →
      Semantics.Ground.GroundFields fields = true →
      Syntax.FirstOrder.FirstOrderFields fields
  | _, .nil, _ => .nil
  | _, .cons head tail, ground =>
      .cons (ground_firstOrderFieldList head (Bool.and_eq_true_iff.mp ground).1)
        (ground_firstOrderFields tail (Bool.and_eq_true_iff.mp ground).2)
/-- Each field of a ground constructor has a first-order carrier. -/
theorem ground_firstOrderFieldList :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      Semantics.Ground.GroundFieldList fields = true →
      Syntax.FirstOrder.FirstOrderFieldList fields
  | _, .nil, _ => .nil
  | _, .cons field tail, ground =>
      .cons (ground_firstOrder field (Bool.and_eq_true_iff.mp ground).1)
        (ground_firstOrderFieldList tail (Bool.and_eq_true_iff.mp ground).2)
end

mutual
/-- Ground values decode, independently of whether a program produced them. -/
theorem decode_ground :
    (ty : Ty) →
      Semantics.Ground ty = true →
      (stored : Dialect.Value ty) →
      ∃ exact, Semantics.Decode.decode ty stored = some exact
  | .unit, _, stored | .bool, _, stored | .atom, _, stored | .nat, _, stored
  | .real _, _, stored | .index _, _, stored => ⟨stored, rfl⟩
  | .product left right, ground, stored => by
      obtain ⟨first, firstFound⟩ := decode_ground left (Bool.and_eq_true_iff.mp ground).1 stored.1
      obtain ⟨second, secondFound⟩ := decode_ground right (Bool.and_eq_true_iff.mp ground).2 stored.2
      refine ⟨(first, second), ?_⟩
      change ((Semantics.Decode.decode left stored.1).bind fun firstValue =>
        (Semantics.Decode.decode right stored.2).map fun secondValue => (firstValue, secondValue)) =
          some (first, second)
      rw [firstFound, Option.bind_some, secondFound]
      rfl
  | .sum left right, ground, stored => by
      cases stored with
      | inl stored =>
          obtain ⟨value, found⟩ := decode_ground left (Bool.and_eq_true_iff.mp ground).1 stored
          exact ⟨.inl value, by
            change (Semantics.Decode.decode left stored).map Sum.inl = some (.inl value)
            rw [found]; rfl⟩
      | inr stored =>
          obtain ⟨value, found⟩ := decode_ground right (Bool.and_eq_true_iff.mp ground).2 stored
          exact ⟨.inr value, by
            change (Semantics.Decode.decode right stored).map Sum.inr = some (.inr value)
            rw [found]; rfl⟩
  | .tensor shape element, ground, stored => by
      have each := fun index => decode_ground element ground (stored index)
      let exact := fun index => Classical.choose (each index)
      exact ⟨exact,
        Shape.product_some shape _ exact fun index => Classical.choose_spec (each index)⟩
  | .arrow _ _, ground, _ | .thunk _ _, ground, _ => by cases ground
  | .data children fields sort, ground, stored => by
      change ∃ exact, Probability.Tree.traverseOption
        (fun sort (ctor : (Children.signature children).Ctor sort) field =>
          Semantics.Decode.decodeFields fields sort ctor.val field) stored = some exact
      induction stored with
      | node ctor field children induction =>
          obtain ⟨exactField, fieldFound⟩ := decode_ground_fields fields ground _ ctor.val field
          let exactChildren := fun index => Classical.choose (induction index ground)
          have childrenFound := fun index => Classical.choose_spec (induction index ground)
          refine ⟨.node ctor exactField exactChildren, ?_⟩
          apply (Probability.Tree.traverseOption_eq_some _ _ _).mpr
          exact .node ctor fieldFound fun index =>
            (Probability.Tree.traverseOption_eq_some _ _ _).mp (childrenFound index)
termination_by ty => sizeOf ty
/-- Every field of a ground declaration decodes. -/
theorem decode_ground_fields :
    {children : Children} →
      (fields : Fields children) →
      Semantics.Ground.GroundFields fields = true →
      (sort ctor : Nat) →
      (stored : Dialect.Value.FieldsValue fields sort ctor) →
      ∃ exact, Semantics.Decode.decodeFields fields sort ctor stored = some exact
  | _, .nil, _, _, _, _ => ⟨(), rfl⟩
  | _, .cons head _, ground, 0, ctor, stored =>
      decode_ground_fieldList head (Bool.and_eq_true_iff.mp ground).1 ctor stored
  | _, .cons _ tail, ground, sort + 1, ctor, stored =>
      decode_ground_fields tail (Bool.and_eq_true_iff.mp ground).2 sort ctor stored
termination_by _ fields => sizeOf fields
/-- A ground constructor's field decodes. -/
theorem decode_ground_fieldList :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      Semantics.Ground.GroundFieldList fields = true →
      (ctor : Nat) →
      (stored : Dialect.Value.FieldListValue fields ctor) →
      ∃ exact, Semantics.Decode.decodeFieldList fields ctor stored = some exact
  | _, .nil, _, _, _ => ⟨(), rfl⟩
  | _, .cons field _, ground, 0, stored =>
      decode_ground field (Bool.and_eq_true_iff.mp ground).1 stored
  | _, .cons _ tail, ground, ctor + 1, stored =>
      decode_ground_fieldList tail (Bool.and_eq_true_iff.mp ground).2 ctor stored
termination_by _ fields => sizeOf fields
end

mutual
/-- At a ground result, agreement decodes to the exact value representing the point. -/
theorem agrees_ground_decode :
    (ty : Ty) →
      Semantics.Ground ty = true →
      (stored : Dialect.Value ty) →
      (point : (Meaning.Space.Types.space ty).Carrier) →
      Agrees ty stored point →
      ∃ exact,
        Semantics.Decode.decode ty stored = some exact ∧
          Exact.Representation.Relation.ValueRelated ty exact point
  | .unit, _, stored, _, related | .bool, _, stored, _, related
  | .atom, _, stored, _, related | .nat, _, stored, _, related
  | .real _, _, stored, _, related
  | .index _, _, stored, _, related => ⟨stored, rfl, related⟩
  | .product left right, ground, stored, point, related => by
      obtain ⟨first, firstFound, firstRaw, firstRep, firstSem⟩ :=
        agrees_ground_decode left (Bool.and_eq_true_iff.mp ground).1 stored.1 point.1 related.1
      obtain ⟨second, secondFound, secondRaw, secondRep, secondSem⟩ :=
        agrees_ground_decode right (Bool.and_eq_true_iff.mp ground).2 stored.2 point.2 related.2
      refine ⟨(first, second), ?_, (firstRaw, secondRaw), ⟨firstRep, secondRep⟩,
        ⟨firstSem, secondSem⟩⟩
      change ((Semantics.Decode.decode left stored.1).bind fun firstValue =>
        (Semantics.Decode.decode right stored.2).map fun secondValue => (firstValue, secondValue)) =
          some (first, second)
      rw [firstFound, Option.bind_some, secondFound]
      rfl
  | .sum left right, ground, stored, point, related => by
      cases stored with
      | inl stored =>
          cases point with
          | inl point =>
              obtain ⟨value, found, raw, represented, semantic⟩ :=
                agrees_ground_decode left (Bool.and_eq_true_iff.mp ground).1 stored point related
              refine ⟨.inl value, ?_, .inl raw, represented, semantic⟩
              change (Semantics.Decode.decode left stored).map Sum.inl = some (.inl value)
              rw [found]; rfl
          | inr point => exact related.elim
      | inr stored =>
          cases point with
          | inl point => exact related.elim
          | inr point =>
              obtain ⟨value, found, raw, represented, semantic⟩ :=
                agrees_ground_decode right (Bool.and_eq_true_iff.mp ground).2 stored point related
              refine ⟨.inr value, ?_, .inr raw, represented, semantic⟩
              change (Semantics.Decode.decode right stored).map Sum.inr = some (.inr value)
              rw [found]; rfl
  | .tensor shape element, ground, stored, point, related => by
      have each := fun index =>
        agrees_ground_decode element ground (stored index) (point index) (related index)
      let exact := fun index => Classical.choose (each index)
      exact ⟨exact,
        Shape.product_some shape _ exact fun index => (Classical.choose_spec (each index)).1,
        Exact.Representation.Relation.valueRelated_tensor.mpr fun index =>
          (Classical.choose_spec (each index)).2⟩
  | .arrow _ _, ground, _, _, _ | .thunk _ _, ground, _, _, _ => by cases ground
  | .data children fields sort, ground, stored, point, related => by
      change Probability.Tree.Lift
        (fun sort (ctor : (Children.signature children).Ctor sort) => AgreesFields fields sort ctor.val)
        stored point at related
      induction related with
      | node ctor fieldRelated childrenRelated induction =>
          obtain ⟨exactField, fieldFound, rawField, fieldRep, fieldSem⟩ :=
            agrees_ground_decodeFields fields ground _ ctor.val _ _ fieldRelated
          simp only [Exact.Representation.Relation.ValueRelated] at induction
          let exactChildren := fun index => Classical.choose (induction index ground)
          have childrenFound := fun index => (Classical.choose_spec (induction index ground)).1
          let rawChildren := fun index =>
            Classical.choose (Classical.choose_spec (induction index ground)).2
          have childrenRep := fun index =>
            (Classical.choose_spec (Classical.choose_spec (induction index ground)).2).1
          have childrenSem := fun index =>
            (Classical.choose_spec (Classical.choose_spec (induction index ground)).2).2
          refine ⟨.node ctor exactField exactChildren, ?_, .node ctor rawField rawChildren, ?_,
            .node ctor fieldSem childrenSem⟩
          · apply (Probability.Tree.traverseOption_eq_some _ _ _).mpr
            exact .node ctor fieldFound fun index =>
              (Probability.Tree.traverseOption_eq_some _ _ _).mp (childrenFound index)
          · change Probability.Tree.Lift (Exact.Representation.Data.RepresentsDecoratedFields fields)
              (.node ctor (exactField, (Exact.Check.Certificate.fields fields _ ctor.val).trusted) _) _
            exact .node ctor fieldRep childrenRep
termination_by ty => sizeOf ty
/-- A ground declaration's agreed field decodes and represents its point. -/
theorem agrees_ground_decodeFields :
    {children : Children} →
      (fields : Fields children) →
      Semantics.Ground.GroundFields fields = true →
      (sort ctor : Nat) →
      (stored : Dialect.Value.FieldsValue fields sort ctor) →
      (point : (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier) →
      AgreesFields fields sort ctor stored point →
      ∃ exact,
        Semantics.Decode.decodeFields fields sort ctor stored = some exact ∧
          ∃ raw,
            Exact.Representation.RepresentsFields fields sort ctor exact
                (Exact.Check.Certificate.fields fields sort ctor).trusted raw ∧
              Meaning.Space.Relation.Fields.fieldRelated fields sort ctor point raw
  | _, .nil, _, _, _, _, _, _ => ⟨(), rfl, (), trivial, rfl⟩
  | _, .cons head _, ground, 0, ctor, stored, point, related =>
      agrees_ground_decodeFieldList head (Bool.and_eq_true_iff.mp ground).1 ctor stored point
        related
  | _, .cons _ tail, ground, sort + 1, ctor, stored, point, related =>
      agrees_ground_decodeFields tail (Bool.and_eq_true_iff.mp ground).2 sort ctor stored point
        related
termination_by _ fields => sizeOf fields
/-- A ground constructor's agreed field decodes and represents its point. -/
theorem agrees_ground_decodeFieldList :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      Semantics.Ground.GroundFieldList fields = true →
      (ctor : Nat) →
      (stored : Dialect.Value.FieldListValue fields ctor) →
      (point : (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier) →
      AgreesFieldList fields ctor stored point →
      ∃ exact,
        Semantics.Decode.decodeFieldList fields ctor stored = some exact ∧
          ∃ raw,
            Exact.Representation.RepresentsFieldList fields ctor exact
                (Exact.Check.Certificate.fieldList fields ctor).trusted raw ∧
              Meaning.Space.Relation.FieldList.fieldRelated fields ctor point raw
  | _, .nil, _, _, _, _, _ => ⟨(), rfl, (), trivial, rfl⟩
  | _, .cons field _, ground, 0, stored, point, related =>
      agrees_ground_decode field (Bool.and_eq_true_iff.mp ground).1 stored point related
  | _, .cons _ tail, ground, ctor + 1, stored, point, related =>
      agrees_ground_decodeFieldList tail (Bool.and_eq_true_iff.mp ground).2 ctor stored point
        related
termination_by _ fields => sizeOf fields
end

/-- Agreement at a ground type fixes its observable first-order point. -/
theorem agrees_ground_point {ty : Ty} (ground : Semantics.Ground ty = true)
    {stored : Dialect.Value ty} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Agrees ty stored point) :
    ∃ exact,
      Semantics.Decode.decode ty stored = some exact ∧
        Meaning.Space.Comparison.toAtomic (ground_firstOrder ty ground) point =
          Exact.Representation.embed (ground_firstOrder ty ground) exact := by
  obtain ⟨exact, decoded, represented⟩ := agrees_ground_decode ty ground stored point related
  exact ⟨exact, decoded, represented.toAtomic (ground_firstOrder ty ground)⟩

end RePPL.Choir.Law.Table.Relation
