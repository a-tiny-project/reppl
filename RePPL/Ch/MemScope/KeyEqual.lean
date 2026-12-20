module

public import RePPL.Ch.MemScope.Cache

/-!
# Key equality, by the key's structure

`keyEqual` decides two values of a key type by recursion on the `Key`: a sum by its
tag, a tensor at every index, a tree by its constructor, field and children.
`keyEqual_iff` is its soundness for every case, and `keyEqual_decide` says it is
what the morphism of `keyEquality` decides.

This is on the semantic side. A phrase for it waits for the bulk stage: `Ch/Syntax`
would need a `Phrase.keyEq : Key ty → Val ty → Val ty → Val .bool`, with its
`Safe` rule, its `meaning` by this definition, and a lowering at each `Key` case.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.KeyEqual

open Probability Probability.QuasiBorel

section Tree

variable {Sorts : Type} {signature : Signature.{0, 0} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type}

/-- Two trees: their constructors, then their fields, then their children. -/
def treeEqual (ctorEqual : ∀ sort, DecidableEq (signature.Ctor sort))
    (fieldEqual : ∀ sort ctor, Field sort ctor → Field sort ctor → Bool) :
    {sort : Sorts} → Tree signature Field sort → Tree signature Field sort → Bool
  | _, .node ctor field children, .node other otherField otherChildren =>
      match ctorEqual _ ctor other with
      | isFalse _ => false
      | isTrue same =>
          match other, otherField, otherChildren, same with
          | _, otherField, otherChildren, rfl =>
              fieldEqual _ _ field otherField && (List.finRange _).all fun index =>
                treeEqual ctorEqual fieldEqual (children index) (otherChildren index)

theorem treeEqual_iff (ctorEqual : ∀ sort, DecidableEq (signature.Ctor sort))
    (fieldEqual : ∀ sort ctor, Field sort ctor → Field sort ctor → Bool)
    (fieldSound : ∀ sort ctor first second,
      fieldEqual sort ctor first second = true ↔ first = second)
    {sort : Sorts} (first second : Tree signature Field sort) :
    treeEqual ctorEqual fieldEqual first second = true ↔ first = second := by
  induction first with
  | node ctor field children induction =>
      cases second with
      | node other otherField otherChildren =>
          unfold treeEqual
          cases decision : ctorEqual _ ctor other with
          | isFalse differ =>
              exact ⟨fun holds => Bool.noConfusion holds,
                fun same => by cases same; exact absurd rfl differ⟩
          | isTrue same =>
              subst same
              simp only [Bool.and_eq_true, List.all_eq_true]
              constructor
              · rintro ⟨fieldSame, childSame⟩
                have fields := (fieldSound _ _ _ _).mp fieldSame
                have kids : children = otherChildren := funext fun index =>
                  (induction index (otherChildren index)).mp
                    (childSame index (List.mem_finRange index))
                rw [fields, kids]
              · intro same
                cases same
                exact ⟨(fieldSound _ _ _ _).mpr rfl, fun index _ => (induction index _).mpr rfl⟩

end Tree

mutual

/-- Two values of a key type, by the key's structure. -/
noncomputable def keyEqual :
    {ty : Syntax.Type.Ty} →
      Syntax.Core.Key ty →
      (Meaning.Space.Types.space ty).Carrier →
      (Meaning.Space.Types.space ty).Carrier →
      Bool
  | _, .unit, _, _ => true
  | _, .bool, first, second => @decide _ (instDecidableEqBool first second)
  | _, .nat, first, second => Nat.beq first second
  | _, .index shape, first, second => Syntax.Type.Shape.indexEqual shape first second
  | _, .product left right, first, second =>
      keyEqual left first.1 second.1 && keyEqual right first.2 second.2
  | _, .sum left right, first, second =>
      match first, second with
      | .inl first, .inl second => keyEqual left first second
      | .inr first, .inr second => keyEqual right first second
      | _, _ => false
  | _, .tensor shape element, first, second =>
      (Syntax.Type.Shape.enumerate shape).all fun index =>
        keyEqual element (first index) (second index)
  | _, @Syntax.Core.Key.data children _ _ fields, first, second =>
      treeEqual (signature := Syntax.Type.Children.signature children)
        (Field := fun sort ctor => (Meaning.Space.Types.Fields.fieldSpace _ sort ctor.val).Carrier)
        (fun _ => instDecidableEqFin _) (fun sort ctor => fieldsEqual fields sort ctor.val) first
        second

/-- Two fields of a declaration, by sort and constructor. -/
noncomputable def fieldsEqual :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      Syntax.Core.KeyFields fields →
      (sort ctor : Nat) →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      Bool
  | _, _, .nil, _, _, _, _ => true
  | _, _, .cons head _, 0, ctor, first, second => fieldListEqual head ctor first second
  | _, _, .cons _ tail, sort + 1, ctor, first, second => fieldsEqual tail sort ctor first second

/-- Two fields of a sort, by constructor. -/
noncomputable def fieldListEqual :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      Syntax.Core.KeyFieldList fields →
      (ctor : Nat) →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      Bool
  | _, _, .nil, _, _, _ => true
  | _, _, .cons field _, 0, first, second => keyEqual field first second
  | _, _, .cons _ tail, ctor + 1, first, second => fieldListEqual tail ctor first second

end

mutual

/-- **Soundness.** At every `Key` case, the structural test is equality. -/
theorem keyEqual_iff :
    {ty : Syntax.Type.Ty} →
      (key : Syntax.Core.Key ty) →
      (first second : (Meaning.Space.Types.space ty).Carrier) →
      keyEqual key first second = true ↔ first = second
  | _, .unit, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .bool, first, second => @decide_eq_true_iff _ (instDecidableEqBool first second)
  | _, .nat, first, second => ⟨Nat.eq_of_beq_eq_true, fun same => same ▸ Nat.beq_refl _⟩
  | _, .index _, _, _ => Syntax.Type.Shape.indexEqual_iff
  | _, .product left right, first, second => by
      show (keyEqual left first.1 second.1 && keyEqual right first.2 second.2) = true ↔
        first = second
      rw [Bool.and_eq_true, keyEqual_iff left, keyEqual_iff right]
      exact ⟨fun same => Prod.ext same.1 same.2,
        fun same => ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩⟩
  | _, .sum left right, first, second => by
      cases first with
      | inl first =>
          cases second with
          | inl second =>
              exact (keyEqual_iff left first second).trans
                ⟨fun same => congrArg Sum.inl same, fun same => Sum.inl.inj same⟩
          | inr second => exact ⟨fun holds => Bool.noConfusion holds, fun same => nomatch same⟩
      | inr first =>
          cases second with
          | inl second => exact ⟨fun holds => Bool.noConfusion holds, fun same => nomatch same⟩
          | inr second =>
              exact (keyEqual_iff right first second).trans
                ⟨fun same => congrArg Sum.inr same, fun same => Sum.inr.inj same⟩
  | _, .tensor shape element, first, second => by
      show ((Syntax.Type.Shape.enumerate shape).all fun index =>
            keyEqual element (first index) (second index)) = true ↔ _
      rw [List.all_eq_true]
      exact ⟨fun holds =>
          Hom.ext fun index =>
            (keyEqual_iff element _ _).mp
              (holds index (Syntax.Type.Shape.mem_enumerate shape index)),
        fun same index _ => (keyEqual_iff element _ _).mpr (same ▸ rfl)⟩
  | _, @Syntax.Core.Key.data children _ _ fields, first, second =>
      treeEqual_iff (signature := Syntax.Type.Children.signature children)
        (Field := fun sort ctor => (Meaning.Space.Types.Fields.fieldSpace _ sort ctor.val).Carrier)
        (fun _ => instDecidableEqFin _) (fun sort ctor => fieldsEqual fields sort ctor.val)
        (fun sort ctor => fieldsEqual_iff fields sort ctor.val) first second

theorem fieldsEqual_iff :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      (evidence : Syntax.Core.KeyFields fields) →
      (sort ctor : Nat) →
      (first second : (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier) →
      fieldsEqual evidence sort ctor first second = true ↔ first = second
  | _, _, .nil, _, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, .cons head _, 0, ctor, first, second => fieldListEqual_iff head ctor first second
  | _, _, .cons _ tail, sort + 1, ctor, first, second => fieldsEqual_iff tail sort ctor first second

theorem fieldListEqual_iff :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      (evidence : Syntax.Core.KeyFieldList fields) →
      (ctor : Nat) →
      (first second : (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier) →
      fieldListEqual evidence ctor first second = true ↔ first = second
  | _, _, .nil, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, .cons field _, 0, first, second => keyEqual_iff field first second
  | _, _, .cons _ tail, ctor + 1, first, second => fieldListEqual_iff tail ctor first second

end

/-- The structural test is what the equality morphism decides. -/
theorem keyEqual_decide {key : Syntax.Type.Ty} (evidence : Syntax.Core.Key key)
    (first second : (Meaning.Space.Types.space key).Carrier) :
    (Cache.keyEquality evidence).decide (first, second) = Sum.inr () ↔
      keyEqual evidence first second = true :=
  ((Cache.keyEquality evidence).decide_iff first second).trans
    (keyEqual_iff evidence first second).symm

end RePPL.Ch.MemScope.KeyEqual
